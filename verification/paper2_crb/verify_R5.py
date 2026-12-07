r"""
Verification script for Pharos Route R5:
Multi-Target Non-Degeneracy of mu_{nm} (Open Gap 2 of F3 / arXiv:2605.14451 Appendix D).

Run with: D:\miniconda3\python.exe verify_R5.py
"""
import numpy as np
import sympy as sp


def get_h(x, taus, betas):
    e = np.exp(-1j * 2.0 * np.pi * x * taus)  # e(x) = [e^{-j 2pi x tau_k}]
    ec = np.conj(e)                           # e^{j 2pi x tau_k}
    return np.concatenate([1j * 2.0 * np.pi * x * np.conj(betas) * ec, ec, -1j * ec])


def get_h_prime(x, taus, betas):
    ec = np.exp(1j * 2.0 * np.pi * x * taus)
    dec = 1j * 2.0 * np.pi * taus * ec
    return np.concatenate([1j * 2.0 * np.pi * np.conj(betas) * (ec + x * dec), dec, -1j * dec])


def get_C(x, taus, betas, sigma2=1.0):
    h = get_h(x, taus, betas)
    return (2.0 / sigma2) * np.real(np.outer(h, h.conj()))


def get_C_prime(x, taus, betas, sigma2=1.0):
    h = get_h(x, taus, betas)
    hp = get_h_prime(x, taus, betas)
    return (2.0 / sigma2) * np.real(np.outer(hp, h.conj()) + np.outer(h, hp.conj()))


def build_G_inf(taus, betas, sigma2=1.0):
    L = len(taus)
    n_quad = max(200, int(24 * (np.max(np.abs(taus)) - np.min(np.abs(taus)) + np.max(np.abs(taus)) + 2)))
    xs, ws = np.polynomial.legendre.leggauss(n_quad)
    xs = 0.5 * (xs + 1.0)
    ws = 0.5 * ws
    ec = np.exp(1j * 2.0 * np.pi * np.outer(xs, taus))
    H = np.hstack([1j * 2.0 * np.pi * xs[:, None] * np.conj(betas)[None, :] * ec, ec, -1j * ec])
    return (2.0 / sigma2) * np.real((H * ws[:, None]).T @ H.conj())


def build_Q_Q1_analytical(taus):
    """Exact analytical Q = int_0^1 e(u) e(u)^H du and Q1 = int_0^1 u e(u) e(u)^H du."""
    d = taus[None, :] - taus[:, None]  # d_{k,l} = tau_l - tau_k
    # int_0^1 e^{j 2pi u d} du = (e^{j 2pi d} - 1) / (j 2pi d) = e^{j pi d} sinc(d)
    # int_0^1 u e^{j 2pi u d} du = e^{j 2pi d}/(j 2pi d) - (e^{j 2pi d} - 1)/(j 2pi d)^2
    small = np.abs(d) < 1e-12
    d_safe = np.where(small, 1.0, d)
    z = 1j * 2.0 * np.pi * d_safe
    ez = np.exp(z)
    Q = np.where(small, 1.0 + 0j, (ez - 1.0) / z)
    Q1 = np.where(small, 0.5 + 0j, ez / z - (ez - 1.0) / (z ** 2))
    return Q, Q1


def eval_g_grid(taus, betas, sigma2=1.0, n_grid=120):
    L = len(taus)
    G = build_G_inf(taus, betas, sigma2)
    evals, evecs = np.linalg.eigh(G)
    assert evals[0] > 0, f"G_inf not PD: lambda_min = {evals[0]}"
    G_inv = evecs @ np.diag(1.0 / evals) @ evecs.T
    G_inv_half = evecs @ np.diag(1.0 / np.sqrt(evals)) @ evecs.T
    M_T = G_inv[:L, :]

    xs = np.linspace(0.0, 1.0, n_grid)
    g_diag = []
    for x in xs:
        Cp = get_C_prime(x, taus, betas, sigma2)
        g_diag.append(np.linalg.norm(M_T @ Cp @ G_inv_half, 'fro') ** 2)

    Cs = [get_C(x, taus, betas, sigma2) for x in xs]
    Vs = np.array([(M_T @ C @ G_inv_half).ravel() for C in Cs])
    diff = Vs[:, None, :] - Vs[None, :, :]
    dist2 = np.sum(diff ** 2, axis=2)
    dx2 = (xs[:, None] - xs[None, :]) ** 2
    mask = np.triu(np.ones((n_grid, n_grid), dtype=bool), k=1)
    min_off = float(np.min(dist2[mask] / dx2[mask]))
    min_diag = float(np.min(g_diag))
    return min(min_diag, min_off), min_diag, min_off


def eval_discrete_mu_min(taus, betas, N, sigma2=1.0):
    L = len(taus)
    fs = np.arange(N) / float(N)
    Cs = [get_C(f, taus, betas, sigma2) for f in fs]
    J_bar = sum(Cs)
    evals, evecs = np.linalg.eigh(J_bar)
    J_inv = evecs @ np.diag(1.0 / evals) @ evecs.T
    J_inv_half = evecs @ np.diag(1.0 / np.sqrt(evals)) @ evecs.T
    T_Jinv = J_inv[:L, :]

    Vs = np.array([(T_Jinv @ C @ J_inv_half).ravel() for C in Cs])
    diff = Vs[:, None, :] - Vs[None, :, :]
    mu = np.sum(diff ** 2, axis=2)
    df2 = (fs[:, None] - fs[None, :]) ** 2
    mask = np.triu(np.ones((N, N), dtype=bool), k=1)
    scaled = (N ** 3) * mu[mask] / df2[mask]

    # Also compare directly to g(f_n, f_m)
    G_inf = build_G_inf(taus, betas, sigma2)
    ev_inf, vc_inf = np.linalg.eigh(G_inf)
    G_inv = vc_inf @ np.diag(1.0 / ev_inf) @ vc_inf.T
    G_inv_half = vc_inf @ np.diag(1.0 / np.sqrt(ev_inf)) @ vc_inf.T
    M_T = G_inv[:L, :]
    Vs_inf = np.array([(M_T @ C @ G_inv_half).ravel() for C in Cs])
    diff_inf = Vs_inf[:, None, :] - Vs_inf[None, :, :]
    g_vals = np.sum(diff_inf ** 2, axis=2)[mask] / df2[mask]
    max_disc_err = float(np.max(np.abs(scaled - g_vals)))
    return float(np.min(scaled)), max_disc_err


def check_1_rosetta_stone():
    print("=== CHECK 1: Exact Rosetta Stone Formula alpha(x) = -j 2pi M1 B_beta (xI - Q1 Q^{-1}) e(x) ===")
    rng = np.random.default_rng(2026)
    for L in [1, 2, 3, 4]:
        taus = np.cumsum(rng.uniform(0.3, 2.5, size=L))
        betas = rng.normal(size=L) + 1j * rng.normal(size=L)
        betas[np.abs(betas) < 0.2] += 1.0
        sigma2 = rng.uniform(0.5, 3.0)

        G = build_G_inf(taus, betas, sigma2)
        M = np.linalg.solve(G, np.vstack([np.eye(L), np.zeros((2 * L, L))]))
        M1 = M[:L, :]
        Q, Q1 = build_Q_Q1_analytical(taus)
        A = Q1 @ np.linalg.inv(Q)

        max_err = 0.0
        for x in np.linspace(0.0, 1.0, 25):
            h = get_h(x, taus, betas)
            e = np.exp(-1j * 2.0 * np.pi * x * taus)
            alpha_direct = h.conj() @ M
            alpha_exact = -1j * 2.0 * np.pi * (M1 @ np.diag(betas) @ ((x * np.eye(L) - A) @ e))
            max_err = max(max_err, float(np.linalg.norm(alpha_direct - alpha_exact)))
        print(f"  L={L}: max ||alpha_direct - alpha_exact|| = {max_err:.3e}")
        assert max_err < 1e-12, f"Rosetta stone failed for L={L}: {max_err}"


def check_2_critical_tau_and_diagonal():
    print("\n=== CHECK 2: Critical L=2 Delay tan(pi*tau) = pi*tau (alpha(1/2) = 0, g(1/2,1/2) > 0) ===")
    # First positive root of tan(pi*tau) = pi*tau
    from scipy.optimize import brentq
    tau_crit = brentq(lambda t: np.tan(np.pi * t) - np.pi * t, 1.3, 1.49)
    taus = np.array([0.0, tau_crit])
    betas = np.array([1.0 + 0j, 0.7 - 1.1j])
    G = build_G_inf(taus, betas, sigma2=1.0)
    M = np.linalg.solve(G, np.vstack([np.eye(2), np.zeros((4, 2))]))
    alpha_half = get_h(0.5, taus, betas).conj() @ M
    evals, evecs = np.linalg.eigh(G)
    G_inv_half = evecs @ np.diag(1.0 / np.sqrt(evals)) @ evecs.T
    Cp_half = get_C_prime(0.5, taus, betas, sigma2=1.0)
    g_half_half = float(np.linalg.norm(M.T @ Cp_half @ G_inv_half, 'fro') ** 2)
    g_min, g_diag_min, g_off_min = eval_g_grid(taus, betas, sigma2=1.0, n_grid=120)
    print(f"  tau_crit = {tau_crit:.12f}")
    print(f"  ||alpha(1/2)||_2 = {np.linalg.norm(alpha_half):.3e} (vanishes!)")
    print(f"  g(1/2, 1/2) = {g_half_half:.6f} > 0 (strictly positive!)")
    print(f"  min g on [0,1]^2 = {g_min:.6f} (diag={g_diag_min:.6f}, off={g_off_min:.6f})")
    assert np.linalg.norm(alpha_half) < 1e-12
    assert g_half_half > 1.0
    assert g_min > 0.5


def check_3_L2_elementary_inequality():
    print("\n=== CHECK 3: L=2 Elementary Inequality cos(phi(theta)) > sin(theta)/theta ===")
    # Symbolic verification of h(theta) Taylor coefficients
    th = sp.Symbol('theta', positive=True)
    h = (2 - th ** 2 / 12) * (th - sp.sin(th)) - (sp.sin(th) - th * sp.cos(th))
    ser = sp.series(h, th, 0, 18).removeO()
    for n in range(1, 8):
        coeff_actual = sp.simplify(ser.coeff(th, 2 * n + 1))
        coeff_formula = sp.Rational((-1) ** (n + 1) * (2 * n - 3) * (n - 4), 6 * sp.factorial(2 * n + 1))
        if n == 1:
            assert coeff_actual == 0, f"n=1 coeff should be 0, got {coeff_actual}"
        else:
            assert coeff_actual == coeff_formula, f"Mismatch at n={n}: {coeff_actual} vs {coeff_formula}"
    print("  Symbolic power series of h(theta) verified for n=1..7: coeff = (-1)^{n+1} (2n-3)(n-4) / (6 (2n+1)!)")

    # Numerical check on [1e-2, pi] (well above float64 cancellation near 0; symbolic series covers (0, 1e-2])
    thetas_small = np.linspace(1e-2, np.pi, 50000)
    s0 = np.sin(thetas_small) / thetas_small
    phi = (np.sin(thetas_small) - thetas_small * np.cos(thetas_small)) / np.sqrt(thetas_small ** 2 - np.sin(thetas_small) ** 2)
    h_vals = (2 - thetas_small ** 2 / 12) * (thetas_small - np.sin(thetas_small)) - (np.sin(thetas_small) - thetas_small * np.cos(thetas_small))
    sep_gap = 2 * (1 + s0) - (2 - thetas_small ** 2 / 12) ** 2
    cos_gap = np.cos(phi) - s0
    print(f"  On [1e-2, pi]: min h(theta) = {np.min(h_vals):.3e}, min sep_gap = {np.min(sep_gap):.3e}, min(cos(phi)-s0) = {np.min(cos_gap):.3e}")
    assert np.min(h_vals) > 0 and np.min(sep_gap) > 0 and np.min(cos_gap) > 0

    # Numerical check on [pi, 100]
    thetas_large = np.linspace(np.pi, 100.0, 50000)
    s0_l = np.sin(thetas_large) / thetas_large
    phi_l = (np.sin(thetas_large) - thetas_large * np.cos(thetas_large)) / np.sqrt(thetas_large ** 2 - np.sin(thetas_large) ** 2)
    bound_phi = np.sqrt((np.pi ** 2 + 1.0) / (np.pi ** 2 - 1.0))
    print(f"  On [pi, 100]: max |phi| = {np.max(np.abs(phi_l)):.6f} <= {bound_phi:.6f}, min(cos(phi)-s0) = {np.min(np.cos(phi_l) - s0_l):.6f} >= {np.cos(bound_phi) - 1/np.pi:.6f}")
    assert np.max(np.abs(phi_l)) <= bound_phi + 1e-12
    assert np.min(np.cos(phi_l) - s0_l) > 0.1


def check_4_L_ge_3_and_convergence():
    print("\n=== CHECK 4: L >= 3 Arithmetic Progression Non-Vanishing & Finite-N Convergence ===")
    for L in [3, 4, 5]:
        taus = np.arange(1, L + 1, dtype=float)
        Q, Q1 = build_Q_Q1_analytical(taus)
        assert np.linalg.norm(Q - np.eye(L)) < 1e-14
        evals_raw = np.linalg.eigvals(Q1)
        assert np.max(np.abs(np.imag(evals_raw))) < 1e-14
        evals = np.real(evals_raw)
        assert np.all((evals > 0.0) & (evals < 1.0)), f"Eigenvalues outside (0,1): {evals}"
        F_val = 1.0
        for lam in evals:
            e = np.exp(-1j * 2.0 * np.pi * lam * taus)
            F_val *= float(np.linalg.norm((lam * np.eye(L) - Q1) @ e) ** 2)
        print(f"  L={L}, taus={taus.tolist()}: F(taus) = {F_val:.6e} > 0")
        assert F_val > 1e-12

    # Calibration against exact L=1 closed form: gamma = 18 * sigma^2 / (pi^2 * |beta|^2)
    beta1 = 1.3 - 0.7j
    sigma2 = 2.0
    gamma_L1_exact = 18.0 * sigma2 / (np.pi ** 2 * abs(beta1) ** 2)
    gamma_L1_grid, _, _ = eval_g_grid(np.array([1.5]), np.array([beta1]), sigma2=sigma2, n_grid=120)
    print(f"\n  L=1 calibration: exact gamma = {gamma_L1_exact:.8f}, grid gamma = {gamma_L1_grid:.8f}, rel err = {abs(gamma_L1_grid - gamma_L1_exact)/gamma_L1_exact:.3e}")
    assert abs(gamma_L1_grid - gamma_L1_exact) / gamma_L1_exact < 1e-3

    # Finite-N convergence and O(1/N) error rate
    scenarios = [
        ("L=1 (tau=1.5)", np.array([1.5]), np.array([1.3 - 0.7j])),
        ("L=2 (0, 1.4303 crit)", np.array([0.0, 1.4302966531242027]), np.array([1.0 + 0j, 0.7 - 1.1j])),
        ("L=2 (0, 2.3 quad)", np.array([0.0, 2.3]), np.array([1.0 + 0j, -1j])),
        ("L=3 (0, 1, 2 int)", np.array([0.0, 1.0, 2.0]), np.array([1.0 + 0j, 1j, -0.8 + 0.5j])),
        ("L=3 (0, 1.37, 3.14)", np.array([0.0, 1.37, 3.14]), np.array([1.0 + 0j, -0.5 + 0.8j, 1.2 - 0.3j])),
    ]
    print("\n  Finite-N convergence of min_{n<m} N^3 mu_{nm}/(f_n-f_m)^2 and max |disc - g(f_n,f_m)|:")
    for name, taus, betas in scenarios:
        g_min, _, _ = eval_g_grid(taus, betas, sigma2=1.0, n_grid=100)
        errs = []
        mins = []
        for N in [32, 64, 128, 256]:
            m_val, e_val = eval_discrete_mu_min(taus, betas, N, sigma2=1.0)
            mins.append(m_val)
            errs.append(e_val)
        # Check O(1/N) scaling: N * err should stabilize
        ratios = [N * e for N, e in zip([32, 64, 128, 256], errs)]
        print(f"  {name:22s}: gamma~{g_min:.4f} | N=32..256 min={mins[0]:.4f},{mins[1]:.4f},{mins[2]:.4f},{mins[3]:.4f} | N*max_err={ratios[0]:.2f},{ratios[1]:.2f},{ratios[2]:.2f},{ratios[3]:.2f}")
        assert mins[-1] > 0.5 * g_min
        assert errs[-1] < 0.6 * errs[-2]  # decaying as O(1/N)


if __name__ == "__main__":
    check_1_rosetta_stone()
    check_2_critical_tau_and_diagonal()
    check_3_L2_elementary_inequality()
    check_4_L_ge_3_and_convergence()
    print("\nALL R5 VERIFICATION CHECKS PASSED.")
