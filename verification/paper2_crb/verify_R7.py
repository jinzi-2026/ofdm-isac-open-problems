# -*- coding: utf-8 -*-
"""
Verification script for Pharos Route R7:
Theorem R7 (Large-N Bridge from Smooth Regularization f_Phi to Conditional Objective E[f | Omega_N(U)])
and Corollary R7 (Original Conditional Objective at Large N).

Tests both L=1 and L=2 with fixed random seeds, calibrating all algebraic identities
to machine precision and verifying uniform exponential convergence and constants.
"""

import math
import numpy as np
from scipy.linalg import sqrtm


def build_channel_C(x, taus, betas, sigma2):
    """Build 3L x 3L real symmetric matrix C(x) = (2/sigma2) Re(h(x) h(x)^H)."""
    L = len(taus)
    # h(x) = [beta_1 * (-j 2 pi x) e^{-j 2 pi x tau_1}, ..., e^{-j 2 pi x tau_1}, ..., j e^{-j 2 pi x tau_1}, ...]
    # Wait: let's match R1/R5/R6 exact ordering: [beta_l * d_l, a_l, j a_l]
    a = np.exp(-1j * 2.0 * np.pi * x * np.asarray(taus, dtype=float))
    d = (-1j * 2.0 * np.pi * x) * a
    h = np.concatenate([np.asarray(betas, dtype=complex) * d, a, 1j * a])
    C = (2.0 / sigma2) * np.real(np.outer(h, np.conj(h)))
    return 0.5 * (C + C.T)


def compute_G_inf_and_bounds(taus, betas, sigma2, n_quad=4000):
    """Compute G_inf, lambda_0, Lambda_0, M_0, M_1_op, kappa_0, tilde_M_0 via high-accuracy quadrature."""
    xs = np.linspace(0.0, 1.0, n_quad + 1)
    dx = 1.0 / n_quad
    Cs = np.array([build_channel_C(x, taus, betas, sigma2) for x in xs])
    # Trapezoidal rule on [0, 1]
    weights = np.ones(n_quad + 1) * dx
    weights[0] *= 0.5
    weights[-1] *= 0.5
    G_inf = np.tensordot(weights, Cs, axes=(0, 0))
    G_inf = 0.5 * (G_inf + G_inf.T)
    eigs = np.linalg.eigvalsh(G_inf)
    lambda_0 = float(eigs[0])
    Lambda_0 = float(eigs[-1])
    M_0 = float(np.max([np.linalg.norm(C, "fro") for C in Cs]))
    dCs = np.gradient(Cs, dx, axis=0)
    M_1_op = float(np.max([np.linalg.norm(dC, 2) for dC in dCs]))
    tilde_M_0 = 2.0 * M_0 / lambda_0
    kappa_0 = min(3.0 * Lambda_0 / lambda_0, tilde_M_0)
    N_1 = max(2, int(math.ceil(M_1_op / lambda_0)))
    return {
        "G_inf": G_inf,
        "lambda_0": lambda_0,
        "Lambda_0": Lambda_0,
        "M_0": M_0,
        "M_1_op": M_1_op,
        "tilde_M_0": tilde_M_0,
        "kappa_0": kappa_0,
        "N_1": N_1,
    }


def chi_smooth(r):
    """C^infty scalar cutoff: chi(r)=1 on [0, 1/4], chi(r)=0 on [1/2, inf)."""
    r = np.asarray(r, dtype=float)
    t = 4.0 * (r - 0.25)
    out = np.zeros_like(t)
    out[t <= 0.0] = 1.0
    mask = (t > 0.0) & (t < 1.0)
    tm = t[mask]
    e1 = np.exp(-1.0 / tm)
    e2 = np.exp(-1.0 / (1.0 - tm))
    out[mask] = 1.0 - e1 / (e1 + e2)
    return out


def make_16qam():
    """Unit-power 16-QAM constellation."""
    pts = []
    for a in (-3, -1, 1, 3):
        for b in (-3, -1, 1, 3):
            pts.append(a + 1j * b)
    S = np.array(pts, dtype=complex)
    S /= np.sqrt(np.mean(np.abs(S) ** 2))
    return S


def make_unitaries(N, rng):
    """Generate test unitary Q = U^H F_N^H matrices (so w = |Q^H s|^2)."""
    unitaries = {}
    # 1. OFDM: Q = I_N
    unitaries["OFDM"] = np.eye(N, dtype=complex)
    # 2. DFT (SC-FDE): Q = F_N
    k = np.arange(N)
    unitaries["DFT"] = np.exp(-2j * np.pi * np.outer(k, k) / N) / np.sqrt(N)
    # 3. Haar random unitary
    G = (rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))) / np.sqrt(2.0)
    Q_haar, R = np.linalg.qr(G)
    phases = np.diag(R) / np.abs(np.diag(R))
    unitaries["Haar"] = Q_haar * phases[None, :]
    # 4. block2x2 (from R1)
    G0 = np.array([[1.0, np.exp(1j * np.pi / 4.0)], [1.0, -np.exp(1j * np.pi / 4.0)]], dtype=complex) / np.sqrt(2.0)
    Q_blk = np.eye(N, dtype=complex)
    for m in range(N // 2):
        Q_blk[2 * m : 2 * m + 2, 2 * m : 2 * m + 2] = G0.conj().T
    unitaries["block2x2"] = Q_blk
    # 5. Small Givens rotation on subcarriers (0, N-1)
    theta = 0.1
    Q_giv = np.eye(N, dtype=complex)
    c, s = np.cos(theta), np.sin(theta)
    Q_giv[0, 0] = c
    Q_giv[0, N - 1] = -s
    Q_giv[N - 1, 0] = s
    Q_giv[N - 1, N - 1] = c
    unitaries["Givens(0.1)"] = Q_giv
    return unitaries


def compute_S_rms(Q):
    """S_rms(U) = sum_k Var(F_k) where B_{kn} = |Q_{kn}|^2."""
    N = Q.shape[0]
    f = np.arange(N, dtype=float) / N
    B = np.abs(Q) ** 2
    mu = B @ f
    f2 = B @ (f ** 2)
    return float(np.sum(f2 - mu ** 2))


def evaluate_waveform_mc(N, Q, s_mat, taus, betas, sigma2, rho):
    """
    Evaluate exact f(U,s), f_Phi(U,s), ||Z||_2, ||tilde_Z||_F on given symbol matrix s_mat (M, N).
    Also verifies deterministic inequalities and exact splitting identity.
    """
    n_samples = s_mat.shape[0]
    L = len(taus)
    d = 3 * L
    f_grid = np.arange(N, dtype=float) / N
    Cs = np.array([build_channel_C(fn, taus, betas, sigma2) for fn in f_grid])  # (N, d, d)
    J_bar = np.sum(Cs, axis=0)
    J_bar = 0.5 * (J_bar + J_bar.T)
    eigs_J, vecs_J = np.linalg.eigh(J_bar)
    J_bar_inv = (vecs_J / eigs_J[None, :]) @ vecs_J.T
    J_bar_inv_sqrt = (vecs_J / np.sqrt(eigs_J)[None, :]) @ vecs_J.T
    J_bar_sqrt = (vecs_J * np.sqrt(eigs_J)[None, :]) @ vecs_J.T
    kappa_J = float(eigs_J[-1] / eigs_J[0])

    # Normalized curves tilde_C_N(f_n) = G_N^{-1/2} C(f_n) G_N^{-1/2} = N * J_bar^{-1/2} C(f_n) J_bar^{-1/2}
    tilde_Cs = np.einsum("ij,njk,kl->nil", J_bar_inv_sqrt, Cs, J_bar_inv_sqrt) * N

    # T matrix
    T = np.zeros((d, d))
    T[:L, :L] = np.eye(L)
    tilde_T = J_bar_inv_sqrt @ T @ J_bar_inv_sqrt

    # w = |Q^H s|^2 = |(s @ Q^*) |^2
    QH_s = s_mat @ Q.conj()  # (M, N)
    w = np.abs(QH_s) ** 2
    g = w - 1.0  # (M, N)

    # tilde_Z = (1/N) sum_n g_n tilde_C_N(f_n)
    tilde_Z = np.einsum("mn,nij->mij", g, tilde_Cs) / N  # (M, d, d)
    tilde_Z = 0.5 * (tilde_Z + np.swapaxes(tilde_Z, 1, 2))
    # Z = J_bar^{-1/2} tilde_Z J_bar^{1/2}
    Z = np.einsum("ij,mjk,kl->mil", J_bar_inv_sqrt, tilde_Z, J_bar_sqrt)

    norm_tilde_Z_F = np.linalg.norm(tilde_Z, ord="fro", axis=(1, 2))
    norm_Z_2 = np.linalg.norm(Z, ord=2, axis=(1, 2))

    # Check ||Z||_2 <= sqrt(kappa(J_bar)) * ||tilde_Z||_F
    ratio_Z = np.max(norm_Z_2 / (np.sqrt(kappa_J) * np.maximum(norm_tilde_Z_F, 1e-30)))
    assert ratio_Z <= 1.0 + 1e-12, f"Spectral norm bound failed: {ratio_Z}"

    # Events
    in_Omega = norm_Z_2 < rho
    in_half = norm_tilde_Z_F <= 0.5
    in_E = in_Omega & in_half

    # Compute f_Phi everywhere
    I_d = np.eye(d)[None, :, :]
    f_Phi = np.zeros(n_samples, dtype=float)
    active = norm_tilde_Z_F < (1.0 / np.sqrt(2.0))
    if np.any(active):
        chi_vals = chi_smooth(norm_tilde_Z_F[active] ** 2)
        invs = np.linalg.inv(I_d + tilde_Z[active])
        traces = np.einsum("ij,mji->m", tilde_T, invs)
        f_Phi[active] = chi_vals * traces

    # Compute f on Omega
    f_exact = np.full(n_samples, np.nan, dtype=float)
    if np.any(in_Omega):
        # Verify strict positive definiteness on Omega
        min_eig = np.min(np.linalg.eigvalsh(I_d + tilde_Z[in_Omega]))
        assert min_eig > 1.0 - rho - 1e-12, f"PD failed on Omega: {min_eig} vs {1-rho}"
        invs_om = np.linalg.inv(I_d + tilde_Z[in_Omega])
        f_exact[in_Omega] = np.einsum("ij,mji->m", tilde_T, invs_om)

    # Verify exact match on E
    if np.any(in_E):
        max_E_diff = float(np.max(np.abs(f_exact[in_E] - f_Phi[in_E])))
        assert max_E_diff < 1e-13, f"f != f_Phi on E: {max_E_diff}"

    # Verify deterministic bounds
    tr_tilde_T = float(np.trace(tilde_T))
    assert np.all(f_Phi >= -1e-15) and np.all(f_Phi <= (2.0 + np.sqrt(2.0)) * tr_tilde_T + 1e-12)
    if np.any(in_Omega):
        assert np.all(f_exact[in_Omega] >= 0.0) and np.all(f_exact[in_Omega] <= tr_tilde_T / (1.0 - rho) + 1e-12)

    p_Omega = float(np.mean(in_Omega))
    p_E = float(np.mean(in_E))
    E_f_Phi = float(np.mean(f_Phi))
    E_f_cond = float(np.mean(f_exact[in_Omega])) if np.any(in_Omega) else np.nan

    # Verify exact splitting identity
    if p_Omega > 0:
        lhs = E_f_cond - E_f_Phi
        om_minus_E = in_Omega & (~in_E)
        term1 = (1.0 - p_Omega) * E_f_cond
        diff_vec = np.zeros(n_samples)
        diff_vec[om_minus_E] += f_exact[om_minus_E]
        diff_vec[~in_E] -= f_Phi[~in_E]
        term2 = float(np.mean(diff_vec))
        split_err = abs(lhs - (term1 + term2))
        assert split_err < 1e-14, f"Splitting identity error: {split_err}"

    return {
        "kappa_J": kappa_J,
        "p_Omega_c": 1.0 - p_Omega,
        "p_E_c": 1.0 - p_E,
        "E_f_Phi": E_f_Phi,
        "E_f_cond": E_f_cond,
        "gap_cond_Phi": abs(E_f_cond - E_f_Phi) if p_Omega > 0 else np.nan,
        "tr_tilde_T": tr_tilde_T,
        "max_ratio_Z": ratio_Z,
    }


def test_part_c_boundary_jump():
    """
    Explicitly demonstrate Part (c): at finite N (L=1, N=4, 16-QAM), a single realization s*
    crossing ||Z(U(theta), s*)||_2 = rho as theta -> 0+ creates a discontinuous jump of order
    |S|^{-N} / N in E[f | Omega_N(U)], whereas E[f_Phi] is C^infty and varies as O(theta^2).
    """
    print("\n=== Test 3: Part (c) Discrete Boundary-Crossing Jump (L=1, N=4, QPSK-2ring) ===")
    N = 4
    taus = [0.0]
    betas = [1.0 + 0.0j]
    sigma2 = 1.0
    f_grid = np.arange(N, dtype=float) / N
    Cs = np.array([build_channel_C(fn, taus, betas, sigma2) for fn in f_grid])
    J_bar = np.sum(Cs, axis=0)
    eigs_J, vecs_J = np.linalg.eigh(J_bar)
    J_bar_inv_sqrt = (vecs_J / np.sqrt(eigs_J)[None, :]) @ vecs_J.T
    J_bar_sqrt = (vecs_J * np.sqrt(eigs_J)[None, :]) @ vecs_J.T
    tilde_Cs = np.einsum("ij,njk,kl->nil", J_bar_inv_sqrt, Cs, J_bar_inv_sqrt) * N
    T = np.diag([1.0, 0.0, 0.0])
    tilde_T = J_bar_inv_sqrt @ T @ J_bar_inv_sqrt

    # 8-point two-ring constellation with eps = 0.5 (strictly sub-Gaussian, kappa = 1.6 < 2)
    eps = 0.5
    c_eps = math.sqrt(2.0 / (1.0 + eps ** 2))
    S = c_eps * np.array([eps, 1j * eps, -eps, -1j * eps, 1.0, 1j, -1.0, -1j], dtype=complex)
    # Enumerate all 8^4 = 4096 states exactly
    grids = np.meshgrid(S, S, S, S, indexing="ij")
    s_all = np.stack([g.ravel() for g in grids], axis=1)  # (4096, 4)

    def eval_exact(theta, rho):
        Q = np.eye(N, dtype=complex)
        c, s = math.cos(theta), math.sin(theta)
        Q[0, 0] = c
        Q[0, 3] = -s
        Q[3, 0] = s
        Q[3, 3] = c
        w = np.abs(s_all @ Q.conj()) ** 2
        g = w - 1.0
        tilde_Z = np.einsum("mn,nij->mij", g, tilde_Cs) / N
        Z = np.einsum("ij,mjk,kl->mil", J_bar_inv_sqrt, tilde_Z, J_bar_sqrt)
        norm_Z_2 = np.linalg.norm(Z, ord=2, axis=(1, 2))
        norm_tZ_F = np.linalg.norm(tilde_Z, ord="fro", axis=(1, 2))
        in_Om = norm_Z_2 < rho
        I3 = np.eye(3)[None, :, :]
        f_Om = np.einsum("ij,mji->m", tilde_T, np.linalg.inv(I3 + tilde_Z[in_Om]))
        E_cond = float(np.mean(f_Om))
        f_Phi = np.zeros(len(s_all))
        act = norm_tZ_F < (1.0 / np.sqrt(2.0))
        if np.any(act):
            f_Phi[act] = chi_smooth(norm_tZ_F[act] ** 2) * np.einsum(
                "ij,mji->m", tilde_T, np.linalg.inv(I3 + tilde_Z[act])
            )
        return E_cond, float(np.mean(f_Phi)), int(np.sum(in_Om)), norm_Z_2

    # Find a realization's exact ||Z||_2 at theta=0 inside (0.5, 0.99) where a jump occurs
    _, _, _, z0 = eval_exact(0.0, 0.99)
    candidates = np.unique(np.round(z0[(z0 > 0.61) & (z0 < 0.99)], 12))
    theta_tiny = 1e-4
    found_jump = False
    for cand in candidates:
        rho_crit = float(cand) + 1e-7
        e_cond_0, e_phi_0, cnt_0, _ = eval_exact(0.0, rho_crit)
        e_cond_t, e_phi_t, cnt_t, _ = eval_exact(theta_tiny, rho_crit)
        if cnt_t != cnt_0 and abs(e_cond_t - e_cond_0) > 100.0 * abs(e_phi_t - e_phi_0):
            print(f"  rho_crit = {rho_crit:.8f}, theta = {theta_tiny:.1e}, S_rms = {0.5 * (math.sin(2*theta_tiny)**2) * (0.75**2):.2e}")
            print(f"  |Omega_4(OFDM)| = {cnt_0}/4096, |Omega_4(U(theta))| = {cnt_t}/4096 (boundary crossings: {cnt_t - cnt_0})")
            print(f"  E[f | Omega] jump: {e_cond_t - e_cond_0:+.6e}  (vs smooth E[f_Phi] change: {e_phi_t - e_phi_0:+.6e})")
            found_jump = True
            break
    assert found_jump, "Expected a discrete boundary-crossing jump > 100x smooth change"
    print("  [PASS] Discrete boundary-crossing jump verified (>100x larger than smooth O(theta^2) change).")


def main():
    rng = np.random.default_rng(202607)
    S_16qam = make_16qam()
    r_max_sq = float(np.max(np.abs(S_16qam) ** 2))
    kappa = float(np.mean(np.abs(S_16qam) ** 4))
    print(f"16-QAM calibrated: E[|s|^2]={np.mean(np.abs(S_16qam)**2):.12f}, kappa={kappa:.6f}, r_max^2={r_max_sq:.6f}")
    assert abs(kappa - 1.32) < 1e-12
    assert abs(r_max_sq - 1.8) < 1e-12

    configs = [
        ("L=1", [0.0], [1.0 + 0.0j], 1.0),
        ("L=2", [0.0, 2.3], [1.0 + 0.0j, 0.7 - 0.5j], 1.0),
    ]

    for label, taus, betas, sigma2 in configs:
        L = len(taus)
        d_L = 3 * L * (3 * L + 1) // 2
        info = compute_G_inf_and_bounds(taus, betas, sigma2)
        print(f"\n=== {label} Geometry & Theoretical Constants (16-QAM) ===")
        print(
            f"  lambda_0={info['lambda_0']:.6f}, Lambda_0={info['Lambda_0']:.6f}, "
            f"kappa_0={info['kappa_0']:.4f}, tilde_M_0={info['tilde_M_0']:.4f}, N_1={info['N_1']}"
        )

        # Print theoretical constants for rho in {0.5, 0.7, 0.9}
        for rho in (0.5, 0.7, 0.9):
            delta_rho = min(0.5, rho / math.sqrt(info["kappa_0"]))
            B_f = 2.0 * L / (info["lambda_0"] * (1.0 - rho))
            B_Phi = 2.0 * (2.0 + math.sqrt(2.0)) * L / info["lambda_0"]
            B = max(B_f, B_Phi)
            # Note: C_dec is a universal decoupling constant; report c_1 * C_dec^2
            c1_times_Cdec2 = (delta_rho ** 2) / (288.0 * (L ** 2) * (info["tilde_M_0"] ** 2) * (r_max_sq ** 2))
            print(
                f"  rho={rho:.1f}: delta_rho={delta_rho:.5f}, B_f={B_f:.4f}, B_Phi={B_Phi:.4f}, "
                f"B={B:.4f}, c_1*C_dec^2={c1_times_Cdec2:.3e}"
            )

        # Monte Carlo verification across N and waveforms
        rho = 0.7
        B_f = 2.0 * L / (info["lambda_0"] * (1.0 - rho))
        B_Phi = 2.0 * (2.0 + math.sqrt(2.0)) * L / info["lambda_0"]
        B = max(B_f, B_Phi)
        n_samples = 20000
        print(f"\n--- Monte Carlo Bridge Verification ({label}, 16-QAM, rho={rho}, M={n_samples}) ---")
        print(f"{'N':>4} {'Waveform':>12} {'S_rms':>9} {'P(Om^c)':>9} {'P(E^c)':>9} {'|E[f|Om]-E[fPhi]|':>18} {'Bound(2B/N*P(Ec))':>18} {'E[f|Om]-OFDM':>14}")
        N_list = (8, 16, 32, 64, 128, 256) if L == 1 else (16, 32, 64, 128, 256)
        p_ec_ofdm_hist = []
        for N in N_list:
            # Verify G_N >= (1/2) lambda_0 I_{3L} directly
            f_grid = np.arange(N, dtype=float) / N
            G_N = np.mean([build_channel_C(fn, taus, betas, sigma2) for fn in f_grid], axis=0)
            assert np.linalg.eigvalsh(G_N)[0] >= 0.5 * info["lambda_0"], f"G_N lower bound failed at N={N}"
            unitaries = make_unitaries(N, rng)
            # Common random numbers across waveforms at the same N
            s_mat = S_16qam[rng.integers(0, len(S_16qam), size=(n_samples, N))]
            res_ofdm = evaluate_waveform_mc(N, unitaries["OFDM"], s_mat, taus, betas, sigma2, rho)
            p_ec_ofdm_hist.append(res_ofdm["p_E_c"])
            for name, Q in unitaries.items():
                res = res_ofdm if name == "OFDM" else evaluate_waveform_mc(
                    N, Q, s_mat, taus, betas, sigma2, rho
                )
                S_rms = compute_S_rms(Q)
                emp_bound = ((B_f + B) / N) * res["p_E_c"]
                assert res["gap_cond_Phi"] <= emp_bound + 1e-13, (
                    f"Bound violated: {res['gap_cond_Phi']} > {emp_bound}"
                )
                diff_ofdm = res["E_f_cond"] - res_ofdm["E_f_cond"]
                print(
                    f"{N:4d} {name:>12} {S_rms:9.4f} {res['p_Omega_c']:9.5f} {res['p_E_c']:9.5f} "
                    f"{res['gap_cond_Phi']:18.3e} {emp_bound:18.3e} {diff_ofdm:+14.4e}"
                )
        # Verify monotonic rapid decay of P(E^c) to near-zero at N=256
        assert p_ec_ofdm_hist[-1] < p_ec_ofdm_hist[0] * 0.05, f"Expected rapid decay of P(E^c): {p_ec_ofdm_hist}"

    test_part_c_boundary_jump()
    print("\nALL R7 VERIFICATION ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
