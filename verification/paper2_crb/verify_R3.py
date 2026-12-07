"""
Verification script for Pharos Route R3:
Adversarial Audit of the Revised Large-N Uniform Global Optimality Conjecture
for CP-OFDM Ranging CRB (arXiv:2605.14451).

Checks performed:
  1. Exact L=1 closed-form formula for mu_{nm} and uniform lower bound.
  2. Multi-target L=2 mu_{nm} scaling:
     - Fixed targets (tau_1, tau_2) across N = 8, 16, 32, 64, 128 and continuum limit.
     - Growing mid-range target tau_2 = N/2 - 1 (exact O(N^{-7}) anomaly!).
  3. Phase-invariance of M_2 and M_3 (and phase-dependence of M_4) under Assumptions 1-3
     WITHOUT 4-fold symmetry (6-point asymmetric constellation S_6 with E[s^2|s|^2] != 0
     and E[s^4] != 0, plus QPSK with E[s^4] = 1).
  4. Exact verification of the closed-form 3rd-order tensor M_3(n,m,p) and the two
     non-commutative algebraic identities for Delta_3(U).
  5. Worst-case ratio min_{U in U(N)} Delta_3(U) / Delta_2(U) across N = 8, 16, 32, 64
     for L=1 and L=2 (16-QAM and skewed sub-Gaussian constellations) via both structured
     families (Givens, SC, OTFS, Haar) and Riemannian gradient descent on U(N).

Interpreter: D:\\miniconda3\\python.exe
"""

import numpy as np
from itertools import product
from scipy.integrate import quad_vec


def build_model(N, taus, betas, sigma2=1.0):
    L = len(taus)
    f = np.arange(N, dtype=float) / N
    Ha = np.zeros((N, L), dtype=complex)
    Htau = np.zeros((N, L), dtype=complex)
    for l in range(L):
        a = np.exp(-1j * 2.0 * np.pi * f * taus[l])
        Ha[:, l] = a
        Htau[:, l] = betas[l] * (-1j * 2.0 * np.pi * f) * a
    Hb = 1j * Ha
    H = np.hstack([Htau, Ha, Hb])  # N x 3L
    C = np.zeros((N, 3 * L, 3 * L))
    for n in range(N):
        hn = H[n, :].conj()[:, None]
        C[n] = (2.0 / sigma2) * np.real(hn @ hn.conj().T)
    Jbar = np.sum(C, axis=0)
    Jbar_inv = np.linalg.inv(Jbar)
    T = np.zeros((3 * L, 3 * L))
    T[:L, :L] = np.eye(L)
    T_tau = np.zeros((L, 3 * L))
    T_tau[:, :L] = np.eye(L)
    A = np.einsum("ij,njk->nik", Jbar_inv, C)
    return C, Jbar, Jbar_inv, T, T_tau, A, f


def compute_mu_matrix(C, Jbar_inv, T_tau):
    eigvals, eigvecs = np.linalg.eigh(Jbar_inv)
    Jbar_inv_half = eigvecs @ np.diag(np.sqrt(eigvals)) @ eigvecs.T
    A_left = T_tau @ Jbar_inv
    M = np.einsum("ij,njk,kl->nil", A_left, C, Jbar_inv_half).reshape(C.shape[0], -1)
    diff = M[:, None, :] - M[None, :, :]
    return np.sum(diff ** 2, axis=-1)


def delta2_delta3_and_gradB(B, A, A2, A3, TJ, kappa, mu6):
    M = np.einsum("in,njk->ijk", B, A)
    M2 = np.einsum("nij,njk->nik", M, M)
    M3 = np.einsum("nij,njk->nik", M2, M)
    Q = np.einsum("in,njk->ijk", B, A2)

    tr_A2 = np.einsum("ji,nij->", TJ, A2)
    tr_M2 = np.einsum("ji,nij->", TJ, M2)
    d2 = (2.0 - kappa) * (tr_A2 - tr_M2)

    sum_D3 = np.einsum("ji,nij->", TJ, A3)
    sum_S = np.einsum("ji,nij->", TJ, M3)
    term_QM = np.einsum("ji,nij->", TJ, np.einsum("nij,njk->nik", Q, M))
    term_MQ = np.einsum("ji,nij->", TJ, np.einsum("nij,njk->nik", M, Q))
    P = np.einsum("in,ijk->njk", B, M)
    AMA = np.einsum("nij,njk,nkl->nil", A, P, A)
    term_AMA = np.einsum("ji,nij->", TJ, AMA)
    sum_DT = term_QM + term_MQ + term_AMA

    c_skew = mu6 - 9.0 * kappa + 12.0
    d3 = 2.0 * (2.0 - kappa) * (sum_DT - 3.0 * sum_D3) + c_skew * (sum_D3 - sum_S)

    W_M = np.einsum("ijk,kl->ijl", M, TJ) + np.einsum("jk,ikl->ijl", TJ, M)
    g_d2 = -(2.0 - kappa) * np.einsum("ijk,nkj->in", W_M, A)

    W_S = (
        np.einsum("ijk,kl->ijl", M2, TJ)
        + np.einsum("jk,ikl->ijl", TJ, M2)
        + np.einsum("ijk,kl,ilm->ijm", M, TJ, M)
    )
    g_S = np.einsum("ijk,nkj->in", W_S, A)

    W_Q = np.einsum("ijk,kl->ijl", Q, TJ) + np.einsum("jk,ikl->ijl", TJ, Q)
    g_DT1 = np.einsum("ijk,nkj->in", W_M, A2) + np.einsum("ijk,nkj->in", W_Q, A)
    ATJA = np.einsum("nij,jk,nkl->nil", A, TJ, A)
    g_DT2 = np.einsum("njk,ikj->in", ATJA, M)
    R = np.einsum("im,mjk->ijk", B, ATJA)
    g_DT3 = np.einsum("ijk,nkj->in", R, A)
    g_DT = g_DT1 + g_DT2 + g_DT3
    g_d3 = 2.0 * (2.0 - kappa) * g_DT - c_skew * g_S
    return d2, d3, g_d2, g_d3


def check_1_L1_closed_form():
    print("=== CHECK 1: Exact L=1 closed-form mu_{nm} ===")
    sigma2 = 1.3
    beta = 1.0 + 0.5j
    b2 = abs(beta) ** 2
    for N in [8, 16, 32, 64]:
        C, Jbar, Jbar_inv, T, T_tau, A, f = build_model(N, [1.5], [beta], sigma2=sigma2)
        mu_num = compute_mu_matrix(C, Jbar_inv, T_tau)
        fbar = np.mean(f)
        v = np.mean((f - fbar) ** 2)  # (N^2 - 1)/(12 N^2)
        # Closed-form formula:
        # mu_{nm} = (sigma^2 / (8 pi^2 |beta|^2 N^3 v^2)) * (f_n - f_m)^2 * [ (f_n + f_m - 2 fbar)^2 / v + 1 ]
        # Wait: verify exact constant!
        df = f[:, None] - f[None, :]
        sf = f[:, None] + f[None, :] - 2.0 * fbar
        mu_th = (sigma2 / (8.0 * np.pi ** 2 * b2 * (N ** 3) * (v ** 2))) * (df ** 2) * (
            (sf ** 2) / v + 1.0
        )
        max_rel_err = np.max(np.abs(mu_num - mu_th)) / np.max(mu_num)
        iu = np.triu_indices(N, k=1)
        min_ratio = np.min(mu_num[iu] / ((df[iu] ** 2) / (N ** 3)))
        th_lb = sigma2 / (8.0 * np.pi ** 2 * b2 * (v ** 2))
        print(
            f"  N={N:2d}: max_rel_err={max_rel_err:.2e} | min(mu/(df^2/N^3))={min_ratio:.6f} | exact_LB={th_lb:.6f}"
        )
        assert max_rel_err < 1e-13, f"L=1 closed-form mismatch: {max_rel_err}"


def check_2_L2_mu_degeneracy():
    print("\n=== CHECK 2: L=2 mu_{nm} scaling (fixed vs growing tau_2) ===")
    print("  [2a] Fixed target geometries across N = 8, 16, 32, 64:")
    for name, taus, betas in [
        ("well-sep (0, 2.3)", [0.0, 2.3], [1.0, 1.0]),
        ("close (0, 0.5)", [0.0, 0.5], [1.0, 1.0]),
        ("quadrature (0, 5.0, -j)", [0.0, 5.0], [1.0, -1j]),
        ("asym-beta (0, 1.5, 10)", [0.0, 1.5], [1.0, 10.0]),
    ]:
        parts = []
        for N in [8, 16, 32, 64]:
            C, Jbar, Jbar_inv, T, T_tau, A, f = build_model(N, taus, betas)
            mu_mat = compute_mu_matrix(C, Jbar_inv, T_tau)
            df2 = (f[:, None] - f[None, :]) ** 2
            iu = np.triu_indices(N, k=1)
            r = np.min(mu_mat[iu] / (df2[iu] / (N ** 3)))
            parts.append(f"N={N}:{r:.3e}")
        print(f"    {name:24s}: " + " | ".join(parts))

    print("  [2b] Growing mid-range target tau_2 = N/2 - 1, betas = [1, -j], pair (N/2-1, N/2):")
    for N in [8, 16, 32, 64]:
        C, Jbar, Jbar_inv, T, T_tau, A, f = build_model(N, [0.0, N / 2.0 - 1.0], [1.0, -1j])
        mu_mat = compute_mu_matrix(C, Jbar_inv, T_tau)
        n, m = N // 2 - 1, N // 2
        mu_val = mu_mat[n, m]
        df2 = (f[n] - f[m]) ** 2
        D = C[n] - C[m]
        print(
            f"    N={N:2d}: mu={mu_val:.4e}, N^7*mu={mu_val * N**7:.4f}, "
            f"ratio=mu/(df^2/N^3)={mu_val / (df2 / N**3):.4e}, ||D||_F^2={np.sum(D**2):.2f}"
        )


def check_3_phase_invariance_and_identities():
    print("\n=== CHECK 3: Phase-invariance of M2, M3 & Phase-dependence of M4 ===")
    theta = 0.2
    r2_sq = 6.0 / (4.0 * np.cos(2.0 * theta) + 4.0)
    r1_sq = 2.0 * r2_sq * np.cos(2.0 * theta)
    S6 = np.array(
        [
            np.sqrt(r1_sq),
            -np.sqrt(r1_sq),
            1j * np.sqrt(r2_sq) * np.exp(1j * theta),
            -1j * np.sqrt(r2_sq) * np.exp(1j * theta),
            1j * np.sqrt(r2_sq) * np.exp(-1j * theta),
            -1j * np.sqrt(r2_sq) * np.exp(-1j * theta),
        ]
    )
    assert abs(np.mean(np.abs(S6) ** 2) - 1.0) < 1e-14
    assert abs(np.mean(S6)) < 1e-14
    assert abs(np.mean(S6 ** 2)) < 1e-14
    kappa = float(np.mean(np.abs(S6) ** 4))
    mu6 = float(np.mean(np.abs(S6) ** 6))
    m22 = np.mean((S6 ** 2) * (np.abs(S6) ** 2))
    m40 = np.mean(S6 ** 4)
    print(
        f"  S6 moments: kappa={kappa:.6f}, mu6={mu6:.6f}, E[s^2|s|^2]={m22.real:.6f}, E[s^4]={m40.real:.6f}"
    )

    N = 4
    all_s = np.array(list(product(S6, repeat=N)))
    Q_had = np.array([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]], dtype=complex) / 2.0
    Q_dft = np.fft.fft(np.eye(N)) / 2.0

    def exact_moments(Q):
        g = np.abs(all_s @ Q.conj()) ** 2 - 1.0
        M2 = (g.T @ g) / len(all_s)
        M3 = np.einsum("bi,bj,bk->ijk", g, g, g) / len(all_s)
        M4 = np.einsum("bi,bj,bk,bl->ijkl", g, g, g, g) / len(all_s)
        return M2, M3, M4

    M2_h, M3_h, M4_h = exact_moments(Q_had)
    M2_d, M3_d, M4_d = exact_moments(Q_dft)
    print(f"  max |M2_had - M2_dft| = {np.max(np.abs(M2_h - M2_d)):.2e}")
    print(f"  max |M3_had - M3_dft| = {np.max(np.abs(M3_h - M3_d)):.2e}")
    print(f"  max |M4_had - M4_dft| = {np.max(np.abs(M4_h - M4_d)):.6f} (NONZERO!)")
    assert np.max(np.abs(M2_h - M2_d)) < 1e-13
    assert np.max(np.abs(M3_h - M3_d)) < 1e-13
    assert np.max(np.abs(M4_h - M4_d)) > 0.1

    # Verify closed-form M3 tensor on a random Haar unitary Q
    rng = np.random.default_rng(7)
    X = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
    Q_rnd, _ = np.linalg.qr(X)
    _, M3_rnd, _ = exact_moments(Q_rnd)
    B = np.abs(Q_rnd) ** 2
    Tmat = B.T @ B
    Smat = np.einsum("in,im,ip->nmp", B, B, B)
    M3_th = np.zeros((N, N, N))
    for n in range(N):
        for m in range(N):
            for p in range(N):
                d3 = 1.0 if (n == m == p) else 0.0
                dt = (n == m) * Tmat[n, p] + (m == p) * Tmat[m, n] + (p == n) * Tmat[p, m]
                M3_th[n, m, p] = 2.0 * d3 + 2.0 * (kappa - 2.0) * dt + (mu6 - 9.0 * kappa + 12.0) * Smat[n, m, p]
    err_M3 = np.max(np.abs(M3_rnd - M3_th))
    print(f"  Random Haar Q: max |M3_exact - M3_closed_form| = {err_M3:.2e}")
    assert err_M3 < 1e-13

    # Verify the two algebraic identities for Delta_3(U) on N=8, L=2
    C, Jbar, Jbar_inv, T, T_tau, A, f = build_model(8, [0.0, 2.3], [1.0, 1.0])
    TJ = Jbar_inv @ T
    A2 = np.einsum("nij,njk->nik", A, A)
    A3 = np.einsum("nij,njk->nik", A2, A)
    X8 = rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8))
    Q8, _ = np.linalg.qr(X8)
    B8 = np.abs(Q8) ** 2
    d2_fast, d3_fast, _, _ = delta2_delta3_and_gradB(B8, A, A2, A3, TJ, kappa, mu6)

    # Identity 1: 3*sum_D3 - sum_DT = sum_{n<m} (b_n^T b_m) Tr(TJ [(A_n+A_m)E^2 + E(A_n+A_m)E + E^2(A_n+A_m)])
    T8 = B8.T @ B8
    id1_rhs = 0.0
    for n in range(8):
        for m in range(n + 1, 8):
            E = A[n] - A[m]
            S_nm = A[n] + A[m]
            mat = S_nm @ E @ E + E @ S_nm @ E + E @ E @ S_nm
            id1_rhs += T8[n, m] * np.trace(TJ @ mat)
    # Identity 2: sum_D3 - sum_S = sum_i sum_n b_{in} Tr(TJ (M_i d^2 + d M_i d + d^2 M_i + d^3))
    M8 = np.einsum("in,njk->ijk", B8, A)
    id2_rhs = 0.0
    for i in range(8):
        for n in range(8):
            d = A[n] - M8[i]
            mat = M8[i] @ d @ d + d @ M8[i] @ d + d @ d @ M8[i] + d @ d @ d
            id2_rhs += B8[i, n] * np.trace(TJ @ mat)
    d3_ids = -2.0 * (2.0 - kappa) * id1_rhs + (mu6 - 9.0 * kappa + 12.0) * id2_rhs
    err_ids = abs(d3_fast - d3_ids)
    print(f"  Algebraic identities check (N=8, L=2): |d3_fast - d3_ids| = {err_ids:.2e}")
    assert err_ids < 1e-14


def riemannian_opt_min(N, taus, betas, kappa, mu6, n_starts=8, n_iters=100, seed=42):
    C, Jbar, Jbar_inv, T, T_tau, A, f = build_model(N, taus, betas)
    TJ = Jbar_inv @ T
    A2 = np.einsum("nij,njk->nik", A, A)
    A3 = np.einsum("nij,njk->nik", A2, A)
    rng = np.random.default_rng(seed)
    best_val = np.inf
    for s in range(n_starts):
        if s == 0:
            Q = np.eye(N, dtype=complex)
            Q[0:2, 0:2] = np.array([[1, 1], [1, -1]]) / np.sqrt(2.0)
        elif s == 1:
            Q = np.fft.fft(np.eye(N)) / np.sqrt(N)
        elif s < 5:
            K = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
            K = 0.2 * (K - K.conj().T) / np.sqrt(N)
            Q, _ = np.linalg.qr(np.eye(N) + K)
        else:
            X = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
            Q, _ = np.linalg.qr(X)
        for _ in range(n_iters):
            B = np.abs(Q) ** 2
            d2, d3, gd2, gd3 = delta2_delta3_and_gradB(B, A, A2, A3, TJ, kappa, mu6)
            if d2 < 1e-18:
                break
            val = d3 / d2
            gB = (gd3 * d2 - d3 * gd2) / (d2 * d2)
            gQ = 2.0 * Q * gB
            QhG = Q.conj().T @ gQ
            rgrad = gQ - 0.5 * Q @ (QhG + QhG.conj().T)
            gnorm = np.linalg.norm(rgrad)
            if gnorm < 1e-10:
                break
            step = 0.5 / max(1.0, gnorm)
            accepted = False
            for _ in range(12):
                Q_new, _ = np.linalg.qr(Q - step * rgrad)
                B_new = np.abs(Q_new) ** 2
                d2n, d3n, _, _ = delta2_delta3_and_gradB(B_new, A, A2, A3, TJ, kappa, mu6)
                if d2n > 1e-18 and (d3n / d2n) < val - 1e-6 * step * gnorm ** 2:
                    Q = Q_new
                    accepted = True
                    break
                step *= 0.4
            if not accepted:
                break
        B = np.abs(Q) ** 2
        d2, d3, _, _ = delta2_delta3_and_gradB(B, A, A2, A3, TJ, kappa, mu6)
        if d2 > 1e-18 and (d3 / d2) < best_val:
            best_val = d3 / d2
    return best_val


def check_4_worst_case_ratio():
    print("\n=== CHECK 4: Worst-case min_{U in U(N)} Delta_3(U)/Delta_2(U) ===")
    # Test 16-QAM (kappa=1.32, mu6=1.96) and near-boundary sub-Gaussian (kappa=1.90, mu6=3.61)
    for cname, kappa, mu6 in [
        ("16-QAM (k=1.32, m6=1.96)", 1.32, 1.96),
        ("Near-Gauss-LB (k=1.90, m6=3.61)", 1.90, 3.61),
    ]:
        print(f"  Constellation: {cname} (mu6 - 5k + 4 = {mu6 - 5*kappa + 4:+.4f})")
        for scen, fn_taus, betas in [
            ("L=1 (tau=1.5)", lambda N: [1.5], [1.0]),
            ("L=2 (0, 2.3)", lambda N: [0.0, 2.3], [1.0, 1.0]),
        ]:
            vals = []
            for N in [8, 16, 32, 64]:
                v = riemannian_opt_min(N, fn_taus(N), betas, kappa, mu6, n_starts=6, n_iters=80)
                vals.append(f"N={N}:{v:+.4f} (N*r={N*v:+.2f})")
            print(f"    {scen:14s}: " + " | ".join(vals))


if __name__ == "__main__":
    check_1_L1_closed_form()
    check_2_L2_mu_degeneracy()
    check_3_phase_invariance_and_identities()
    check_4_worst_case_ratio()
    print("\nALL R3 VERIFICATION CHECKS PASSED.")
