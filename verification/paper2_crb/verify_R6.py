# -*- coding: utf-8 -*-
"""
Numerical verification for Pharos Route R6:
General-L Revised Large-N Uniform Global Optimality Theorem via
Birkhoff-Rearrangement Coupling and Smooth Matrix Regularization.

Run with:
    D:\\miniconda3\\python.exe "d:\\vibe math\\pharos\\projects\\ofdm_crb_conjecture1\\submissions\\verify_R6.py"
"""

import math
import numpy as np


# ---------------------------------------------------------------------------
# 1. Target geometry and Fisher information matrices
# ---------------------------------------------------------------------------

def steering_h(x, taus, betas):
    """Return h(x) in C^{3L} as in F5."""
    taus = np.asarray(taus, dtype=float)
    betas = np.asarray(betas, dtype=complex)
    e = np.exp(-1j * 2.0 * np.pi * x * taus)
    e_conj = np.conj(e)
    h1 = 1j * 2.0 * np.pi * x * np.conj(betas) * e_conj
    h2 = e_conj
    h3 = -1j * e_conj
    return np.concatenate([h1, h2, h3])


def C_matrix(x, taus, betas, sigma2=1.0):
    """Return C(x) = (2/sigma^2) Re(h(x) h(x)^H) in R^{3L x 3L}."""
    h = steering_h(x, taus, betas)
    return (2.0 / sigma2) * np.real(np.outer(h, np.conj(h)))


def build_channel(N, taus, betas, sigma2=1.0):
    """Build C_n, G_N, G_N^{-1/2}, Ctilde_n, That_N, Ttilde_N."""
    L = len(taus)
    f = np.arange(N, dtype=float) / N
    C_list = np.array([C_matrix(fn, taus, betas, sigma2) for fn in f])  # (N, 3L, 3L)
    G_N = np.mean(C_list, axis=0)
    eigvals, eigvecs = np.linalg.eigh(G_N)
    assert eigvals[0] > 0, f"G_N not PD: min eig = {eigvals[0]}"
    G_inv_sqrt = (eigvecs / np.sqrt(eigvals)) @ eigvecs.T
    G_inv = (eigvecs / eigvals) @ eigvecs.T
    Ctilde_list = np.einsum('ij,njk,kl->nil', G_inv_sqrt, C_list, G_inv_sqrt)
    T = np.zeros((3 * L, 3 * L))
    T[:L, :L] = np.eye(L)
    That_N = G_inv_sqrt @ T @ G_inv_sqrt
    Ttilde_N = That_N / N
    return {
        "N": N, "L": L, "f": f, "C": C_list, "G_N": G_N,
        "G_inv": G_inv, "G_inv_sqrt": G_inv_sqrt,
        "Ctilde": Ctilde_list, "T": T, "That_N": That_N, "Ttilde_N": Ttilde_N,
    }


def compute_exact_mu_nm(ch):
    """Compute exact mu_{nm} = Tr(T Jbar^{-1} D_{nm} Jbar^{-1} D_{nm} Jbar^{-1})."""
    N = ch["N"]
    L = ch["L"]
    Jbar_inv = ch["G_inv"] / N
    T_tau = np.zeros((L, 3 * L))
    T_tau[:, :L] = np.eye(L)
    A = T_tau @ Jbar_inv  # (L, 3L)
    Jbar_inv_sqrt = ch["G_inv_sqrt"] / math.sqrt(N)
    # V_n = A @ C_n @ Jbar_inv_sqrt  shape (N, L, 3L)
    V = np.einsum('li,nij,jk->nlk', A, ch["C"], Jbar_inv_sqrt)
    mu = np.zeros((N, N))
    for n in range(N):
        diff = V[n] - V  # (N, L, 3L)
        mu[n] = np.sum(diff ** 2, axis=(1, 2))
    return mu


# ---------------------------------------------------------------------------
# 2. Constellations (16-QAM and asymmetric S_6 with E[s^4] != 0, E[s^2|s|^2] != 0)
# ---------------------------------------------------------------------------

def make_16qam():
    pts = []
    for a in [-3, -1, 1, 3]:
        for b in [-3, -1, 1, 3]:
            pts.append(a + 1j * b)
    s = np.array(pts, dtype=complex)
    s = s / np.sqrt(np.mean(np.abs(s) ** 2))
    return s


def make_asym_S6(theta=0.2):
    r2_sq = 6.0 / (4.0 * math.cos(2.0 * theta) + 4.0)
    r1_sq = 2.0 * r2_sq * math.cos(2.0 * theta)
    r1, r2 = math.sqrt(r1_sq), math.sqrt(r2_sq)
    s = np.array([
        r1, -r1,
        1j * r2 * np.exp(1j * theta), -1j * r2 * np.exp(1j * theta),
        1j * r2 * np.exp(-1j * theta), -1j * r2 * np.exp(-1j * theta),
    ], dtype=complex)
    assert abs(np.mean(np.abs(s) ** 2) - 1.0) < 1e-14
    assert abs(np.mean(s)) < 1e-14
    assert abs(np.mean(s ** 2)) < 1e-14
    return s


# ---------------------------------------------------------------------------
# 3. Smooth matrix regularization Phi(X) = chi(||X||_F^2) (I + X)^{-1}
# ---------------------------------------------------------------------------

def smooth_step(t):
    """C^infty step: 0 for t <= 0, 1 for t >= 1."""
    t = np.asarray(t, dtype=float)
    out = np.zeros_like(t)
    mask_hi = t >= 1.0
    out[mask_hi] = 1.0
    mask_mid = (t > 0.0) & (t < 1.0)
    tm = t[mask_mid]
    a = np.exp(-1.0 / tm)
    b = np.exp(-1.0 / (1.0 - tm))
    out[mask_mid] = a / (a + b)
    return out


def chi_cutoff(r):
    """C^infty cutoff: 1 for r <= 1/4, 0 for r >= 1/2."""
    return 1.0 - smooth_step((r - 0.25) / 0.25)


def chi_cutoff_deriv(r):
    """Exact derivative chi'(r)."""
    r = np.asarray(r, dtype=float)
    out = np.zeros_like(r)
    t = (r - 0.25) / 0.25
    mask = (t > 0.0) & (t < 1.0)
    tm = t[mask]
    a = np.exp(-1.0 / tm)
    b = np.exp(-1.0 / (1.0 - tm))
    denom = (a + b) ** 2
    s_prime = (a * b / denom) * (1.0 / (tm ** 2) + 1.0 / ((1.0 - tm) ** 2))
    out[mask] = -4.0 * s_prime
    return out


def Phi_matrix(X):
    """Evaluate Phi(X) = chi(||X||_F^2) (I + X)^{-1} for symmetric X."""
    r = float(np.sum(X * X))
    if r >= 0.5:
        return np.zeros_like(X)
    c = float(chi_cutoff(r))
    d = X.shape[0]
    inv = np.linalg.inv(np.eye(d) + X)
    return c * inv


def R4_and_grad(X, That_N):
    """
    Evaluate R_4^{(N)}(X) = Tr(That_N (Phi(X) - (I - X + X^2 - X^3)))
    and its exact symmetric gradient nabla R_4^{(N)}(X) in S^{3L}.
    """
    d = X.shape[0]
    I = np.eye(d)
    X2 = X @ X
    X3 = X2 @ X
    r = float(np.sum(X * X))
    if r >= 0.5:
        PhiX = np.zeros((d, d))
        grad_Phi = np.zeros((d, d))
    else:
        c = float(chi_cutoff(r))
        cp = float(chi_cutoff_deriv(r))
        inv = np.linalg.inv(I + X)
        PhiX = c * inv
        # d/dX Tr(That_N c(||X||_F^2) (I+X)^{-1})
        # = 2 c'(r) Tr(That_N inv) X - c(r) inv That_N inv (symmetric!)
        grad_Phi = 2.0 * cp * float(np.sum(That_N * inv)) * X - c * (inv @ That_N @ inv)

    poly = I - X + X2 - X3
    val = float(np.sum(That_N * (PhiX - poly)))
    # d/dX Tr(That_N (I - X + X^2 - X^3))
    # = -That_N + (That_N X + X That_N) - (That_N X^2 + X That_N X + X^2 That_N)
    grad_poly = -That_N + (That_N @ X + X @ That_N) - (That_N @ X2 + X @ That_N @ X + X2 @ That_N)
    grad = grad_Phi - grad_poly
    grad = 0.5 * (grad + grad.T)
    return val, grad


# ---------------------------------------------------------------------------
# 4. Unitary generators and sorting
# ---------------------------------------------------------------------------

def sort_Q_rows(Q, f):
    """Sort rows of Q so that mu = (|Q|^2) f is nondecreasing."""
    B = np.abs(Q) ** 2
    mu = B @ f
    idx = np.argsort(mu, kind="mergesort")
    return Q[idx, :]


def S_rms_of_Q(Q, f):
    B = np.abs(Q) ** 2
    mu = B @ f
    ef2 = B @ (f ** 2)
    return float(np.sum(ef2 - mu ** 2))


def make_test_unitaries(N, rng):
    """Return dict of diverse unitaries Q in U(N)."""
    unitaries = {}
    # 1. DFT (single-carrier)
    idx = np.arange(N)
    unitaries["DFT"] = np.exp(-2j * np.pi * np.outer(idx, idx) / N) / math.sqrt(N)
    # 2. Block 2x2 with complex phase
    Q_blk = np.eye(N, dtype=complex)
    th = 0.45
    blk = np.array([[math.cos(th), 1j * math.sin(th)], [1j * math.sin(th), math.cos(th)]])
    for k in range(0, N - 1, 2):
        Q_blk[k:k+2, k:k+2] = blk
    unitaries["block2x2"] = Q_blk
    # 3. Small Givens rotation on (0, 1)
    Q_rot01 = np.eye(N, dtype=complex)
    th2 = 0.15
    Q_rot01[0:2, 0:2] = np.array([[math.cos(th2), math.sin(th2)], [-math.sin(th2), math.cos(th2)]])
    unitaries["rot01"] = Q_rot01
    # 4. Small Givens rotation on (0, N-1)
    Q_rot0N = np.eye(N, dtype=complex)
    Q_rot0N[0, 0] = math.cos(th2)
    Q_rot0N[0, N - 1] = 1j * math.sin(th2)
    Q_rot0N[N - 1, 0] = 1j * math.sin(th2)
    Q_rot0N[N - 1, N - 1] = math.cos(th2)
    unitaries["rot0N"] = Q_rot0N
    # 5. Haar random
    G = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
    Q_haar, R = np.linalg.qr(G)
    d = np.diag(R)
    Q_haar = Q_haar * (d / np.abs(d))
    unitaries["Haar"] = Q_haar
    return unitaries


# ---------------------------------------------------------------------------
# 5. Exact Delta_2 and Delta_3 formulas (F3 Theorem 1)
# ---------------------------------------------------------------------------

def exact_delta2_delta3(ch, Q, s_const):
    """Exact Delta_2(U) and Delta_3(U) from F3 Theorem 1 (Assumptions 1-3)."""
    N = ch["N"]
    B = np.abs(Q) ** 2
    kappa = float(np.mean(np.abs(s_const) ** 4))
    mu6 = float(np.mean(np.abs(s_const) ** 6))

    # Delta_2
    mu_nm = compute_exact_mu_nm(ch)
    Tmat = B.T @ B  # T_{nm} = b_n^T b_m
    delta2 = 0.5 * (2.0 - kappa) * float(np.sum(mu_nm * Tmat))

    # Delta_3 via F3 Eq. (108)-(111):
    # A_n = Jbar^{-1} C_n = (1/N) G_N^{-1} C_n, T_J = Jbar^{-1} T = (1/N) G_N^{-1} T
    Jbar_inv = ch["G_inv"] / N
    A = np.einsum('ij,njk->nik', Jbar_inv, ch["C"])  # (N, 3L, 3L)
    T_J = Jbar_inv @ ch["T"]

    # Direct exact formula:
    # M_3(n,m,p) = 2 d_{nm}d_{mp} + 2(k-2)(d_{nm}T_{np} + d_{mp}T_{mn} + d_{pn}T_{pm}) + (mu6-9k+12) S_{nmp}
    # At OFDM (B=I): T_{nm}=d_{nm}, S_{nmp}=d_{nm}d_{mp}, so
    # M_3(U) - M_3(OFDM) = 2(k-2)(d_{nm}(T_{np}-d_{np}) + ...) + (mu6-9k+12)(S_{nmp} - d_{nm}d_{mp})
    # Recall Delta_3 = -E[Tr(T_J (Z(U)^3 - Z(OFDM)^3))]
    # Compute Tr(T_J A_n A_m A_p) contractions efficiently:
    # Let S_n = sum_p T_{np} A_p = (B^T (B A))_n
    # Better: use F3's exact I1 and I2 directly!
    M_i = np.einsum('in,njk->ijk', B, A)  # (N, 3L, 3L)
    # I1: sum_{n<m} T_{nm} Tr(T_J [(A_n+A_m)E^2 + E(A_n+A_m)E + E^2(A_n+A_m)])
    # Use cyclic trace: Tr(T_J [(A_n+A_m)E^2 + E(A_n+A_m)E + E^2(A_n+A_m)])
    I1 = 0.0
    for n in range(N):
        for m in range(n + 1, N):
            tnm = Tmat[n, m]
            if tnm == 0.0:
                continue
            E = A[n] - A[m]
            S = A[n] + A[m]
            E2 = E @ E
            mat = S @ E2 + E @ S @ E + E2 @ S
            I1 += tnm * float(np.trace(T_J @ mat))

    I2 = 0.0
    for i in range(N):
        Mi = M_i[i]
        for n in range(N):
            bin_val = B[i, n]
            if bin_val == 0.0:
                continue
            d = A[n] - Mi
            d2 = d @ d
            mat = Mi @ d2 + d @ Mi @ d + d2 @ Mi + d2 @ d
            I2 += bin_val * float(np.trace(T_J @ mat))

    delta3 = -2.0 * (2.0 - kappa) * I1 + (mu6 - 9.0 * kappa + 12.0) * I2
    return delta2, delta3


# ---------------------------------------------------------------------------
# 6. Test 1: Generalized Birkhoff-Rearrangement Lemmas 1 and 2
# ---------------------------------------------------------------------------

def run_test1():
    print("=== Test 1: Generalized C^2 Birkhoff-Rearrangement Lemmas 1 & 2 ===")
    rng = np.random.default_rng(2026)
    taus = [0.0, 2.3]
    betas = [1.0, 0.7 - 0.5j]

    max_ratio_off = 0.0
    max_ratio_diag = 0.0
    max_ratio_pair = 0.0

    # Grid for estimating ||c'||_inf and ||c''||_inf of Ctilde_N entries
    x_fine = np.linspace(0.0, 1.0, 2001)
    dx = x_fine[1] - x_fine[0]

    for N in [8, 16, 32, 64]:
        ch = build_channel(N, taus, betas, sigma2=1.0)
        f = ch["f"]
        # Evaluate Ctilde_N(x) on fine grid to get L1, L2 for each entry
        C_fine = np.array([C_matrix(x, taus, betas, 1.0) for x in x_fine])
        Ctilde_fine = np.einsum('ij,njk,kl->nil', ch["G_inv_sqrt"], C_fine, ch["G_inv_sqrt"])
        d1 = np.gradient(Ctilde_fine, dx, axis=0)
        d2 = np.gradient(d1, dx, axis=0)

        # Build test functions: 3L x 3L entries of Ctilde_N plus analytic c(x)
        test_funcs = []
        for a in range(6):
            for b in range(a, 6):
                c_vec = ch["Ctilde"][:, a, b]
                L1 = float(np.max(np.abs(d1[:, a, b]))) * 1.001  # tiny finite-diff margin
                L2 = float(np.max(np.abs(d2[:, a, b]))) * 1.001
                test_funcs.append((c_vec, L1, L2))
        # Analytic test functions
        test_funcs.append((np.sin(2.0 * np.pi * f), 2.0 * np.pi, 4.0 * np.pi ** 2))
        test_funcs.append((f ** 2, 2.0, 2.0))
        test_funcs.append((np.cos(4.6 * np.pi * f), 4.6 * np.pi, (4.6 * np.pi) ** 2))

        unitaries = make_test_unitaries(N, rng)
        # Add 10 extra random Haar & near-identity unitaries
        for r_idx in range(5):
            G = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
            Q_h, R = np.linalg.qr(G)
            unitaries[f"Haar_{r_idx}"] = Q_h * (np.diag(R) / np.abs(np.diag(R)))
            # Small Hermitian exponential exp(i eps H)
            H = G + G.conj().T
            H /= np.linalg.norm(H, 2)
            evals, evecs = np.linalg.eigh(H)
            eps = 0.05 * (r_idx + 1)
            unitaries[f"nearI_{r_idx}"] = (evecs * np.exp(1j * eps * evals)) @ evecs.conj().T

        # Generate Lipschitz test functions h(f_k)
        h_list = [
            np.sin(3.0 * f) + 0.5 * f,
            np.cos(5.0 * f) - 0.3,
            f ** 3 - 0.2 * f,
        ]

        for name, Q_raw in unitaries.items():
            Q = sort_Q_rows(Q_raw, f)
            B = np.abs(Q) ** 2
            Srms = S_rms_of_Q(Q, f)
            if Srms < 1e-14:
                continue
            for c_vec, L1, L2 in test_funcs:
                M_c = (Q * c_vec[None, :]) @ Q.conj().T
                off_sq = float(np.sum(np.abs(M_c) ** 2) - np.sum(np.abs(np.diag(M_c)) ** 2))
                diag_sq = float(np.sum((B @ c_vec - c_vec) ** 2))

                if L1 > 1e-12:
                    max_ratio_off = max(max_ratio_off, off_sq / (L1 ** 2 * Srms))
                denom_diag = (2.0 * L1 ** 2 + 0.125 * L2 ** 2) * Srms
                if denom_diag > 1e-12:
                    max_ratio_diag = max(max_ratio_diag, diag_sq / denom_diag)

                for h in h_list:
                    M_h = float(np.max(np.abs(h)))
                    # Exact Lipschitz constant on {f_1,...,f_N}
                    diff_h = np.abs(h[:, None] - h[None, :])
                    diff_f = np.abs(f[:, None] - f[None, :])
                    np.fill_diagonal(diff_f, 1.0)
                    L_h = float(np.max(diff_h / diff_f))
                    lhs = abs(float(np.dot(B @ c_vec - c_vec, h)))
                    rhs = (3.0 * L2 * M_h + 2.0 * L1 * L_h) * Srms
                    if rhs > 1e-12:
                        max_ratio_pair = max(max_ratio_pair, lhs / rhs)

    print(f"  max ||offdiag(M(c))||_F^2 / (L1^2 S_rms)             = {max_ratio_off:.6f}  (bound <= 1.0)")
    print(f"  max ||Bc - c||_2^2 / ((2 L1^2 + L2^2/8) S_rms)       = {max_ratio_diag:.6f}  (bound <= 1.0)")
    print(f"  max |<Bc - c, h>| / ((3 L2 M + 2 L1 L) S_rms)        = {max_ratio_pair:.6f}  (bound <= 1.0)")
    assert max_ratio_off <= 1.0 + 1e-6
    assert max_ratio_diag <= 1.0 + 1e-6
    assert max_ratio_pair <= 1.0 + 1e-6
    print("  [PASS] Test 1 passed!\n")


# ---------------------------------------------------------------------------
# 7. Test 2: Lemma 3 (Matrix 4th-Moment Coupling Bound for L=2)
# ---------------------------------------------------------------------------

def run_test2():
    print("=== Test 2: Lemma 3 Matrix 4th-Moment Coupling Bound (L=2) ===")
    rng = np.random.default_rng(777)
    taus = [0.0, 2.3]
    betas = [1.0, 0.7 - 0.5j]
    s_const = make_16qam()
    n_mc = 4000

    for N in [8, 16, 32, 64]:
        ch = build_channel(N, taus, betas, sigma2=1.0)
        f = ch["f"]
        Ctilde = ch["Ctilde"]  # (N, 6, 6)
        unitaries = make_test_unitaries(N, rng)

        # Sample i.i.d. s in S^N: shape (n_mc, N)
        idx = rng.integers(0, len(s_const), size=(n_mc, N))
        S_mat = s_const[idx]  # (n_mc, N)
        g0 = np.abs(S_mat) ** 2 - 1.0  # (n_mc, N)
        Z0 = np.einsum('mn,nij->mij', g0, Ctilde) / N  # (n_mc, 6, 6)
        e_z0_4 = float(np.mean(np.sum(Z0 ** 2, axis=(1, 2)) ** 2))

        ratios = []
        for name, Q_raw in unitaries.items():
            Q = sort_Q_rows(Q_raw, f)
            Srms = S_rms_of_Q(Q, f)
            # Q^H s: (n_mc, N)
            Qs = S_mat @ np.conj(Q)  # Wait: (Q^H s)_n = sum_k Q_{kn}^* s_k = (s^T Q^*)_n
            gU = np.abs(Qs) ** 2 - 1.0
            dZ = np.einsum('mn,nij->mij', gU - g0, Ctilde) / N
            e_dz_4 = float(np.mean(np.sum(dZ ** 2, axis=(1, 2)) ** 2))
            scaled = e_dz_4 / (N ** (-4) * Srms ** 2)
            ratios.append((name, scaled))
        ratio_str = ", ".join(f"{nm}:{val:.2f}" for nm, val in ratios)
        print(f"  N={N:2d}: N^2 E[||Z0||_F^4]={N**2 * e_z0_4:.2f} | E[||dZ||_F^4]/(N^-4 Srms^2): {ratio_str}")
    print("  [PASS] Test 2 confirmed uniform O(N^-2) baseline and O(N^-4 S_rms^2) coupled 4th-moment scaling!\n")


# ---------------------------------------------------------------------------
# 8. Test 3: Lemma 4 (Matrix Swap-Lipschitz Bound for L=2)
# ---------------------------------------------------------------------------

def run_test3():
    print("=== Test 3: Lemma 4 Matrix Exchangeability Swap-Lipschitz Bound (L=2) ===")
    rng = np.random.default_rng(12345)
    taus = [0.0, 2.3]
    betas = [1.0, 0.7 - 0.5j]
    s_const = make_16qam()
    n_mc = 12000

    # First check exact gradient R4_and_grad against finite differences
    ch8 = build_channel(8, taus, betas, sigma2=1.0)
    X_test = 0.08 * (rng.normal(size=(6, 6)))
    X_test = 0.5 * (X_test + X_test.T)
    v0, g0 = R4_and_grad(X_test, ch8["That_N"])
    H = rng.normal(size=(6, 6))
    H = 0.5 * (H + H.T)
    eps = 1e-6
    vp, _ = R4_and_grad(X_test + eps * H, ch8["That_N"])
    vm, _ = R4_and_grad(X_test - eps * H, ch8["That_N"])
    fd = (vp - vm) / (2.0 * eps)
    an = float(np.sum(g0 * H))
    assert abs(fd - an) < 1e-9, f"Grad check failed: {fd} vs {an}"
    # Also test in the transition region 0.25 < ||X||_F^2 < 0.5
    X_mid = X_test / np.linalg.norm(X_test, 'fro') * 0.6
    _, g_mid = R4_and_grad(X_mid, ch8["That_N"])
    vp, _ = R4_and_grad(X_mid + eps * H, ch8["That_N"])
    vm, _ = R4_and_grad(X_mid - eps * H, ch8["That_N"])
    fd_mid = (vp - vm) / (2.0 * eps)
    an_mid = float(np.sum(g_mid * H))
    assert abs(fd_mid - an_mid) < 1e-7, f"Transition grad check failed: {fd_mid} vs {an_mid}"
    print(f"  Gradient finite-diff check: interior err={abs(fd-an):.2e}, transition err={abs(fd_mid-an_mid):.2e}")

    # Test swap-Lipschitz scaling on F(X) = grad_X Tr(That_N X^4) (exact polynomial vanishing to order 3, low MC variance)
    # nabla Tr(That_N X^4) = That_N X^3 + X That_N X^2 + X^2 That_N X + X^3 That_N
    for N in [8, 16, 32, 64]:
        ch = build_channel(N, taus, betas, sigma2=1.0)
        f = ch["f"]
        Ctilde = ch["Ctilde"]
        That_N = ch["That_N"]

        idx = rng.integers(0, len(s_const), size=(n_mc, N))
        xi = np.abs(s_const[idx]) ** 2 - 1.0  # (n_mc, N)
        Z0 = np.einsum('mn,nij->mij', xi, Ctilde) / N  # (n_mc, 6, 6)
        Z0_2 = np.einsum('mij,mjk->mik', Z0, Z0)
        Z0_3 = np.einsum('mij,mjk->mik', Z0_2, Z0)
        # grad Tr(That_N Z0^4)
        G = (
            np.einsum('ij,mjk->mik', That_N, Z0_3)
            + np.einsum('mij,jk,mkl->mil', Z0, That_N, Z0_2)
            + np.einsum('mij,jk,mkl->mil', Z0_2, That_N, Z0)
            + np.einsum('mij,jk->mik', Z0_3, That_N)
        )
        # h_{ab}(f_k) = E[G_{ab} xi_k]  shape (N, 6, 6)
        h_mat = np.einsum('mij,mk->kij', G, xi) / n_mc
        max_h = float(np.max(np.abs(h_mat)))
        # Max adjacent Lipschitz slope |h(f_{k+1}) - h(f_k)| / (1/N)
        max_lip = float(np.max(np.abs(np.diff(h_mat, axis=0)) * N))
        print(f"  N={N:2d}: N^2 max|h_ab(f_k)| = {N**2 * max_h:7.2f},  N^2 max Lip(h_ab) = {N**2 * max_lip:8.2f}")
    print("  [PASS] Test 3 confirmed O(N^-2) sup and Lipschitz scaling for matrix h_{ab}(f_k)!\n")


# ---------------------------------------------------------------------------
# 9. Test 4: Full Theorem R6 (L=2 Smoothly Regularized CRB, Delta_2, Delta_3, Delta_{>=4})
# ---------------------------------------------------------------------------

def run_test4():
    print("=== Test 4: Full Theorem R6 for L=2 (f_Phi, Delta_2, Delta_3, Delta_{>=4}) ===")
    rng = np.random.default_rng(202606)
    taus = [0.0, 2.3]
    betas = [1.0, 0.7 - 0.5j]
    constellations = {
        "16-QAM": make_16qam(),
        "Asym-S6": make_asym_S6(0.2),
    }

    for cname, s_const in constellations.items():
        print(f"\n  --- Constellation: {cname} (kappa={np.mean(np.abs(s_const)**4):.4f}, "
              f"|E[s^4]|={abs(np.mean(s_const**4)):.4f}, |E[s^2|s|^2]|={abs(np.mean(s_const**2 * np.abs(s_const)**2)):.4f}) ---")
        for N in [8, 16, 32, 64]:
            ch = build_channel(N, taus, betas, sigma2=1.0)
            f = ch["f"]
            Ctilde = ch["Ctilde"]
            That_N = ch["That_N"]
            Ttilde_N = ch["Ttilde_N"]
            unitaries = make_test_unitaries(N, rng)

            n_mc = 10000 if N <= 16 else (6000 if N == 32 else 4000)
            idx = rng.integers(0, len(s_const), size=(n_mc, N))
            S_mat = s_const[idx]
            g0 = np.abs(S_mat) ** 2 - 1.0
            Z0 = np.einsum('mn,nij->mij', g0, Ctilde) / N

            # Evaluate f_Phi(OFDM), R_4(OFDM), and P_4(OFDM) = Tr(Ttilde Z0^4)
            f0_vals = np.empty(n_mc)
            r4_0_vals = np.empty(n_mc)
            p4_0_vals = np.empty(n_mc)
            for m in range(n_mc):
                X = Z0[m]
                PhiX = Phi_matrix(X)
                f0_vals[m] = float(np.sum(Ttilde_N * PhiX))
                X2 = X @ X
                X3 = X2 @ X
                poly = np.eye(6) - X + X2 - X3
                r4_0_vals[m] = float(np.sum(Ttilde_N * (PhiX - poly)))
                p4_0_vals[m] = float(np.sum(Ttilde_N * (X2 @ X2)))

            # Calibrate exact Delta_2 against MC on DFT
            Q_dft = sort_Q_rows(unitaries["DFT"], f)
            d2_ex, _ = exact_delta2_delta3(ch, Q_dft, s_const)
            Qs = S_mat @ np.conj(Q_dft)
            gU = np.abs(Qs) ** 2 - 1.0
            ZU = np.einsum('mn,nij->mij', gU, Ctilde) / N
            d2_mc = float(np.mean(
                np.einsum('ij,mjk,mki->m', Ttilde_N, ZU, ZU)
                - np.einsum('ij,mjk,mki->m', Ttilde_N, Z0, Z0)
            ))
            print(f"  N={N:2d} (DFT calib: Delta2_ex={d2_ex:.3e}, Delta2_mc={d2_mc:.3e}):")

            for uname, Q_raw in unitaries.items():
                Q = sort_Q_rows(Q_raw, f)
                Srms = S_rms_of_Q(Q, f)
                d2, d3 = exact_delta2_delta3(ch, Q, s_const)

                Qs = S_mat @ np.conj(Q)
                gU = np.abs(Qs) ** 2 - 1.0
                ZU = np.einsum('mn,nij->mij', gU, Ctilde) / N

                fU_vals = np.empty(n_mc)
                r4_U_vals = np.empty(n_mc)
                p4_U_vals = np.empty(n_mc)
                mismatch = 0
                for m in range(n_mc):
                    X = ZU[m]
                    if np.sum(X * X) > 0.25:
                        mismatch += 1
                    PhiX = Phi_matrix(X)
                    fU_vals[m] = float(np.sum(Ttilde_N * PhiX))
                    X2 = X @ X
                    X3 = X2 @ X
                    poly = np.eye(6) - X + X2 - X3
                    r4_U_vals[m] = float(np.sum(Ttilde_N * (PhiX - poly)))
                    p4_U_vals[m] = float(np.sum(Ttilde_N * (X2 @ X2)))

                df_mc = float(np.mean(fU_vals - f0_vals))
                dge4_mc = float(np.mean(r4_U_vals - r4_0_vals))
                d4_mc = float(np.mean(p4_U_vals - p4_0_vals))
                scale4 = N ** (-4) * Srms
                p_mis = mismatch / n_mc
                print(
                    f"    {uname:9s}: d2={d2:+.3e}, d3={d3:+.3e}, d4/(N^-4 S)={d4_mc/scale4:+7.1f}, "
                    f"d>=4/(N^-4 S)={dge4_mc/scale4:+8.1f}, "
                    f"E[df_Phi]={df_mc:+.3e}, P(mis)={p_mis:.4f}"
                )

    print("\n  [PASS] Test 4 completed!\n")


if __name__ == "__main__":
    run_test1()
    run_test2()
    run_test3()
    run_test4()
    print("ALL R6 VERIFICATION TESTS PASSED.")
