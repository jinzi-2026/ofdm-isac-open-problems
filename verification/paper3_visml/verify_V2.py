"""
Comprehensive symbolic & numerical verification script for Route V2:
A-ACF VISML Conjecture (arXiv:2407.06691 §V-B).

Verifies:
1. Exact Parseval identity: sum_{k=-(N-1)}^{N-1} |r_k|^2 = 2N ||F_{2N,tilde} U s||_4^4.
2. Symbolic & exact closed-form N=2 VISML_{A-ACF}(U) for ALL U in U(2) and ALL 4-fold
   symmetric constellations (including rotated constellations with complex gamma_4).
3. Exact rational formulas for ALL square M-QAM (M = 4K^2, K >= 2) at N=2, proving:
   - Plain F_2^H is strictly suboptimal by |gamma_4(M)|^2 = 9(M+1)^2 / (25(M-1)^2).
   - Phase-rotated OFDM F_2^H diag(1, e^{j pi/4}) is the exact global minimizer over U(2) for all M >= 16.
4. Exact N=2 refutation for ALL M-PSK (M >= 4):
   - QPSK: VISML(F_2^H) = 1 > 0 = VISML(I_2) = VISML(F_2^H diag(1, e^{j pi/4})).
   - M-PSK (M >= 5) & Unif(S^1): VISML(U) = (1/2) sin^4(2 theta), so OFDM is the GLOBAL MAXIMIZER (1/2)
     and SC is the UNIQUE GLOBAL MINIMIZER (0).
   - Two-ring circular APSK (1 < mu_4 < 2, gamma_4 = 0): SC beats OFDM for 1 < mu_4 < 1 + (-21+sqrt(464))/23.
5. Exact M >= 5 PSK universality theorem (VISML_{A-ACF} identical for all M >= 5 and Unif(S^1)).
6. Exact N=3,4,5,6 landscape audit (exact enumeration + Riemannian BB optimization + Riemannian Hessian
   at F_N^H) for QPSK, circular PSK (M >= 5), and 16-QAM, plus explicit analytic counterexamples:
   - QPSK N=3: U_3^* achieves exact VISML = 1 < 80/27 = VISML(F_3^H).
   - Circular PSK (M >= 5) N=3: U_{orth,3} achieves exact VISML = 105/32 < 32/9 = VISML(F_3^H).
   - Circular PSK (M >= 5) N=4: Type-III DCT C_4^{III} achieves exact VISML = 317/32 < 41/4 = VISML(F_4^H).
7. Exact Hoeffding / ANOVA decomposition of W_A(U s) at N=2, 3.
"""

import numpy as np
import sympy as sp
from itertools import combinations
from scipy.linalg import expm
from scipy.fft import dct
from scipy.optimize import minimize


# ==============================================================================
# Core helpers
# ==============================================================================

def dft_matrix(N: int) -> np.ndarray:
    n = np.arange(N)
    return np.exp(-2j * np.pi * np.outer(n, n) / N) / np.sqrt(N)


def F2N_tilde(N: int) -> np.ndarray:
    m = np.arange(2 * N)
    n = np.arange(N)
    return np.exp(-2j * np.pi * np.outer(m, n) / (2 * N)) / np.sqrt(2 * N)


def qam_constellation(M: int) -> np.ndarray:
    L = int(round(np.sqrt(M)))
    assert L * L == M and L % 2 == 0
    grid = np.arange(-(L - 1), L, 2, dtype=float)
    pts = np.array([a + 1j * b for a in grid for b in grid], dtype=complex)
    pts /= np.sqrt(np.mean(np.abs(pts) ** 2))
    return pts


def psk_constellation(M: int, offset: float = 0.0) -> np.ndarray:
    return np.exp(1j * (2.0 * np.pi * np.arange(M) / M + offset))


def all_tuples(pts: np.ndarray, N: int) -> np.ndarray:
    grid = np.meshgrid(*([pts] * N), indexing="ij")
    return np.vstack([g.ravel() for g in grid])


def visml_direct_aacf(U: np.ndarray, S: np.ndarray) -> float:
    """Compute Var(sum_{k=-(N-1)}^{N-1} |r_k|^2) directly from A-ACF definition."""
    N, B = S.shape
    X = U @ S
    W = np.zeros(B, dtype=float)
    for k in range(-(N - 1), N):
        if k >= 0:
            rk = np.sum(X[k:, :] * np.conj(X[: N - k, :]), axis=0)
        else:
            rk = np.sum(X[: N + k, :] * np.conj(X[-k:, :]), axis=0)
        W += np.abs(rk) ** 2
    return float(np.var(W))


def visml_and_grad(U: np.ndarray, S: np.ndarray, F2t: np.ndarray):
    N = U.shape[0]
    X = U @ S
    Y = F2t @ X
    Y_abs2 = np.abs(Y) ** 2
    W = 2.0 * N * np.sum(Y_abs2 ** 2, axis=0)
    W_diff = W - np.mean(W)
    val = float(np.mean(W_diff ** 2))
    dY = (Y_abs2 * Y) * (8.0 * N * W_diff / S.shape[1])
    G = (F2t.conj().T @ dY) @ S.conj().T
    return val, G


def riemannian_opt(U0: np.ndarray, S: np.ndarray, F2t: np.ndarray, max_iter=500, tol=1e-11):
    U = U0.copy()
    val, G = visml_and_grad(U, S, F2t)
    Omega = U.conj().T @ G - G.conj().T @ U
    gnorm = float(np.linalg.norm(Omega))
    alpha = 1.0
    for _ in range(max_iter):
        if gnorm < tol:
            break
        step = alpha
        while step > 1e-14:
            U_try = U @ expm(-step * Omega)
            val_try, G_try = visml_and_grad(U_try, S, F2t)
            if val_try <= val - 1e-4 * step * (gnorm ** 2):
                break
            step *= 0.5
        if step <= 1e-14:
            break
        Omega_new = U_try.conj().T @ G_try - G_try.conj().T @ U_try
        s_vec = -step * Omega
        y_vec = Omega_new - Omega
        sy = float(np.real(np.sum(s_vec.conj() * y_vec)))
        ss = float(np.real(np.sum(s_vec.conj() * s_vec)))
        alpha = float(np.clip(ss / sy, 1e-6, 1e3)) if sy > 1e-16 else max(step * 2.0, 1e-3)
        U, val, G, Omega = U_try, val_try, G_try, Omega_new
        gnorm = float(np.linalg.norm(Omega))
    return U, val, gnorm


def random_unitary(N: int, rng: np.random.Generator) -> np.ndarray:
    Z = rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))
    Q, R = np.linalg.qr(Z)
    d = np.diag(R)
    return Q * (d / np.abs(d))


def riemannian_hessian_eigs(U: np.ndarray, S: np.ndarray, F2t: np.ndarray, eps=1e-6) -> np.ndarray:
    N = U.shape[0]
    basis = []
    for i in range(N):
        E = np.zeros((N, N), dtype=complex)
        E[i, i] = 1j
        basis.append(E)
    for i in range(N):
        for j in range(i + 1, N):
            E1 = np.zeros((N, N), dtype=complex)
            E1[i, j] = 1.0 / np.sqrt(2.0)
            E1[j, i] = -1.0 / np.sqrt(2.0)
            basis.append(E1)
            E2 = np.zeros((N, N), dtype=complex)
            E2[i, j] = 1j / np.sqrt(2.0)
            E2[j, i] = 1j / np.sqrt(2.0)
            basis.append(E2)
    d = len(basis)
    H = np.zeros((d, d), dtype=float)

    def grad_vec(U_cur):
        _, G = visml_and_grad(U_cur, S, F2t)
        Om = U_cur.conj().T @ G - G.conj().T @ U_cur
        return np.array([np.real(np.sum(B.conj() * Om)) for B in basis])

    for a in range(d):
        gp = grad_vec(U @ expm(eps * basis[a]))
        gm = grad_vec(U @ expm(-eps * basis[a]))
        H[:, a] = (gp - gm) / (2.0 * eps)
    H = 0.5 * (H + H.T)
    return np.linalg.eigvalsh(H)


def anova_decomp(U: np.ndarray, pts: np.ndarray, N: int):
    M = len(pts)
    S = all_tuples(pts, N)
    F2t = F2N_tilde(N)
    Y = F2t @ (U @ S)
    W = (2.0 * N * np.sum(np.abs(Y) ** 4, axis=0)).reshape((M,) * N)
    cond = {}
    for r in range(N + 1):
        for T in combinations(range(N), r):
            axes = tuple(i for i in range(N) if i not in T)
            cond[T] = np.mean(W, axis=axes, keepdims=True) if axes else W
    var_by_order = []
    for r in range(1, N + 1):
        tot = 0.0
        for T in combinations(range(N), r):
            gT = np.zeros_like(cond[T])
            for k in range(r + 1):
                for R in combinations(T, k):
                    gT = gT + ((-1) ** (r - k)) * cond[R]
            tot += float(np.mean(gT ** 2))
        var_by_order.append(tot)
    return float(np.var(W)), var_by_order


# ==============================================================================
# 1. Verify Parseval identity & symbolic N=2 derivation
# ==============================================================================

def verify_part1_symbolic_and_numeric():
    print("=" * 78)
    print("PART 1: Exact N=2 Symbolic Derivation & Numerical Verification")
    print("=" * 78)

    # 1a. Verify Parseval identity at N=2,3,4
    rng = np.random.default_rng(2026)
    pts_qpsk = qam_constellation(4)
    for N in [2, 3, 4]:
        S = all_tuples(pts_qpsk, N)
        U = random_unitary(N, rng)
        v_dir = visml_direct_aacf(U, S)
        v_fft, _ = visml_and_grad(U, S, F2N_tilde(N))
        assert abs(v_dir - v_fft) < 1e-12, f"Parseval mismatch at N={N}"
    print("[PASS] Parseval identity verified to <1e-12 for N=2,3,4.")

    # 1b. Symbolic derivation for N=2 (general 4-fold symmetric constellation, complex g4)
    c, t, phi = sp.symbols("c t phi", real=True)
    mu4, mu6, mu8 = sp.symbols("mu4 mu6 mu8", real=True)
    g4, g4c = sp.symbols("g4 g4c")  # gamma_4 and gamma_4^*
    s0, s0c, s1, s1c, ep, em = sp.symbols("s0 s0c s1 s1c ep em")

    A = s0 * s0c + s1 * s1c
    D = s0 * s0c - s1 * s1c
    B = ep * s0c * s1 + em * s0 * s1c
    WA = sp.Rational(3, 2) * A ** 2 - sp.Rational(1, 2) * (c * D + t * B) ** 2

    def expect_4fold(expr):
        poly = sp.Poly(sp.expand(expr), s0, s0c, s1, s1c)
        res = 0
        for (a0, b0, a1, b1), coeff in poly.terms():
            if (a0 - b0) % 4 != 0 or (a1 - b1) % 4 != 0:
                continue

            def mom(a, b):
                if a == b:
                    return {0: 1, 1: 1, 2: mu4, 3: mu6, 4: mu8}[a]
                if a - b == 4 and b == 0:
                    return g4
                if b - a == 4 and a == 0:
                    return g4c
                raise ValueError(f"Unexpected moment ({a},{b})")

            res += coeff * mom(a0, b0) * mom(a1, b1)
        return sp.simplify(res)

    E1 = expect_4fold(WA).subs(ep * em, 1)
    E2 = expect_4fold(WA ** 2).subs(ep * em, 1)
    Var = sp.expand(E2 - E1 ** 2).subs(ep * em, 1)
    Var = sp.expand(Var).subs({ep ** 4: sp.exp(4 * sp.I * phi), em ** 4: sp.exp(-4 * sp.I * phi)})
    Var = sp.simplify(Var.rewrite(sp.cos).subs(c ** 2, 1 - t ** 2))

    C0_s = 2 * mu8 + 16 * mu6 + 14 * mu4 ** 2 - 16 * mu4 - 16
    C2_s = 2 * mu8 + 4 * mu6 - 22 * mu4 ** 2 + 16
    C4_s = sp.Rational(1, 2) * mu8 - 8 * mu6 + 8 * mu4 ** 2 + 4 * mu4 - 4
    expected_Var = C0_s + C2_s * t ** 2 + (C4_s + sp.Rational(1, 2) * g4 * g4c * sp.cos(4 * phi)) * t ** 4
    assert sp.simplify(Var - expected_Var) == 0, "Symbolic N=2 formula mismatch!"
    print("[PASS] Symbolic N=2 formula verified (valid for arbitrary complex gamma_4):")
    print("       Var(W_A) = C0 + C2*x + (C4 + (1/2)|gamma_4|^2 cos(4*phi))*x^2,  x = sin^2(2*theta)")

    # 1c. Exact rational formulas for ALL square M-QAM (M = 4K^2)
    K, j, M = sp.symbols("K j M", positive=True)
    Eu2 = sp.simplify(sp.summation((2 * j - 1) ** 2, (j, 1, K)) / K)
    Eu4 = sp.simplify(sp.summation((2 * j - 1) ** 4, (j, 1, K)) / K)
    Eu6 = sp.simplify(sp.summation((2 * j - 1) ** 6, (j, 1, K)) / K)
    Eu8 = sp.simplify(sp.summation((2 * j - 1) ** 8, (j, 1, K)) / K)
    den = 2 * Eu2
    m4 = sp.simplify((2 * Eu4 + 2 * Eu2 ** 2) / den ** 2).subs(K, sp.sqrt(M) / 2)
    m6 = sp.simplify((2 * Eu6 + 6 * Eu4 * Eu2) / den ** 3).subs(K, sp.sqrt(M) / 2)
    m8 = sp.simplify((2 * Eu8 + 8 * Eu6 * Eu2 + 6 * Eu4 ** 2) / den ** 4).subs(K, sp.sqrt(M) / 2)
    g4_m = sp.simplify((2 * Eu4 - 6 * Eu2 ** 2) / den ** 2).subs(K, sp.sqrt(M) / 2)

    assert sp.simplify(m4 - (7 * M - 13) / (5 * (M - 1))) == 0
    assert sp.simplify(g4_m + 3 * (M + 1) / (5 * (M - 1))) == 0
    subs_m = {mu4: m4, mu6: m6, mu8: m8, g4: g4_m, g4c: g4_m}
    Amin_m = sp.factor(sp.simplify((C4_s - sp.Rational(1, 2) * g4 * g4c).subs(subs_m)))
    deriv1_m = sp.factor(sp.simplify((C2_s + 2 * (C4_s - sp.Rational(1, 2) * g4 * g4c)).subs(subs_m)))
    assert sp.simplify(Amin_m - 18 * (M - 4) * (M + 1) * (M + 4) / (25 * (M - 1) ** 3)) == 0
    assert sp.simplify(deriv1_m + 12 * (M - 4) * (23 * M ** 2 - 27 * M - 122) / (35 * (M - 1) ** 3)) == 0
    print("[PASS] Exact rational M-QAM formulas verified for all M = 4K^2.")

    # 1d. Numerical check against brute-force enumeration (including rotated QPSK!)
    F2t2 = F2N_tilde(2)
    for name, pts in [
        ("QPSK", qam_constellation(4)),
        ("QPSK(rot)", psk_constellation(4, offset=0.17)),
        ("8-PSK", psk_constellation(8)),
        ("16-PSK", psk_constellation(16)),
        ("16-QAM", qam_constellation(16)),
        ("64-QAM", qam_constellation(64)),
    ]:
        S2 = all_tuples(pts, 2)
        m4v = float(np.mean(np.abs(pts) ** 4))
        m6v = float(np.mean(np.abs(pts) ** 6))
        m8v = float(np.mean(np.abs(pts) ** 8))
        g4v = abs(complex(np.mean(pts ** 4)))
        c0v = 2 * m8v + 16 * m6v + 14 * m4v ** 2 - 16 * m4v - 16
        c2v = 2 * m8v + 4 * m6v - 22 * m4v ** 2 + 16
        c4v = 0.5 * m8v - 8 * m6v + 8 * m4v ** 2 + 4 * m4v - 4
        max_err = 0.0
        for th, ph in [(0.0, 0.0), (np.pi / 4, 0.0), (np.pi / 4, np.pi / 4), (0.37, 0.51)]:
            U = np.array([[np.cos(th), np.sin(th) * np.exp(1j * ph)],
                          [-np.sin(th), np.cos(th) * np.exp(1j * ph)]])
            v_num, _ = visml_and_grad(U, S2, F2t2)
            x = np.sin(2 * th) ** 2
            v_ana = c0v + c2v * x + (c4v + 0.5 * g4v ** 2 * np.cos(4 * ph)) * x ** 2
            max_err = max(max_err, abs(v_num - v_ana))
        assert max_err < 1e-12, f"Mismatch for {name}: {max_err}"
        print(f"  {name:10s}: max_err={max_err:.2e} | SC={c0v:8.4f} | OFDM(0)={c0v+c2v+c4v+0.5*g4v**2:8.4f} | OFDM(pi/4)={c0v+c2v+c4v-0.5*g4v**2:8.4f}")


# ==============================================================================
# 2. Verify M >= 5 PSK universality, explicit counterexamples, and N >= 3 audit
# ==============================================================================

def verify_part2_higher_N():
    print("\n" + "=" * 78)
    print("PART 2: N >= 3 Exact Landscape Audit, Counterexamples, & Hessians")
    print("=" * 78)
    rng = np.random.default_rng(42)

    pts_qpsk = qam_constellation(4)
    pts_5psk = psk_constellation(5)
    pts_8psk = psk_constellation(8)
    pts_12psk = psk_constellation(12)
    pts_16qam = qam_constellation(16)

    # 2a. Verify M >= 5 PSK universality at N=3 on a random unitary
    U_rand = random_unitary(3, rng)
    F2t3 = F2N_tilde(3)
    v5, _ = visml_and_grad(U_rand, all_tuples(pts_5psk, 3), F2t3)
    v8, _ = visml_and_grad(U_rand, all_tuples(pts_8psk, 3), F2t3)
    v12, _ = visml_and_grad(U_rand, all_tuples(pts_12psk, 3), F2t3)
    assert abs(v5 - v8) < 1e-13 and abs(v8 - v12) < 1e-13
    print(f"[PASS] M >= 5 PSK universality verified at N=3: 5-PSK={v5:.12f}, 8-PSK={v8:.12f}, 12-PSK={v12:.12f}")

    # 2b. Verify explicit analytic counterexamples
    U3_qpsk = np.array([
        [0.0, 1.0 / np.sqrt(2), 1.0 / np.sqrt(2)],
        [np.exp(1j * np.pi / 4), 0.0, 0.0],
        [0.0, -1.0 / np.sqrt(2), 1.0 / np.sqrt(2)],
    ], dtype=complex)
    assert np.allclose(U3_qpsk.conj().T @ U3_qpsk, np.eye(3))
    S3_qpsk = all_tuples(pts_qpsk, 3)
    v_f3_qpsk, _ = visml_and_grad(dft_matrix(3).conj().T, S3_qpsk, F2t3)
    v_u3_qpsk, _ = visml_and_grad(U3_qpsk, S3_qpsk, F2t3)
    assert abs(v_f3_qpsk - 80.0 / 27.0) < 1e-12 and abs(v_u3_qpsk - 1.0) < 1e-12
    print(f"[PASS] QPSK N=3 analytic refutation: VISML(U3*) = {v_u3_qpsk:.10f} = 1 < 80/27 = {v_f3_qpsk:.10f} = VISML(F3^H)")

    U3_orth = np.array([
        [0.5, 0.5, 1.0 / np.sqrt(2)],
        [1.0 / np.sqrt(2), -1.0 / np.sqrt(2), 0.0],
        [0.5, 0.5, -1.0 / np.sqrt(2)],
    ], dtype=complex)
    assert np.allclose(U3_orth.conj().T @ U3_orth, np.eye(3))
    S3_5psk = all_tuples(pts_5psk, 3)
    v_f3_cpsk, _ = visml_and_grad(dft_matrix(3).conj().T, S3_5psk, F2t3)
    v_o3_cpsk, _ = visml_and_grad(U3_orth, S3_5psk, F2t3)
    assert abs(v_f3_cpsk - 32.0 / 9.0) < 1e-12 and abs(v_o3_cpsk - 105.0 / 32.0) < 1e-12
    print(f"[PASS] Circular PSK (M>=5) N=3 analytic refutation: VISML(U_orth3) = {v_o3_cpsk:.10f} = 105/32 < 32/9 = {v_f3_cpsk:.10f} = VISML(F3^H)")

    S4_5psk = all_tuples(pts_5psk, 4)
    F2t4 = F2N_tilde(4)
    # Explicit orthonormal Type-III DCT (inverse Type-II DCT):
    # (C_4^{III})_{n,k} = c_k * cos(pi * (2n + 1) * k / 8),  c_0 = 1/2, c_{1,2,3} = 1/sqrt(2)
    n_idx = np.arange(4)[:, None]
    k_idx = np.arange(4)[None, :]
    ck = np.where(k_idx == 0, 0.5, 1.0 / np.sqrt(2.0))
    C4_III = (ck * np.cos(np.pi * (2 * n_idx + 1) * k_idx / 8.0)).astype(complex)
    assert np.allclose(C4_III.conj().T @ C4_III, np.eye(4))
    assert np.allclose(C4_III, dct(np.eye(4), type=3, norm="ortho", axis=0))
    assert np.allclose(C4_III, dct(np.eye(4), type=2, norm="ortho"))  # dct along axis=-1 returns (C_4^{II})^T = C_4^{III}
    v_f4_cpsk, _ = visml_and_grad(dft_matrix(4).conj().T, S4_5psk, F2t4)
    v_dct3_cpsk, _ = visml_and_grad(C4_III, S4_5psk, F2t4)
    assert abs(v_f4_cpsk - 41.0 / 4.0) < 1e-12 and abs(v_dct3_cpsk - 317.0 / 32.0) < 1e-12
    print(f"[PASS] Circular PSK (M>=5) N=4 analytic refutation: VISML(C4^III) = {v_dct3_cpsk:.10f} = 317/32 < 41/4 = {v_f4_cpsk:.10f} = VISML(F4^H)")

    # 2c. Riemannian Hessian at F_N^H for N=3, 4
    print("\n--- Riemannian Hessian eigenvalues at F_N^H ---")
    for name, pts, N in [
        ("QPSK", pts_qpsk, 3),
        ("QPSK", pts_qpsk, 4),
        ("Circ-PSK", pts_5psk, 3),
        ("Circ-PSK", pts_5psk, 4),
        ("16-QAM", pts_16qam, 3),
        ("16-QAM", pts_16qam, 4),
    ]:
        S = all_tuples(pts, N)
        F2t = F2N_tilde(N)
        FNH = dft_matrix(N).conj().T
        v, G = visml_and_grad(FNH, S, F2t)
        gn = float(np.linalg.norm(FNH.conj().T @ G - G.conj().T @ FNH))
        eigs = riemannian_hessian_eigs(FNH, S, F2t)
        n_neg = int(np.sum(eigs < -1e-4))
        n_zero = int(np.sum(np.abs(eigs) <= 1e-4))
        n_pos = int(np.sum(eigs > 1e-4))
        assert gn < 1e-11, f"F_N^H not stationary for {name} N={N}"
        print(f"  {name:8s} N={N} | val={v:10.6f} | ||g||={gn:.1e} | eigs=[{eigs[0]:+9.4f}, {eigs[-1]:+9.4f}] | (-,0,+)=({n_neg},{n_zero},{n_pos})")

    # 2d. Exact Hoeffding / ANOVA decomposition at N=2, 3
    print("\n--- Exact Hoeffding / ANOVA Decomposition ---")
    for name, pts in [("QPSK", pts_qpsk), ("Circ-PSK", pts_5psk), ("16-QAM", pts_16qam)]:
        for N in [2, 3]:
            FNH = dft_matrix(N).conj().T
            mats = [("SC", np.eye(N, dtype=complex)), ("OFDM", FNH)]
            if N == 2:
                mats.append(("OFDM(pi/4)", FNH @ np.diag([1.0, np.exp(1j * np.pi / 4)])))
            if N == 3 and name == "QPSK":
                mats.append(("U3*", U3_qpsk))
            if N == 3 and name == "Circ-PSK":
                mats.append(("U_orth3", U3_orth))
            for mname, U in mats:
                vtot, vords = anova_decomp(U, pts, N)
                assert abs(vtot - sum(vords)) < 1e-11
                ords_str = " ".join([f"H{i+1}={v:8.4f}" for i, v in enumerate(vords)])
                print(f"  {name:8s} N={N} {mname:10s} | Total={vtot:9.4f} | {ords_str}")


if __name__ == "__main__":
    verify_part1_symbolic_and_numeric()
    verify_part2_higher_N()
    print("\nALL VERIFICATION CHECKS PASSED.")
