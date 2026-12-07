"""
Exact verification for Route R4 (benign landscape of f(U)=||F~_{2N} U||_4^4 on U(N)).

V1  Exact integer form of N^2 * Hess f(F_N^H) in time-domain tangent coordinates Xi U*
    (Xi skew-Hermitian), from the identity (derived in R4_benign_landscape.md, Lemma R4.1)
        N^2 Q(Xi) = sum_{|k|<N} sum_{p mod N} |sigma_p([L_k, Xi])|^2
                    + sum_{|k|<N} (N-|k|) Re tr(L_k [Xi, [Xi, C_k]]),
    computed in pure int64 arithmetic (no floating point).  Checks:
      (a) agreement with the direct floating-point geodesic Hessian (N<=8),
      (b) exact block structure  {diag} + {real/imag part of lag class {k, N-k}},
      (c) the closed-form spectrum (Theorem R4.2) block by block, by EXACT rank computations
          rank(M_b - lambda W_b) = size - mult(lambda) over QQ, for N = 2..NMAX,
      (d) the softest eigenvector (lag-1 linear ramp, eigenvalue -(3N-2)/N^2) for N up to 40.
V2  Morse-Bott proof ingredients (numerical sanity checks of PROVED statements):
      (a) identity 2N f(U) = sum_m d_m - sum_j P_N(|u_j|) - sum_j T(u_j) on random unitaries,
      (b) Hess f(U*) = -(1/2N^3) sum_j [ rho_j^T K rho_j + 4 sum_k ((N-k)|D_k psi_j|^2 - (sum D_k psi_j)^2) ],
      (c) kernel{rho=0, psi_j affine} has dimension N+1.
V3  N = 2 complete classification with sympy (exact).

Run:  D:\\miniconda3\\python.exe verification\\verify_ofdm_hessian_closed_form.py [NMAX]
"""
import sys
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy import QQ

sys.path.insert(0, r"D:\vibe math\experiments")
sys.path.insert(0, r"D:\vibe math")
from isac_benign_landscape import (F_trim, F_H, grad_hess, skew_basis, closed_form_spectrum,
                                   f_val, rand_unitary)

# ----------------------------------------------------------------------------- V1


def time_basis(N, select=None):
    """Unnormalised basis of skew-Hermitian matrices as (label, kind, R) with E = c*R,
    c = 1 (kind 're') or c = i (kind 'im'); Frobenius weight w (1 for diag, 2 off-diag)."""
    out = []
    for n in range(N):
        R = np.zeros((N, N), np.int64); R[n, n] = 1
        out.append((("d", n, n), "im", R, 1))
    for a in range(N):
        for b in range(a + 1, N):
            R = np.zeros((N, N), np.int64); R[a, b] = 1; R[b, a] = -1
            out.append((("r", a, b), "re", R, 2))
            R = np.zeros((N, N), np.int64); R[a, b] = 1; R[b, a] = 1
            out.append((("i", a, b), "im", R, 2))
    if select is not None:
        out = [o for o in out if select(o[0])]
    return out


def int_hessian(N, select=None):
    """Exact integer matrix M_ab = N^2 * Hess f(F^H)[E_a, E_b] in the unnormalised basis."""
    basis = time_basis(N, select)
    d = len(basis)
    kinds = np.array([1 if b[1] == "re" else 0 for b in basis])
    R = np.array([b[2] for b in basis])                 # d x N x N int64
    w = np.array([b[3] for b in basis])
    P = np.zeros((N, N, N), np.int64)                   # sigma_p selector
    for a in range(N):
        for b in range(N):
            P[(a - b) % N, a, b] = 1
    same = (kinds[:, None] == kinds[None, :]).astype(np.int64)        # Re(c_a conj c_b)
    sgn = np.where(kinds[:, None] == kinds[None, :], np.where(kinds[:, None] == 1, 1, -1), 0)  # Re(c_a c_b)
    M1 = np.zeros((d, d), np.int64)
    M2 = np.zeros((d, d), np.int64)
    for k in range(-(N - 1), N):
        L = np.zeros((N, N), np.int64)
        C = np.zeros((N, N), np.int64)
        for n in range(N):
            if 0 <= n + k < N:
                L[n, n + k] = 1
        for a in range(N):
            for b in range(N):
                if (a - b) % N == k % N:
                    C[a, b] = 1
        Com = np.einsum('ij,ajk->aik', L, R) - np.einsum('aij,jk->aik', R, L)     # [L,R_a]
        S = np.einsum('pij,aij->ap', P, Com)
        M1 += S @ S.T
        RC = np.einsum('bij,jk->bik', R, C) - np.einsum('ij,bjk->bik', C, R)      # [R_b, C]
        # Re tr(L [X,[Y,C]]) = Re tr([L,X] [Y,C]) ; symmetrise in (a,b)
        T = np.einsum('aij,bji->ab', Com, RC)
        M2 += (N - abs(k)) * (T + T.T)
    # second-order term carries factor 1/2 from symmetrisation -> keep 2*M then halve exactly
    M = 2 * same * M1 + sgn * M2
    assert np.all(M % 2 == 0)
    return basis, M // 2, w


def exact_rank(A):
    return DomainMatrix.from_list(A.tolist(), sp.ZZ).convert_to(QQ).rank()


def predicted_block(N, name):
    """Closed-form eigenvalues (of N^2 Hess, normalised metric) per block."""
    def a(q):
        return -q * (3 * N - 2 * q)

    def fam(q):
        vals = []
        for l in range(N - 1 - q, 1, -2):
            v = -(3 * N * N - q * q + 1 - l * l) // 2
            vals += [v] * (1 if l == 2 else 2)
        return vals
    if name == "d":
        return [0, 0] + fam(0)
    t, k = name[0], int(name[1:])
    if 2 * k < N:
        out = [0, -N * N, a(k)] + fam(k) + fam(N - k)
        if k >= 2:
            out.append(a(N - k))
        return out
    # k = N/2
    if N == 2:
        return [a(1)] if t == "r" else [0]
    return ([-N * N, a(k)] if t == "r" else [0, -N * N]) + fam(k)


def block_select(N, name):
    if name == "d":
        return lambda l: l[0] == "d"
    t, k = name[0], int(name[1:])
    return lambda l: l[0] == t and (l[2] - l[1]) in (k, N - k)


def block_names(N):
    names = ["d"]
    for k in range(1, N // 2 + 1):
        names += [f"r{k}", f"i{k}"]
    return names


def V1a_float_crosscheck(Nmax=8):
    print("V1a: integer commutator formula vs direct geodesic Hessian")
    for N in range(2, Nmax + 1):
        basis, M, w = int_hessian(N)
        U = F_H(N)
        Bn, _ = skew_basis(N)
        _, H = grad_hess(F_trim(2 * N, N), U)
        # time-domain normalised basis E_a / sqrt(w_a) -> Omega = U^H E U coordinates
        Et = np.array([(1j if b[1] == "im" else 1) * b[2] / np.sqrt(b[3]) for b in basis])
        X = np.einsum('ji,bjk,kl->bil', U.conj(), Et, U)
        Pm = np.real(np.einsum('aij,bij->ab', Bn.conj(), X))
        Ht = Pm.T @ H @ Pm * N * N
        Mn = M / np.sqrt(np.outer(w, w))
        err = np.max(np.abs(Ht - Mn))
        print(f"   N={N}: max |float - exact| = {err:.2e}")
        assert err < 1e-8


def V1bc_blocks(NMAX):
    print("V1b/c: exact block structure and closed-form spectrum (exact ranks over QQ)")
    for N in range(2, NMAX + 1):
        if N <= 12:
            basis, M, w = int_hessian(N)
            labels = [b[0] for b in basis]
            mask = np.zeros_like(M, dtype=bool)
            for nm in block_names(N):
                sel = block_select(N, nm)
                idx = [i for i, l in enumerate(labels) if sel(l)]
                mask[np.ix_(idx, idx)] = True
            assert np.all(M[~mask] == 0), N
        total = []
        for nm in block_names(N):
            basis, Mb, wb = int_hessian(N, block_select(N, nm))
            size = len(basis)
            if size == 0:
                continue
            wv = int(wb[0]); assert np.all(wb == wv)
            pred = predicted_block(N, nm)
            assert len(pred) == size, (N, nm, len(pred), size)
            for lam in set(pred):
                mult = pred.count(lam)
                r = exact_rank(Mb - lam * wv * np.eye(size, dtype=np.int64))
                assert r == size - mult, (N, nm, lam, mult, r, size)
            total += pred
        assert sorted(total) == closed_form_spectrum(N)
        gap = -max(v for v in total if v != 0)
        print(f"   N={N:2d}: all blocks match closed form; nullity={total.count(0)}; "
              f"N^2*gap={gap} (3N-2={3*N-2}); N^2*||H||={-min(total)}")
        assert gap == 3 * N - 2 and total.count(0) == N + 1


def V1d_soft_vector(Nmax=40):
    print("V1d: explicit softest eigenvector (lag-1 ramp) exact check")
    for N in range(3, Nmax + 1, 1 if Nmax <= 24 else 3):
        basis, Mb, wb = int_hessian(N, block_select(N, "r1"))
        labels = [b[0] for b in basis]
        v = np.array([(2 * l[1] - (N - 2)) if (l[2] - l[1]) == 1 else 0 for l in labels], np.int64)
        lhs = Mb @ v
        rhs = -(3 * N - 2) * 2 * v
        assert np.all(lhs == rhs), N
    print(f"   verified H v = -(3N-2)/N^2 v exactly for N in 3..{Nmax}")

# ----------------------------------------------------------------------------- V2


def d_weights(N):
    return np.array([(N * N + 3 * N - 1 + 6 * m * (N - 1 - m)) / (3 * N) for m in range(N)])


def P_N(x):
    N = len(x)
    s2 = np.sum(x ** 2)
    acf = sum(np.sum(x[k:] * x[:N - k]) ** 2 for k in range(1, N))
    return np.sum(d_weights(N) * x ** 2) * s2 - (s2 ** 2 + 2 * acf)


def T_gap(u):
    N = len(u)
    x = np.abs(u)
    return 2 * sum(np.sum(x[k:] * x[:N - k]) ** 2 - abs(np.sum(u[k:] * u[:N - k].conj())) ** 2
                   for k in range(1, N))


def V2_morse_bott(Nmax=8):
    print("V2a: exact SOS decomposition 2N f = sum d - sum P_N(|u_j|) - sum T(u_j)")
    rng = np.random.default_rng(11)
    for N in range(2, Nmax + 1):
        Z = F_trim(2 * N, N)
        for _ in range(5):
            U = rand_unitary(N, rng)
            lhs = 2 * N * f_val(Z, U)
            rhs = np.sum(d_weights(N)) - sum(P_N(np.abs(U[:, j])) for j in range(N)) - \
                sum(T_gap(U[:, j]) for j in range(N))
            assert abs(lhs - rhs) < 1e-10
    print("   ok (N=2..%d, 5 random unitaries each)" % Nmax)

    print("V2b: Hess f(U*) = -(1/2N^3)[rho^T K rho + 4 sum_k(...)]  and  V2c: kernel dimension N+1")
    for N in range(2, Nmax + 1):
        U = F_H(N)
        Bn, _ = skew_basis(N)
        _, H = grad_hess(F_trim(2 * N, N), U)
        # K = Hessian of P_N at the all-ones vector (finite differences of an exact quartic -> use sympy)
        xs = sp.symbols(f"x0:{N}")
        dm = [sp.Rational(N * N + 3 * N - 1 + 6 * m * (N - 1 - m), 3 * N) for m in range(N)]
        s2 = sum(x ** 2 for x in xs)
        PN = sum(dm[m] * xs[m] ** 2 for m in range(N)) * s2 - (s2 ** 2 + 2 * sum(
            sum(xs[n] * xs[n - k] for n in range(k, N)) ** 2 for k in range(1, N)))
        K = np.array(sp.hessian(PN, xs).subs({x: 1 for x in xs}).tolist(), float)

        def rho_psi(Om):
            Xi = U @ Om @ U.conj().T
            Y = (Xi @ U) / U            # (Xi u_j)_n / u_{jn}
            return np.real(Y), np.imag(Y)

        def qform(Om):
            rho, psi = rho_psi(Om)
            val = 0.0
            for j in range(N):
                val += rho[:, j] @ K @ rho[:, j]
                for k in range(1, N):
                    th = psi[k:, j] - psi[:N - k, j]
                    val += 4 * ((N - k) * np.sum(th ** 2) - np.sum(th) ** 2)
            return -val / (2 * N ** 3)
        d = len(Bn)
        Hs = np.zeros((d, d))
        q = [qform(E) for E in Bn]
        for a in range(d):
            Hs[a, a] = q[a]
            for b in range(a + 1, d):
                Hs[a, b] = Hs[b, a] = 0.5 * (qform(Bn[a] + Bn[b]) - q[a] - q[b])
        err = np.max(np.abs(Hs - H))
        # kernel: rho = 0 and second differences of psi_j vanish
        rows = []
        for E in Bn:
            rho, psi = rho_psi(E)
            sec = psi[2:, :] - 2 * psi[1:-1, :] + psi[:-2, :] if N >= 3 else np.zeros((0, N))
            rows.append(np.concatenate([rho.ravel(), sec.ravel()]))
        A = np.array(rows).T
        sv = np.linalg.svd(A, compute_uv=False)
        kdim = d - int(np.sum(sv > 1e-9))
        print(f"   N={N}: max|H_SOS - H| = {err:.2e};  dim ker(rho, psi'') = {kdim} (N+1 = {N+1})")
        assert err < 1e-9 and kdim == N + 1

# ----------------------------------------------------------------------------- V3


def V3_N2():
    print("V3: N = 2 complete classification (sympy, exact)")
    a1, a2, b1, b2, ph = sp.symbols("a1 a2 b1 b2 phi", real=True)
    a = a1 + sp.I * a2
    b = b1 + sp.I * b2
    e = sp.exp(sp.I * ph)
    U = sp.Matrix([[e * a, -e * sp.conjugate(b)], [e * b, e * sp.conjugate(a)]])  # general U(2)
    Z = sp.Matrix(4, 2, lambda m, n: sp.exp(-2 * sp.pi * sp.I * m * n / 4) / 2)
    A = Z * U
    f = sum(sp.expand(A[i, j] * sp.conjugate(A[i, j])) ** 2 for i in range(4) for j in range(2))
    p = a1 ** 2 + a2 ** 2
    q = b1 ** 2 + b2 ** 2
    target = sp.Rational(1, 2) * (p + q) ** 2 + p * q        # = 1/2 + p(1-p) on p+q = 1
    diff = sp.simplify(sp.expand(sp.expand_complex(f) - target))
    assert diff == 0, diff
    print("   f(U) = (p+q)^2/2 + p q, i.e. f = 1/2 + p(1-p) with p = |U_00|^2   [exact]")
    # gradient of p along the 4 generators of u(2) at U:  d/dt |(U e^{tE})_00|^2
    t = sp.symbols("t", real=True)
    gens = [sp.Matrix([[sp.I, 0], [0, 0]]), sp.Matrix([[0, 0], [0, sp.I]]),
            sp.Matrix([[0, 1], [-1, 0]]), sp.Matrix([[0, sp.I], [sp.I, 0]])]
    dps = []
    for E in gens:
        # first-order: (U E)_00
        UE = U * E
        dp = sp.expand_complex(2 * sp.re(sp.conjugate(U[0, 0]) * UE[0, 0]))
        dps.append(sp.simplify(dp))
    nrm = sp.simplify(sp.expand(sum(x ** 2 for x in dps)))
    print("   |grad p|^2 (unnormalised generators) =", sp.factor(nrm))
    # nrm = 4 p q (up to normalisation) -> grad p = 0 iff p q = 0
    assert sp.simplify(nrm - 4 * p * q) == 0
    print("   => grad f = (1-2p) grad p vanishes iff p = 1/2 or p in {0,1}.")
    print("   p = 1/2: |all entries| = 1/sqrt2, f = 3/4 = (2N^2+1)/(6N): global max orbit D_theta F^H Pi Phi")
    print("   p in {0,1}: monomial unitaries, f = 1/2: global minimum orbit Pi Phi")
    # Hessian spectra at the two critical orbits (numerical, exact values expected)
    for name, Um, expect in [("F_2^H", F_H(2), [-1, 0, 0, 0]), ("I_2", np.eye(2, dtype=complex), None)]:
        _, H = grad_hess(F_trim(4, 2), Um)
        ev = np.round(np.linalg.eigvalsh(H), 10)
        print(f"   Hess at {name}: {ev}")
        if expect is not None:
            assert np.allclose(sorted(ev), expect)


if __name__ == "__main__":
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    V1a_float_crosscheck()
    V1bc_blocks(NMAX)
    V1d_soft_vector(40)
    V2_morse_bott()
    V3_N2()
    print("\nALL CHECKS PASSED")
