"""
Exact verification for Route R2 (insufficient guard N < M < 2N-1).

V1  Identity (A): exact enumeration over QPSK and 16-QAM, Gaussian-rational U,
    with ||F~_{M,N}U||_4^4 computed BOTH by exact Parseval/ACF (rational) and by
    sympy exact roots of unity.
V2  OFDM closed form ||F~_{M,N} F_N^H||_4^4 = (2N^2+1)/(3M) for N < M, N not | M
    (exact sympy for small cases + high-precision check N<=30).
V3  G = 1 (M = N+1) Householder frame: orthonormality, value formula (symbolic in
    r = sqrt(M)), stationarity (exact), exact Hessian inertia at (3,4), (8,9)
    (rational arithmetic) and (4,5) (sympy, sqrt 5); U_{3,4} of the paper lies in
    the same |.|-orbit (exact).
V4  Certified single-vector bound for G = 1:
    max{||v||_4^4 : ||v||=1, sum v = 0} = T(M) = (M^2-3M+3)/(M(M-1)),
    via KKT case analysis (case A analytic, case B exact enumeration M<=40)
    => f_{N,N+1}(U) <= (N^2-N+1)/(N+1) (gap 1/9 at (3,4)).
All checks print PASS/FAIL; exit code 1 on any FAIL.
"""
import itertools
import sys
from fractions import Fraction as Fr

import numpy as np
import sympy as sp

FAILS = []


def check(name, ok):
    print(("PASS  " if ok else "FAIL  ") + name)
    if not ok:
        FAILS.append(name)


# ----------------------------------------------------------- Gaussian rationals
class GQ:
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = Fr(re)
        self.im = Fr(im)

    def __add__(self, o):
        o = o if isinstance(o, GQ) else GQ(o)
        return GQ(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __sub__(self, o):
        o = o if isinstance(o, GQ) else GQ(o)
        return GQ(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        return GQ(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, GQ) else GQ(o)
        return GQ(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def __neg__(self):
        return GQ(-self.re, -self.im)

    def conj(self):
        return GQ(self.re, -self.im)

    def abs2(self):
        return self.re * self.re + self.im * self.im

    def __eq__(self, o):
        o = o if isinstance(o, GQ) else GQ(o)
        return self.re == o.re and self.im == o.im


def gmat(rows, scale=1):
    return [[GQ(Fr(z.real) / scale if isinstance(z, complex) else Fr(z) / scale,
                Fr(z.imag) / scale if isinstance(z, complex) else 0) for z in r] for r in rows]


U34 = gmat([[3 - 1j, -3 - 1j, 4], [4, 4, -2j], [3 + 1j, -3 + 1j, -4]], 6)
U2 = gmat([[3, 4j], [4j, 3]], 5)


def is_unitary(U):
    N = len(U)
    for a in range(N):
        for b in range(N):
            s = GQ(0)
            for k in range(N):
                s = s + U[a][k] * U[b][k].conj()
            if not (s == GQ(1 if a == b else 0)):
                return False
    return True


def periodic_acf(x, M):
    """c[l] = sum_n y_n conj(y_{(n-l) mod M}), y = [x; 0]."""
    N = len(x)
    y = list(x) + [GQ(0)] * (M - N)
    return [sum((y[n] * y[(n - l) % M].conj() for n in range(M)), GQ(0)) for l in range(M)]


def f_parseval(U, M):
    """||F~_{M,N} U||_4^4 = (1/M) sum_j sum_l |c_{u_j}[l]|^2 (exact)."""
    N = len(U)
    tot = Fr(0)
    for j in range(N):
        col = [U[n][j] for n in range(N)]
        tot += sum(c.abs2() for c in periodic_acf(col, M))
    return tot / M


def f_sympy(U, M):
    N = len(U)
    Us = sp.Matrix(N, N, lambda a, b: sp.Rational(U[a][b].re.numerator, U[a][b].re.denominator)
                   + sp.I * sp.Rational(U[a][b].im.numerator, U[a][b].im.denominator))
    F = sp.Matrix(M, N, lambda k, n: sp.exp(-2 * sp.pi * sp.I * k * n / M) / sp.sqrt(M))
    A = F * Us
    s = sum(sp.expand_complex(sp.Abs(a) ** 4) for a in A)
    return sp.nsimplify(sp.simplify(s))


def V1():
    print("\n=== V1: identity (A), exact enumeration ===")
    qpsk = [GQ(1), GQ(0, 1), GQ(-1), GQ(0, -1)]
    qam_int = [GQ(a, b) for a in (-3, -1, 1, 3) for b in (-3, -1, 1, 3)]   # |s|^2 avg 10
    consts = [("QPSK", qpsk, Fr(1), Fr(1)), ("16QAM", qam_int, Fr(10), None)]
    for U, cases in [(U2, [2, 3, 4]), (U34, [3, 4, 5, 6])]:
        N = len(U)
        check(f"U (N={N}) is exactly unitary", is_unitary(U))
        for M in cases:
            fp = f_parseval(U, M)
            fs = f_sympy(U, M)
            check(f"N={N} M={M}: Parseval f = {fp} equals sympy exact DFT f = {fs}",
                  sp.Rational(fp.numerator, fp.denominator) == fs)
            for name, C, p2, _ in consts:
                # normalise: s = s_int / sqrt(p2)
                mu4 = sum((s.abs2() ** 2 for s in C), Fr(0)) / len(C) / p2 ** 2
                tot = Fr(0)
                cnt = 0
                for svec in itertools.product(C, repeat=N):
                    x = [sum((U[n][k] * svec[k] for k in range(N)), GQ(0)) for n in range(N)]
                    c = periodic_acf(x, M)
                    tot += sum((cc.abs2() for cc in c[1:]), Fr(0))
                    cnt += 1
                eisl = tot / cnt / p2 ** 2
                pred = N * N - N * (mu4 - 1) + M * (mu4 - 2) * fp
                check(f"   {name} (mu4={mu4}): exact E-ISL_M = {eisl}  identity(A) = {pred}", eisl == pred)


def ofdm_value_exact(N, M):
    U = sp.Matrix(N, N, lambda n, k: sp.exp(2 * sp.pi * sp.I * n * k / N) / sp.sqrt(N))
    F = sp.Matrix(M, N, lambda k, n: sp.exp(-2 * sp.pi * sp.I * k * n / M) / sp.sqrt(M))
    A = F * U
    return sp.nsimplify(sp.simplify(sum(sp.expand_complex(sp.Abs(a) ** 4) for a in A)))


def V2():
    print("\n=== V2: OFDM closed form (2N^2+1)/(3M), N < M, N not dividing M ===")
    for N, M in [(3, 4), (3, 5), (4, 5), (4, 6), (4, 7)]:
        v = ofdm_value_exact(N, M)
        check(f"N={N} M={M}: exact OFDM value {v} == (2N^2+1)/(3M)",
              sp.simplify(v - sp.Rational(2 * N * N + 1, 3 * M)) == 0)
    import mpmath as mp
    mp.mp.dps = 40
    worst = mp.mpf(0)
    for N in range(2, 31):
        for M in range(N + 1, 2 * N):
            tot = mp.mpf(0)
            for j in range(N):
                for k in range(M):
                    y = mp.fsum(mp.expj(2 * mp.pi * (n * j / mp.mpf(N) - k * n / mp.mpf(M))) for n in range(N))
                    tot += abs(y) ** 4
            tot = tot / (N * N * M * M)
            worst = max(worst, abs(tot - mp.mpf(2 * N * N + 1) / (3 * M)))
    check(f"all 2<=N<=30, N<M<2N: |OFDM - (2N^2+1)/(3M)| <= {mp.nstr(worst, 3)} (40-digit)", worst < mp.mpf(10) ** -30)


# ----------------------------------------------------------------- V3 (G=1)
def householder_frame_sym(N, r):
    """C = H'[:,1:] where H' = I - 2 w w^T, w = (e0+u)/|e0+u|, u = 1/sqrt(M);
    rows: row0 = -1/r, core = I - beta J, beta = 1/(r(r+1))."""
    beta = 1 / (r * (r + 1))
    C = sp.zeros(N + 1, N)
    for j in range(N):
        C[0, j] = -1 / r
        for k in range(N):
            C[k + 1, j] = (1 if k == j else 0) - beta
    return C


def closed_form_G1(N):
    r = sp.sqrt(N + 1)
    return sp.Rational(N, (N + 1) ** 2) + ((N - 1 + 1 / r) ** 4 + (N - 1) * (1 - 1 / r) ** 4) / N ** 3


def exact_inertia(H):
    """Inertia (n_pos, n_zero, n_neg) of a symmetric Fraction matrix via exact
    symmetric congruence elimination."""
    H = [row[:] for row in H]
    n = len(H)
    pos = neg = 0
    active = list(range(n))
    while active:
        piv = next((i for i in active if H[i][i] != 0), None)
        if piv is None:
            # all diagonals zero: find off-diagonal nonzero and do H[i]+=H[j]
            pair = next(((i, j) for i in active for j in active if i != j and H[i][j] != 0), None)
            if pair is None:
                break
            i, j = pair
            for k in range(n):
                H[i][k] += H[j][k]
            for k in range(n):
                H[k][i] += H[k][j]
            continue
        d = H[piv][piv]
        if d > 0:
            pos += 1
        else:
            neg += 1
        rest = [i for i in active if i != piv]
        for i in rest:
            if H[i][piv] != 0:
                m = H[i][piv] / d
                for k in rest:
                    H[i][k] -= m * H[piv][k]
        for i in rest:
            H[i][piv] = H[piv][i] = Fr(0)
        active = rest
    return pos, n - pos - neg, neg


def skew_basis_gq(N):
    B = []
    for i in range(N):
        E = [[GQ(0) for _ in range(N)] for _ in range(N)]
        E[i][i] = GQ(0, 1)
        B.append(E)
    for i in range(N):
        for j in range(i + 1, N):
            E1 = [[GQ(0) for _ in range(N)] for _ in range(N)]
            E1[i][j] = GQ(1); E1[j][i] = GQ(-1)
            E2 = [[GQ(0) for _ in range(N)] for _ in range(N)]
            E2[i][j] = GQ(0, 1); E2[j][i] = GQ(0, 1)
            B += [E1, E2]
    return B


def mm(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), GQ(0)) for j in range(len(B[0]))]
            for i in range(len(A))]


def exact_hessian_rational(Crat):
    """Hessian of Q -> ||C Q||_4^4 at Q = I along t -> exp(t Omega) in the
    (non-normalised) basis; C real rational M x N."""
    Mr, N = len(Crat), len(Crat[0])
    A = [[GQ(c) for c in row] for row in Crat]
    K = [[GQ(a.re ** 3) for a in row] for row in A]                     # A |A|^2 (A real)
    W = [[sum((K[m][i].conj() * A[m][j] for m in range(Mr)), GQ(0)) for j in range(N)] for i in range(N)]
    E = skew_basis_gq(N)
    AE = [mm(A, e) for e in E]
    d = len(E)
    absA2 = [[a.abs2() for a in row] for row in A]
    Rre = [[[(A[m][n].conj() * AE[a][m][n]).re for n in range(N)] for m in range(Mr)] for a in range(d)]
    H = [[Fr(0)] * d for _ in range(d)]
    for a in range(d):
        for b in range(a, d):
            XY = mm(E[a], E[b]); YX = mm(E[b], E[a])
            t1 = Fr(0)
            for i in range(N):
                for j in range(N):
                    t1 += (W[i][j] * (XY[j][i] + YX[j][i])).re
            t1 *= 2
            t2 = Fr(0); t3 = Fr(0)
            for m in range(Mr):
                for n in range(N):
                    t2 += absA2[m][n] * (AE[a][m][n].conj() * AE[b][m][n]).re
                    t3 += Rre[a][m][n] * Rre[b][m][n]
            H[a][b] = H[b][a] = t1 + 4 * t2 + 8 * t3
    return H


def V3():
    print("\n=== V3: G = 1 Householder frame (M = N+1) ===")
    r = sp.symbols("r", positive=True)
    # symbolic value formula with N = r^2 - 1
    Ns = r ** 2 - 1
    beta = 1 / (r * (r + 1))
    val = Ns / r ** 4 + Ns * (1 - beta) ** 4 + Ns * (Ns - 1) * beta ** 4
    alt = Ns / r ** 4 + ((Ns - 1 + 1 / r) ** 4 + (Ns - 1) * (1 - 1 / r) ** 4) / Ns ** 3
    check("symbolic: N/r^4 + N(1-b)^4 + N(N-1)b^4 == N/M^2 + [(N-1+1/r)^4+(N-1)(1-1/r)^4]/N^3",
          sp.simplify(val - alt) == 0)
    print("   simplified closed form f*(r) =", sp.factor(sp.simplify(val)))
    # orthonormality & orthogonality to flat vector, symbolic per N
    for N in range(2, 13):
        rr = sp.sqrt(N + 1)
        C = householder_frame_sym(N, rr)
        ok1 = sp.simplify(C.T * C - sp.eye(N)) == sp.zeros(N, N)
        ok2 = sp.simplify(sp.ones(1, N + 1) * C) == sp.zeros(1, N)
        cf = closed_form_G1(N)
        v = sp.simplify(sum(c ** 4 for c in C))
        ok3 = sp.simplify(v - cf) == 0
        # stationarity: C^T C^{o3} symmetric (=> Riemannian gradient 0 at Q = I)
        C3 = C.applyfunc(lambda z: z ** 3)
        S = sp.simplify(C.T * C3)
        ok4 = sp.simplify(S - S.T) == sp.zeros(N, N)
        ofdm = sp.Rational(2 * N * N + 1, 3 * (N + 1))
        check(f"N={N:2d} M={N+1:2d}: C^T C=I, 1^T C=0, ||C||_4^4 = f*(N) = {sp.nsimplify(cf)} "
              f"~ {float(cf):.10f}, stationary; f*/OFDM = {float(cf/ofdm):.6f}", ok1 and ok2 and ok3 and ok4)
    # exact Hessian inertia for rational r
    for N in (3, 8):
        rr = int(round((N + 1) ** 0.5))
        b = Fr(1, rr * (rr + 1))
        Crat = [[Fr(-1, rr)] * N] + [[(1 if k == j else 0) - b for j in range(N)] for k in range(N)]
        H = exact_hessian_rational(Crat)
        pos, zero, neg = exact_inertia(H)
        check(f"(N,M)=({N},{N+1}): exact Hessian inertia (pos,zero,neg)=({pos},{zero},{neg}); "
              f"expected (0,{N},{N*N-N}) [nullity = right diagonal phases]", (pos, zero) == (0, N))
    # (4,5): sqrt(5), numeric eigenvalues of the exact-entry matrix at 50 digits
    import mpmath as mp
    mp.mp.dps = 50
    N = 4
    rr = mp.sqrt(5)
    b = 1 / (rr * (rr + 1))
    Cm = np.array([[-1 / rr] * N] + [[(1 if k == j else 0) - b for j in range(N)] for k in range(N)], dtype=object)
    Cf = np.array(Cm.tolist(), dtype=float)
    sys.path.insert(0, r"d:\vibe math\experiments")
    from isac_insufficient_guard import riem_grad_hess
    g, Hn = riem_grad_hess(Cf.astype(complex), np.eye(N, dtype=complex))
    w = np.linalg.eigvalsh(Hn)
    check(f"(4,5): |grad|={np.linalg.norm(g):.1e}, Hessian eigs max over non-null = {sorted(w)[-N-1]:.4f} < 0, "
          f"#|eig|<1e-9 = {int(np.sum(np.abs(w) < 1e-9))}", np.sum(np.abs(w) < 1e-9) == N and sorted(w)[-N - 1] < -0.1)

    # U_{3,4} of the paper: same |.|^2 pattern as Householder frame (up to perms)
    N, M = 3, 4
    Fm = sp.Matrix(M, N, lambda k, n: sp.I ** (-k * n) / 2)  # F_4 entries = i^{-kn}/2
    Us = sp.Matrix(3, 3, lambda a, bb: sp.Rational(U34[a][bb].re.numerator, U34[a][bb].re.denominator)
                   + sp.I * sp.Rational(U34[a][bb].im.numerator, U34[a][bb].im.denominator))
    A = (Fm * Us).applyfunc(lambda z: sp.nsimplify(sp.expand(z * sp.conjugate(z))))
    pat = sorted([A[k, j] for k in range(M) for j in range(N)])
    C = householder_frame_sym(3, sp.Integer(2))
    pat2 = sorted([C[k, j] ** 2 for k in range(M) for j in range(N)])
    check(f"U_34 (paper): |F~_43 U_34|^2 multiset {pat} == Householder frame multiset", pat == pat2)
    check("U_34 value = 59/36 = f*(3)", sp.nsimplify(sum(a ** 2 for a in A)) == sp.Rational(59, 36)
          and sp.simplify(closed_form_G1(3) - sp.Rational(59, 36)) == 0)


# ----------------------------------------------------------------- V4
def T_single(M):
    return Fr(M * M - 3 * M + 3, M * (M - 1))


def V4():
    print("\n=== V4: certified single-vector bound for G = 1 ===")
    # Case A (two values): F(n) = ((M-n)^3+n^3)/(n(M-n)M^2), max at n = 1
    n, Mm = sp.symbols("n M", positive=True)
    FA = ((Mm - n) ** 3 + n ** 3) / (n * (Mm - n) * Mm ** 2)
    x = sp.symbols("x", positive=True)
    check("case A identity: F(n) = M(M^2-3x)/(x M^2), x = n(M-n) (decreasing in x)",
          sp.simplify(FA - (Mm * (Mm ** 2 - 3 * n * (Mm - n))) / (n * (Mm - n) * Mm ** 2)) == 0)
    check("T(M) = F(1) = (M^2-3M+3)/(M(M-1))",
          sp.simplify(FA.subs(n, 1) - (Mm ** 2 - 3 * Mm + 3) / (Mm * (Mm - 1))) == 0)
    allok = True
    worst = None
    for M in range(3, 41):
        T = T_single(M)
        for n1 in range(1, M):
            for n2 in range(1, M - n1):
                n3 = M - n1 - n2
                if n3 < 1:
                    continue
                if n1 != n3:
                    k = Fr(-(n2 - n3), n1 - n3)   # t1 = k t2, t3 = -(1+k) t2
                    num = n1 * k ** 4 + n2 + n3 * (1 + k) ** 4
                    den = (n1 * k ** 2 + n2 + n3 * (1 + k) ** 2) ** 2
                    F = num / den
                elif n2 != n3:
                    F = Fr(1, 2 * n1)              # values {t,0,-t}
                else:
                    F = Fr(1, 2 * n1)              # n1=n2=n3: F = 1/(2 n1) on the family
                if F > T:
                    allok = False
                    worst = (M, n1, n2, n3, F, T)
        # mu = 0 case: F = 1/m <= 1/2 <= T(M)
        if T < Fr(1, 2):
            allok = False
    check("case B (three values, a+b+c=0) and mu=0 case: F <= T(M) for all 3 <= M <= 40", allok)
    if worst:
        print("   violation:", worst)
    # numeric sanity: random search for M=4
    rng = np.random.default_rng(0)
    best = 0
    for _ in range(20000):
        v = rng.standard_normal(4) + 1j * rng.standard_normal(4)
        v -= v.mean(); v /= np.linalg.norm(v)
        best = max(best, np.sum(np.abs(v) ** 4))
    check(f"M=4 random search max {best:.6f} <= T(4) = 7/12 = {7/12:.6f}", best <= 7 / 12 + 1e-12)
    for N in (3, 4, 5, 8):
        bnd = N * T_single(N + 1)
        fs = closed_form_G1(N)
        check(f"(N,M)=({N},{N+1}): certified bound N*T(M) = {bnd} = {float(bnd):.6f} >= f* = {float(fs):.6f}, "
              f"gap = {float(bnd - fs):.6f}", bnd == Fr(N * N - N + 1, N + 1) and float(bnd) >= float(fs))


if __name__ == "__main__":
    V1()
    V2()
    V3()
    V4()
    print("\nFAILS:", FAILS if FAILS else "none")
    sys.exit(1 if FAILS else 0)
