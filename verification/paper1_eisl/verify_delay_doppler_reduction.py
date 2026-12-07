# -*- coding: utf-8 -*-
"""
Exact (symbolic / integer) verification of the 2D delay-Doppler EISL reduction
(Route R3 of pharos/projects/isac_eisl_extensions).

Checks
  V1  4th-moment identity for E|s^H B s|^2, general i.i.d. zero-mean unit-power
      entries with ARBITRARY moments (pseudo-variance sig = E s^2, E s^3 conj(s),
      E s^4, E |s|^2 s, ...).  Result:
        E|s^H B s|^2 = |tr B|^2 + ||B||_F^2 + |sig|^2 tr(B conj(B))
                       + (mu4 - 2 - |sig|^2) sum_a |B_aa|^2
      i.e. only (sig, mu4) enter; E s^4 and E s^3 conj(s) never appear.
  V2  Reduction (B) by EXACT enumeration over finite constellations, with an
      exact Gaussian-rational unitary U (Cayley transform), P = 4 (Doppler
      phases are powers of -i), integer weights w(k,d):
        E sum w|A_x|^2 = sum_{k,d} w (N-|k|) + sum_d w(0,d)|sum_n e^{-j2pi dn/P}|^2
                         + (mu4-2) sum_j sum_{k,d} w |A_{u_j}(k,d)|^2
      constellations: 16-QAM (sig=0, E s^4 != 0), 2-ring QPSK (sig=0),
      QPSK (mu4=1), and BPSK (sig=1) as a negative control (needs the sig term).
  V3  Volume identity sum_{k,d}|A_u(k,d)|^2 = P ||u||^4 for symbolic u, N=3,
      P in {3,4,5,6}; negative control P=2<N fails.
  V4  Delay-Doppler duality:  sum_k sum_d b(d)|A_u(k,d)|^2 = sum_t K(t)|r_u(t)|^2,
      K(t)=sum_d b(d) e^{-j2pi d t/P}; and J_{a,K} = J_{K,a} for the quartic
      form  sum_{k,t} a(k)K(t) sum_n u_n u*_{n-k} u*_{n-t} u_{n-k-t}  (symbolic).
  V5  1D constants: w = 1{d=0, 1<=k<=N-1} gives the paper's Eq.(1) via its
      Parseval identity (exact, with the Cayley unitary).
Run:  D:\\miniconda3\\python.exe verification\\verify_delay_doppler_reduction.py
"""
import itertools
import sys
from fractions import Fraction

import sympy as sp

OK = True


def report(name, cond):
    global OK
    OK = OK and bool(cond)
    print(("[PASS] " if cond else "[FAIL] ") + name)


# ---------------------------------------------------------------- V1
def v1_moment_identity(N=3):
    s = sp.symbols(f"s0:{N}")
    sb = sp.symbols(f"sb0:{N}")          # conj(s) as independent symbol
    B = sp.Matrix(N, N, lambda a, b: sp.Symbol(f"B{a}{b}"))
    Bb = sp.Matrix(N, N, lambda a, b: sp.Symbol(f"Bb{a}{b}"))  # conj(B)
    sig, sigb, mu4, m21, m12, m31, m13, m40, m04, m30, m03 = sp.symbols(
        "sig sigb mu4 m21 m12 m31 m13 m40 m04 m30 m03")
    mom = {(0, 0): 1, (1, 0): 0, (0, 1): 0, (1, 1): 1, (2, 0): sig, (0, 2): sigb,
           (2, 1): m21, (1, 2): m12, (2, 2): mu4, (3, 1): m31, (1, 3): m13,
           (4, 0): m40, (0, 4): m04, (3, 0): m30, (0, 3): m03}
    z = sum(sb[a] * B[a, b] * s[b] for a in range(N) for b in range(N))
    zb = sum(s[a] * Bb[a, b] * sb[b] for a in range(N) for b in range(N))
    poly = sp.Poly(sp.expand(z * zb), *s, *sb)
    E = 0
    for monom, coeff in poly.terms():
        val = coeff
        for a in range(N):
            val *= mom[(monom[a], monom[N + a])]
        E += val
    trB = sum(B[a, a] for a in range(N))
    trBb = sum(Bb[a, a] for a in range(N))
    fro = sum(B[a, b] * Bb[a, b] for a in range(N) for b in range(N))
    tBBb = sum(B[a, b] * Bb[b, a] for a in range(N) for b in range(N))
    diag = sum(B[a, a] * Bb[a, a] for a in range(N))
    formula = trB * trBb + fro + sig * sigb * tBBb + (mu4 - 2 - sig * sigb) * diag
    report(f"V1 4th-moment identity (N={N}, all moments symbolic)",
           sp.expand(E - formula) == 0)
    free = sp.expand(E).free_symbols
    report("V1 E s^4, E s^3 s*, E|s|^2 s do not appear",
           not (free & {m21, m12, m31, m13, m40, m04, m30, m03}))


# ---------------------------------------------------------------- helpers (Gaussian integers as (re, im) int pairs)
def gmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def gadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def gconj(x):
    return (x[0], -x[1])


def gabs2(x):
    return x[0] * x[0] + x[1] * x[1]


def cayley_unitary(N):
    """Exact Gaussian-rational unitary U = (I - S)(I + S)^{-1}, S skew-Hermitian."""
    I = sp.I
    if N == 3:
        S = sp.Matrix([[I, 1 + 2 * I, -1], [-1 + 2 * I, 2 * I, 3], [1, -3, -I]])
    elif N == 4:
        S = sp.Matrix([[I, 1 + 2 * I, -1, 2], [-1 + 2 * I, 2 * I, 3, I],
                       [1, -3, -I, 1 - I], [-2, I, -1 - I, 3 * I]])
    else:
        raise ValueError
    assert sp.simplify(S.H + S) == sp.zeros(N, N)
    U = sp.simplify((sp.eye(N) - S) * (sp.eye(N) + S).inv())
    assert sp.simplify(U.H * U - sp.eye(N)) == sp.zeros(N, N)
    den = sp.ilcm(*[sp.fraction(sp.nsimplify(sp.re(e)))[1] for e in U] +
                  [sp.fraction(sp.nsimplify(sp.im(e)))[1] for e in U])
    V = [[(int(sp.re(U[a, b] * den)), int(sp.im(U[a, b] * den))) for b in range(N)]
         for a in range(N)]
    return U, V, int(den)


def phase_P4(d, n):
    """e^{-j 2 pi d n / 4} = (-i)^{dn} as Gaussian integer."""
    return [(1, 0), (0, -1), (-1, 0), (0, 1)][(d * n) % 4]


def amb_int(x, N, k, d):
    """A_x(k,d) = sum_n x_n conj(x_{n-k}) e^{-j2pi dn/4}, x Gaussian integers."""
    acc = (0, 0)
    for n in range(max(0, k), min(N, N + k)):
        acc = gadd(acc, gmul(gmul(x[n], gconj(x[n - k])), phase_P4(d, n)))
    return acc


def v2_reduction_enum():
    P = 4
    consts = {
        "16-QAM": ([(a, b) for a in (-3, -1, 1, 3) for b in (-3, -1, 1, 3)]),
        "2ringQPSK": [(1, 0), (0, 1), (-1, 0), (0, -1), (2, 0), (0, 2), (-2, 0), (0, -2)],
        "QPSK": [(1, 1), (1, -1), (-1, 1), (-1, -1)],
        "BPSK": [(1, 0), (-1, 0)],
    }
    for N in (3, 4):
        U, V, den = cayley_unitary(N)
        # integer weights w(k,d), fixed pseudo-random pattern (deterministic)
        ks = range(-(N - 1), N)
        w = {(k, d): ((3 * k * k + 5 * d + 7 * k * d + 2) % 5) for k in ks for d in range(P)}
        for name, pts in consts.items():
            if N == 4 and name == "16-QAM":
                continue  # 65536 vectors; N=3 suffices for 16-QAM
            M = len(pts)
            p2 = Fraction(sum(gabs2(p) for p in pts), M)       # E|s|^2 (unnormalised)
            p4 = Fraction(sum(gabs2(p) ** 2 for p in pts), M)
            sigc = [sum(gmul(p, p)[i] for p in pts) for i in (0, 1)]
            sig2 = Fraction(sigc[0] ** 2 + sigc[1] ** 2, M * M) / (p2 * p2)  # |E s^2|^2 normalised
            mu4 = p4 / (p2 * p2)
            tot = Fraction(0)
            for sv in itertools.product(pts, repeat=N):
                x = []
                for a in range(N):
                    acc = (0, 0)
                    for b in range(N):
                        acc = gadd(acc, gmul(V[a][b], sv[b]))
                    x.append(acc)
                for (k, d), wk in w.items():
                    if wk:
                        tot += wk * gabs2(amb_int(x, N, k, d))
            # normalise: x_true = (V/den) s / sqrt(p2); |A|^2 degree 4
            lhs = tot / (M ** N) / (Fraction(den) ** 4 * p2 * p2)
            # RHS
            const = Fraction(0)
            for (k, d), wk in w.items():
                const += wk * (N - abs(k))
                if k == 0:
                    tr = (0, 0)
                    for n in range(N):
                        tr = gadd(tr, phase_P4(d, n))
                    const += wk * gabs2(tr)
            colsum = Fraction(0)
            for j in range(N):
                uj = [V[a][j] for a in range(N)]
                for (k, d), wk in w.items():
                    if wk:
                        colsum += wk * gabs2(amb_int(uj, N, k, d))
            colsum /= Fraction(den) ** 4
            # extra pseudo-variance term |sig|^2 * sum w * [tr(B conj B) - sum|B_aa|^2]
            rhs0 = const + (mu4 - 2) * colsum
            if sig2 == 0:
                report(f"V2 exact reduction N={N}, P=4, {name} (mu4={mu4}, |Es^2|^2=0): "
                       f"E={lhs} == {rhs0}", lhs == rhs0)
            else:
                # compute the sig term exactly via sympy (B = U^H M U)
                extra = Fraction(0)
                Us = U
                for (k, d), wk in w.items():
                    if not wk:
                        continue
                    Mkd = sp.zeros(N, N)
                    for n in range(max(0, k), min(N, N + k)):
                        Mkd[n - k, n] = sp.exp(-2 * sp.pi * sp.I * d * n / P)
                    Bm = sp.expand(Us.H * Mkd * Us)
                    t = sum(Bm[a, b] * sp.conjugate(Bm[b, a]) for a in range(N) for b in range(N))
                    t -= sum(Bm[a, a] * sp.conjugate(Bm[a, a]) for a in range(N))
                    t = sp.nsimplify(sp.expand(t))
                    extra += wk * Fraction(int(sp.fraction(t)[0]), int(sp.fraction(t)[1]))
                rhs1 = rhs0 + sig2 * extra
                report(f"V2 control N={N}, {name} (|Es^2|^2={sig2}): naive formula FAILS "
                       f"(E={lhs} vs {rhs0})", lhs != rhs0)
                report(f"V2 control N={N}, {name}: corrected formula with |sig|^2 term holds",
                       lhs == rhs1)
    # QAM: E s^4 != 0 yet identity holds
    pts = [(a, b) for a in (-3, -1, 1, 3) for b in (-3, -1, 1, 3)]
    s4 = [sum(gmul(gmul(p, p), gmul(p, p))[i] for p in pts) for i in (0, 1)]
    report(f"V2 16-QAM has E s^4 = {Fraction(s4[0], 16 * 100)} != 0 (normalised) "
           f"but it does not enter", s4[0] != 0)


# ---------------------------------------------------------------- V3 / V4 symbolic
def sym_vec(N, name="u"):
    re = sp.symbols(f"{name}r0:{N}", real=True)
    im = sp.symbols(f"{name}i0:{N}", real=True)
    return [re[n] + sp.I * im[n] for n in range(N)]


def amb_sym(u, N, k, d, P):
    return sum(u[n] * sp.conjugate(u[n - k]) * sp.exp(-2 * sp.pi * sp.I * d * n / P)
               for n in range(max(0, k), min(N, N + k)))


def acf_sym(u, N, t):
    return sum(u[n] * sp.conjugate(u[n - t]) for n in range(max(0, t), min(N, N + t)))


def v3_volume(N=3):
    u = sym_vec(N)
    nrm2 = sum(sp.expand(x * sp.conjugate(x)) for x in u)
    for P in (3, 4, 5, 6, 2):
        tot = 0
        for k in range(-(N - 1), N):
            for d in range(P):
                A = amb_sym(u, N, k, d, P)
                tot += sp.expand(A * sp.conjugate(A))
        diff = sp.simplify(sp.expand(sp.expand_complex(tot - P * nrm2 ** 2)))
        if P >= N:
            report(f"V3 volume identity N={N}, P={P}: sum|A|^2 = P||u||^4", diff == 0)
        else:
            report(f"V3 negative control P={P}<N={N}: identity fails (aliasing)", diff != 0)


def v4_duality(N=3, P=4):
    u = sym_vec(N)
    b = sp.symbols(f"b0:{P}", real=True)  # arbitrary real Doppler weights
    K = {t: sum(b[d] * sp.exp(-2 * sp.pi * sp.I * d * t / P) for d in range(P))
         for t in range(-(N - 1), N)}
    lhs = 0
    for k in range(-(N - 1), N):
        for d in range(P):
            A = amb_sym(u, N, k, d, P)
            lhs += b[d] * A * sp.conjugate(A)
    rhs = sum(K[t] * acf_sym(u, N, t) * sp.conjugate(acf_sym(u, N, t)) for t in range(-(N - 1), N))
    report(f"V4 all-delay duality N={N}, P={P}: sum_k sum_d b(d)|A(k,d)|^2 = sum_t K(t)|r(t)|^2",
           sp.simplify(sp.expand(sp.expand_complex(lhs - rhs))) == 0)
    # separable weights a(k)b(d) and quartic-form representation + symmetry
    a = sp.symbols(f"a0:{2 * N - 1}", real=True)
    asym = {k: a[abs(k)] for k in range(-(N - 1), N)}       # symmetric delay weight
    lhs2 = 0
    for k in range(-(N - 1), N):
        for d in range(P):
            A = amb_sym(u, N, k, d, P)
            lhs2 += asym[k] * b[d] * A * sp.conjugate(A)

    def quartic(aw, Kw):
        tot = 0
        ub = [sp.conjugate(x) for x in u]
        for k in range(-(N - 1), N):
            for t in range(-(N - 1), N):
                for n in range(N):
                    idx = (n, n - k, n - t, n - k - t)
                    if all(0 <= i < N for i in idx):
                        tot += aw[k] * Kw[t] * u[n] * ub[n - k] * ub[n - t] * u[n - k - t]
        return tot
    q1 = quartic(asym, K)
    report("V4 separable weight = quartic form J_{a,K}",
           sp.simplify(sp.expand(sp.expand_complex(lhs2 - q1))) == 0)
    # symmetry with symbolic real symmetric sequences
    c = sp.symbols(f"c0:{N}", real=True)
    e = sp.symbols(f"e0:{N}", real=True)
    A1 = {k: c[abs(k)] for k in range(-(N - 1), N)}
    K1 = {k: e[abs(k)] for k in range(-(N - 1), N)}
    report("V4 duality J_{a,K} = J_{K,a} (symbolic symmetric a, K)",
           sp.expand(sp.expand_complex(quartic(A1, K1) - quartic(K1, A1))) == 0)


def v5_constants():
    for N in (3, 4):
        U, V, den = cayley_unitary(N)
        ks = range(1, N)
        # E-ISL one-sided zero-Doppler: const = sum_{k=1}^{N-1}(N-k) = N(N-1)/2
        const = sum(N - k for k in ks)
        colsum = Fraction(0)
        sum_r2 = Fraction(0)
        for j in range(N):
            uj = [V[a][j] for a in range(N)]
            for k in ks:
                colsum += gabs2(amb_int(uj, N, k, 0))
        colsum /= Fraction(den) ** 4
        # paper's Parseval: ||F~_{2N} U||_4^4 = sum_j (1/2N)(1 + 2 sum_k |r_j[k]|^2)
        l4 = Fraction(N, 2 * N) + Fraction(2, 2 * N) * colsum
        mu4 = sp.Symbol("mu4")
        ours = const + (mu4 - 2) * sp.Rational(colsum.numerator, colsum.denominator)
        paper = sp.Rational(N * (N - 1), 2) + (mu4 - 2) * N * (
            sp.Rational(l4.numerator, l4.denominator) - sp.Rational(1, 2))
        report(f"V5 zero-Doppler window recovers paper Eq.(1) incl. constants (N={N})",
               sp.expand(ours - paper) == 0 and const == N * (N - 1) // 2)


if __name__ == "__main__":
    v1_moment_identity(3)
    v2_reduction_enum()
    v3_volume(3)
    v4_duality(3, 4)
    v5_constants()
    print("ALL PASS" if OK else "SOME CHECKS FAILED")
    sys.exit(0 if OK else 1)
