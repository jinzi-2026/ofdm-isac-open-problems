"""
Route R4 -- benign landscape of f(U) = ||F~_{M,N} U||_4^4 on U(N)  (M = 2N: CP-free OFDM).

Parts (all with fixed seeds):
  A  Riemannian Hessian spectrum at U* = F_N^H, N = 2..16, cross-checked against the
     closed-form multiset (see verification/verify_ofdm_hessian_closed_form.py and
     pharos/projects/isac_eisl_extensions/submissions/R4_benign_landscape.md).
     Known closed-form reference: f(U*) = (2N^2+1)/(6N)  (Theorem 1 of the paper).
  B  Polar-MM linearisation at U*: numerical spectral radius on the normal space vs the
     analytic bound  rho <= 1 - 2(3N-2)/(3N^2 + [N odd]).
  C  Critical-point census for M = 2N, N = 2..10: Riemannian Newton (pseudo-inverse) from
     Haar-random starts (finds saddles / minima / maxima), plus Polar-MM and gradient
     descent starts; classification by Hessian inertia.
  D  Contrast N < M < 2N-1: local-maximum census by Polar-MM + Newton polish.

Usage:  D:\\miniconda3\\python.exe experiments\\isac_benign_landscape.py [A] [B] [C] [D] [--quick]
"""
import sys
import time
import json
import numpy as np
from scipy.linalg import expm, qr, logm

# ----------------------------------------------------------------------------- basics


def F_trim(M, N):
    k = np.arange(M)[:, None]
    n = np.arange(N)[None, :]
    return np.exp(-2j * np.pi * k * n / M) / np.sqrt(M)


def F_H(N):
    n = np.arange(N)[:, None]
    k = np.arange(N)[None, :]
    return np.exp(2j * np.pi * n * k / N) / np.sqrt(N)


def rand_unitary(N, rng):
    X = rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))
    Q, R = qr(X)
    return Q @ np.diag(np.diag(R) / np.abs(np.diag(R)))


_BASIS = {}


def skew_basis(N):
    """Frobenius-orthonormal real basis of the skew-Hermitian matrices (dim N^2)."""
    if N in _BASIS:
        return _BASIS[N]
    B = []
    for i in range(N):
        E = np.zeros((N, N), complex)
        E[i, i] = 1j
        B.append(E)
    for i in range(N):
        for j in range(i + 1, N):
            E = np.zeros((N, N), complex)
            E[i, j], E[j, i] = 1 / np.sqrt(2), -1 / np.sqrt(2)
            B.append(E)
            E = np.zeros((N, N), complex)
            E[i, j], E[j, i] = 1j / np.sqrt(2), 1j / np.sqrt(2)
            B.append(E)
    B = np.array(B)
    EE = np.einsum('aij,bjk->abik', B, B)
    _BASIS[N] = (B, EE)
    return _BASIS[N]


def f_val(Z, U):
    return float(np.sum(np.abs(Z @ U) ** 4))


def grad_hess(Z, U, need_hess=True):
    """Riemannian gradient / Hessian of f on U(N) w.r.t. the bi-invariant metric, in the
    coordinates  U exp(sum_a w_a E_a).  Curves t -> U exp(t Omega) are geodesics, so
    Hess f[U Omega, U Omega] = d^2/dt^2 f(U exp(t Omega)) |_{t=0}  (exact formula below)."""
    N = U.shape[0]
    B, EE = skew_basis(N)
    A = Z @ U
    A3 = A * np.abs(A) ** 2
    T = A3.conj().T @ A                       # = S^H, S = U^H Z^H (ZU)^{o3}
    g = 4.0 * np.real(np.einsum('ji,aij->a', T, B))
    if not need_hess:
        return g, None
    Bs = np.einsum('mn,anj->amj', A, B).reshape(len(B), -1)
    a = A.reshape(-1)
    R = np.real(a.conj()[None, :] * Bs)
    H = 8 * R @ R.T + 4 * np.real((Bs.conj() * (np.abs(a) ** 2)[None, :]) @ Bs.T)
    tr = np.einsum('ki,abik->ab', T, EE)
    H += 2 * np.real(tr + tr.T)
    return g, H


def to_mat(w, N):
    B, _ = skew_basis(N)
    return np.einsum('a,aij->ij', w, B)


def polar(G):
    u, _, vh = np.linalg.svd(G)
    return u @ vh


def polar_mm(Z, U, iters=3000, tol=1e-15):
    prev = f_val(Z, U)
    for _ in range(iters):
        A = Z @ U
        U = polar(Z.conj().T @ (A * np.abs(A) ** 2))
        cur = f_val(Z, U)
        if cur - prev < tol:
            break
        prev = cur
    return U


def newton_critical(Z, U, iters=80, tol=1e-11):
    """Riemannian Newton on grad f = 0 with pseudo-inverse (handles Morse-Bott orbits) and
    backtracking on ||grad||.  Converges to critical points of ANY index."""
    N = U.shape[0]
    g, H = grad_hess(Z, U)
    gn = np.linalg.norm(g)
    for _ in range(iters):
        if gn < tol:
            break
        w = -np.linalg.lstsq(H, g, rcond=1e-9)[0]
        t = 1.0
        while t > 1e-4:
            Un = U @ expm(t * to_mat(w, N))
            gn_new = np.linalg.norm(grad_hess(Z, Un, need_hess=False)[0])
            if gn_new < gn * (1 - 1e-4 * t) or gn_new < tol:
                break
            t *= 0.5
        if t <= 1e-4:
            # fall back: small gradient-norm descent step  (d/dw ||g||^2 = 2 H g)
            w = -H @ g
            w *= 0.1 / max(np.linalg.norm(w), 1e-30)
            Un = U @ expm(to_mat(w, N))
        U = Un
        g, H = grad_hess(Z, U)
        gn = np.linalg.norm(g)
    return U, gn


def classify(Z, U, ztol=1e-6):
    g, H = grad_hess(Z, U)
    ev = np.linalg.eigvalsh(H)
    scale = max(1.0, np.max(np.abs(ev)))
    npos = int(np.sum(ev > ztol * scale))
    nneg = int(np.sum(ev < -ztol * scale))
    nzero = len(ev) - npos - nneg
    return dict(f=f_val(Z, U), gnorm=float(np.linalg.norm(g)), npos=npos, nneg=nneg,
                nzero=nzero, maxeig=float(ev[-1]), ev=ev)


# ----------------------------------------------------------------------------- closed form


def closed_form_spectrum(N):
    """Conjectured (exactly verified for N<=24) spectrum of N^2 * Hess f(F_N^H), as a sorted
    list of integers (all <= 0).  See R4_benign_landscape.md, Theorem R4.2."""
    out = [0] * (N + 1) + [-N * N] * (N - 1)
    for q in range(1, N - 1):
        out += [-q * (3 * N - 2 * q)] * 2
    for q in range(0, N - 1):
        mult = 1 if q == 0 else 2
        lmax = N - 1 - q
        for l in range(lmax, 1, -2):
            val = (3 * N * N - q * q + 1 - l * l)
            assert val % 2 == 0
            m = (1 if l == 2 else 2) * mult
            out += [-(val // 2)] * m
    assert len(out) == N * N, (N, len(out))
    return sorted(out)


# ----------------------------------------------------------------------------- parts


def part_A(Nmax=16):
    print("=== PART A: Hessian spectrum at F_N^H vs closed form ===")
    res = {}
    for N in range(2, Nmax + 1):
        Z = F_trim(2 * N, N)
        U = F_H(N)
        fv = f_val(Z, U)
        assert abs(fv - (2 * N * N + 1) / (6 * N)) < 1e-12   # cross-check with Theorem 1
        g, H = grad_hess(Z, U)
        ev = np.sort(np.linalg.eigvalsh(H)) * N * N
        cf = np.array(closed_form_spectrum(N), float)
        err = float(np.max(np.abs(ev - cf)))
        gap = -sorted(set(np.round(ev, 6)) - {0.0})[-1] / N**2
        print(f"N={N:2d} f*={fv:.10f} |grad|={np.linalg.norm(g):.1e} nullity={int(np.sum(np.abs(ev) < 1e-6))} "
              f"(N+1={N+1}) gap={gap:.8f} (3N-2)/N^2={(3*N-2)/N**2:.8f} max|ev-closed|={err:.2e}")
        assert err < 1e-7
        res[N] = dict(gap=gap, err=err)
    return res


def polar_mm_jacobian_rate(N):
    Z = F_trim(2 * N, N)
    U = F_H(N)
    B, _ = skew_basis(N)
    d = len(B)
    J = np.zeros((d, d))
    eps = 1e-6
    step = lambda V: polar(Z.conj().T @ ((Z @ V) * np.abs(Z @ V) ** 2))
    for a in range(d):
        Xp = logm(U.conj().T @ step(U @ expm(eps * B[a])))
        Xm = logm(U.conj().T @ step(U @ expm(-eps * B[a])))
        X = (Xp - Xm) / (2 * eps)
        J[:, a] = np.real(np.einsum('bij,ij->b', B.conj(), X))
    ev = np.sort(np.abs(np.linalg.eigvals(J)))[::-1]
    return ev[N + 1], ev[:N + 1]


def part_B(Nmax=12):
    print("\n=== PART B: Polar-MM local linear rate at the OFDM orbit ===")
    out = {}
    for N in range(2, Nmax + 1):
        rho, top = polar_mm_jacobian_rate(N)
        smax = (3 * N * N + (N % 2)) / (8 * N * N)
        smin = (N + 1) / (4 * N)
        mu = (3 * N - 2) / N**2
        L = -min(closed_form_spectrum(N)) / N**2
        bound = max(1 - mu / (4 * smax), abs(1 - L / (4 * smin)))
        gd = (L - mu) / (L + mu)
        print(f"N={N:2d} rho_MM={rho:.8f}  bound={bound:.8f}  (orbit eigs ~1: {np.allclose(top, 1, atol=1e-5)})"
              f"  RGA(opt step) rate={(gd):.8f}")
        assert rho <= bound + 1e-8
        out[N] = dict(rho=float(rho), bound=float(bound), rga=float(gd))
    return out


def census(N, M, n_newton, n_mm, rng, verbose=True):
    Z = F_trim(M, N)
    pts = []
    t0 = time.time()
    nfail = 0
    for _ in range(n_newton):
        U, gn = newton_critical(Z, rand_unitary(N, rng))
        if gn < 1e-9:
            pts.append(("newton", classify(Z, U)))
        else:
            nfail += 1
    for _ in range(n_mm):
        U = polar_mm(Z, rand_unitary(N, rng))
        U, gn = newton_critical(Z, U, iters=30)
        if gn < 1e-9:
            pts.append(("polarMM", classify(Z, U)))
        else:
            nfail += 1
    # group by (rounded value, inertia)
    groups = {}
    for src, c in pts:
        key = (round(c["f"], 7), c["npos"], c["nzero"])
        gdict = groups.setdefault(key, dict(count=0, src=set(), maxeig=c["maxeig"]))
        gdict["count"] += 1
        gdict["src"].add(src)
    return groups, nfail, time.time() - t0


def summarise(N, M, groups, nfail, dt, sym_null):
    fstar = (2 * N * N + 1) / (6 * N) if M == 2 * N else None
    best = max(k[0] for k in groups)
    print(f"--- N={N} M={M}  (failed={nfail}, {dt:.1f}s)  best f found={best:.8f}"
          + (f"  f*={fstar:.8f}" if fstar else ""))
    n_spurious_max = 0
    rows = []
    for key in sorted(groups, reverse=True):
        fv, npos, nz = key
        gi = groups[key]
        kind = "LOCAL MAX" if npos == 0 else ("local min" if npos == N * N - nz else f"saddle(index+={npos})")
        degenerate = nz > sym_null
        is_global = abs(fv - best) < 1e-6
        if npos == 0 and not is_global:
            n_spurious_max += 1
        rows.append(dict(f=fv, npos=npos, nzero=nz, count=gi["count"], kind=kind, src=sorted(gi["src"]),
                         degenerate=bool(degenerate), maxeig=gi["maxeig"]))
        print(f"   f={fv:.7f}  #pos={npos:3d}  #zero={nz:3d}{' (DEGENERATE)' if degenerate else ''}  "
              f"count={gi['count']:4d}  {kind}  via {sorted(gi['src'])}")
    return n_spurious_max, rows


def part_C(quick=False):
    print("\n=== PART C: critical-point census, M = 2N ===")
    rng = np.random.default_rng(20261206)
    plan = {2: (1000, 200), 3: (1000, 200), 4: (1000, 200), 5: (1000, 200), 6: (600, 150),
            7: (400, 100), 8: (300, 100), 9: (200, 60), 10: (150, 50)}
    if quick:
        plan = {N: (max(20, a // 20), max(10, b // 20)) for N, (a, b) in plan.items() if N <= 6}
    out = {}
    for N, (nn, nm) in plan.items():
        groups, nfail, dt = census(N, 2 * N, nn, nm, rng)
        nsp, rows = summarise(N, 2 * N, groups, nfail, dt, sym_null=N + 1)
        print(f"   ==> spurious local maxima: {nsp}")
        out[N] = dict(spurious=nsp, rows=rows, starts=nn + nm, failed=nfail)
    return out


def part_D(quick=False):
    print("\n=== PART D: contrast N < M < 2N-1 (local-maximum census) ===")
    rng = np.random.default_rng(4242)
    cases = [(3, 4, 300), (4, 5, 300), (4, 6, 300), (5, 6, 200), (5, 7, 200), (5, 8, 200), (6, 8, 120), (6, 10, 120)]
    if quick:
        cases = [(a, b, 30) for a, b, _ in cases[:4]]
    out = {}
    for N, M, n in cases:
        groups, nfail, dt = census(N, M, 0, n, rng)
        Z = F_trim(M, N)
        fofdm = f_val(Z, F_H(N))
        nsp, rows = summarise(N, M, groups, nfail, dt, sym_null=N)
        print(f"   OFDM value={fofdm:.7f};  ==> distinct non-best local maxima: {nsp}")
        out[f"{N},{M}"] = dict(spurious=nsp, rows=rows, f_ofdm=fofdm)
    return out


if __name__ == "__main__":
    args = sys.argv[1:]
    quick = "--quick" in args
    parts = [a for a in args if a in "ABCD" and len(a) == 1] or list("ABCD")
    results = {}
    if "A" in parts:
        results["A"] = part_A(12 if quick else 16)
    if "B" in parts:
        results["B"] = part_B(8 if quick else 12)
    if "C" in parts:
        results["C"] = part_C(quick)
    if "D" in parts:
        results["D"] = part_D(quick)
    if not quick:
        with open("experiments/isac_benign_landscape_results_" + "".join(parts) + ".json", "w") as fh:
            json.dump(results, fh, indent=1, default=lambda o: o.tolist() if hasattr(o, "tolist") else str(o))
