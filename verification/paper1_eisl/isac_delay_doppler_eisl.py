# -*- coding: utf-8 -*-
"""
Route R3: 2D delay-Doppler extension of the SOS/EISL framework.

Objects (all indices 0..N-1, delays k in -(N-1)..N-1):
  A_x(k,d) = sum_n x_n conj(x_{n-k}) e^{-j 2 pi d n / P}
  Separable window w(k,d) = a(k) b(d);  Doppler kernel K(t) = sum_d b(d) e^{-j2pi d t/P}
  (continuous-Doppler version: K(t) = int b(nu) e^{-j2pi nu t} dnu).
  Column objective (to MAXIMISE when mu4 < 2):
     J_{a,K}(U) = sum_j sum_{k,t} a(k) K(t) sum_n u_n u*_{n-k} u*_{n-t} u_{n-k-t}
                = sum_j sum_{k,d} a(k) b(d) |A_{u_j}(k,d)|^2 .
  Kernels used:  Gaussian  K_L(t) = exp(-t^2/(2 L^2))   (L=0: K=delta = infinitely
                 wide Doppler window; L=inf: K=1 = zero-Doppler window).
                 Doppler std (in 1/N Doppler bins) = N/(2 pi L).
                 Fejer     K_beta(t) = sinc^2(beta t/N), Doppler triangle half-width
                 beta bins (beta <= N/2).

Stages (argv[1]):  mc | checks | phase | cert | hess | all
Outputs: output/isac_eisl_extensions/R3_*.json / *.md
Fixed seeds throughout.  Controls: (i) MC vs closed form (16-QAM), BPSK control,
(ii) volume identity, (iii) zero-Doppler window vs paper Eq.(1) incl. the
closed-form optimum (2N^2+1)/(6N), (iv) gradient finite-difference check,
(v) optimiser recovers the paper's optimum (2N^2+1)/(6N) at L=inf.
"""
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.linalg import toeplitz, expm
from scipy.optimize import minimize

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "output", "isac_eisl_extensions")
os.makedirs(OUT, exist_ok=True)
SEED = 20261206


# ----------------------------------------------------------------------------- basics
def shift(U, k):
    """out[n] = U[n-k] (zero padded), along axis -2."""
    out = np.zeros_like(U)
    N = U.shape[-2]
    if k >= 0:
        out[..., k:, :] = U[..., :N - k, :]
    else:
        out[..., :N + k, :] = U[..., -k:, :]
    return out


def toep(K):
    """T[n,m] = K(n-m); K indexed by t+N-1."""
    N = (len(K) + 1) // 2
    return toeplitz(K[N - 1:], K[N - 1::-1])


def J_and_grad(U, a, K, grad=True):
    """J_{a,K}(U) summed over columns; Euclidean gradient 2 dJ/dconj(U)."""
    N = U.shape[-2]
    T = toep(K)
    f = 0.0
    G = np.zeros_like(U) if grad else None
    for k in range(-(N - 1), N):
        ak = a[k + N - 1]
        if ak == 0:
            continue
        Sk = shift(U, k)
        g = U * np.conj(Sk)
        h = np.einsum("nm,...mj->...nj", T, g)
        f = f + ak * np.real(np.sum(np.conj(g) * h, axis=(-2, -1)))
        if grad:
            G += ak * (Sk * h + shift(U * np.conj(h), -k))
    if grad:
        return f, 2.0 * G
    return f


def J(U, a, K):
    return J_and_grad(U, a, K, grad=False)


def gauss_K(N, L):
    t = np.arange(-(N - 1), N, dtype=float)
    if L == 0:
        return (t == 0).astype(float)
    if np.isinf(L):
        return np.ones_like(t)
    return np.exp(-t ** 2 / (2.0 * L * L))


def fejer_K(N, beta):
    t = np.arange(-(N - 1), N, dtype=float)
    return np.sinc(beta * t / N) ** 2


def band_a(N, Kd, include0=True):
    k = np.arange(-(N - 1), N)
    a = (np.abs(k) <= Kd).astype(float)
    if not include0:
        a[N - 1] = 0.0
    return a


def J_ofdm_closed(N, a, K):
    """J(F^H) = (1/N) sum_{k,t} a(k)K(t)(N-|k|-|t|)_+ ."""
    ks = np.arange(-(N - 1), N)
    tot = 0.0
    for i, k in enumerate(ks):
        for j, t in enumerate(ks):
            tot += a[i] * K[j] * max(N - abs(k) - abs(t), 0)
    return tot / N


# ----------------------------------------------------------------------------- bases
def dft_h(N):
    n = np.arange(N)
    return np.exp(2j * np.pi * np.outer(n, n) / N) / np.sqrt(N)


def haar(N, rng):
    Z = (rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))) / np.sqrt(2)
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / np.abs(np.diag(R)))


def polar(A):
    W, _, Vh = np.linalg.svd(A)
    return W @ Vh


def afdm(N, c1):
    n = np.arange(N)
    return np.exp(2j * np.pi * (c1 * n[:, None] ** 2 + np.outer(n, n) / N)) / np.sqrt(N)


def otfs_like(N):
    out = {}
    for M1 in range(2, N):
        if N % M1 == 0:
            M2 = N // M1
            out[f"F{M1}^H(x)I{M2}"] = np.kron(dft_h(M1), np.eye(M2))
            out[f"I{M1}(x)F{M2}^H"] = np.kron(np.eye(M1), dft_h(M2))
    return out


def baselines(N, a, K):
    res = {"OFDM": J(dft_h(N), a, K), "SC": J(np.eye(N, dtype=complex), a, K)}
    ot = otfs_like(N)
    if ot:
        vals = {nm: J(U, a, K) for nm, U in ot.items()}
        best = max(vals, key=vals.get)
        res["OTFS_best"] = vals[best]
        res["OTFS_best_name"] = best
    else:
        res["OTFS_best"] = None
        res["OTFS_best_name"] = "none (N prime)"
    res["AFDM_c1=1/2N"] = J(afdm(N, 1.0 / (2 * N)), a, K)
    # c1 in (0, 1/4]: c1 -> c1 + 1/2 multiplies by (-1)^n (linear phase = OFDM orbit
    # at c1 = 1/2) and c1 -> 1/2 - c1 gives the same |A|; so (0,1/4] is the full range.
    c1s = np.arange(1, 4 * N + 1) / (16.0 * N)
    vals = [J(afdm(N, c), a, K) for c in c1s]
    i = int(np.argmax(vals))
    res["AFDM_best"] = vals[i]
    res["AFDM_best_c1"] = float(c1s[i])
    return res


# ----------------------------------------------------------------------------- optimiser
def riem_ascent(U, a, K, iters=3000, tol=1e-9):
    f, G = J_and_grad(U, a, K)
    alpha = 0.05
    hist = []
    for it in range(iters):
        H = U.conj().T @ G
        xi = G - U @ ((H + H.conj().T) / 2)
        gn2 = np.real(np.vdot(xi, xi))
        if gn2 < tol ** 2:
            break
        while True:
            Un = polar(U + alpha * xi)
            fn, Gn = J_and_grad(Un, a, K)
            if fn >= f + 1e-4 * alpha * gn2 or alpha < 1e-12:
                break
            alpha *= 0.5
        if fn < f:
            break
        U, f, G = Un, fn, Gn
        alpha = min(alpha * 1.6, 10.0)
        hist.append(f)
        if it > 200 and it % 100 == 0 and hist[-1] - hist[-101] < 1e-12 * max(1, abs(f)):
            break
    return U, f


def multistart(N, a, K, n_rand=6, seed=SEED, iters=3000):
    rng = np.random.default_rng(seed + 1000 * N)
    starts = []
    F = dft_h(N)
    for _ in range(2):
        Om = rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))
        Om = 0.05 * (Om - Om.conj().T) / 2
        starts.append(("OFDM+eps", F @ expm(Om)))
    Om = rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))
    starts.append(("SC+eps", expm(0.05 * (Om - Om.conj().T) / 2)))
    if N % 2 == 0:
        Om = rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))
        starts.append(("I(x)F2+eps", np.kron(np.eye(N // 2), dft_h(2)) @ expm(0.05 * (Om - Om.conj().T) / 2)))
    for _ in range(n_rand):
        starts.append(("haar", haar(N, rng)))
    best = None
    for name, U0 in starts:
        U, f = riem_ascent(U0, a, K, iters=iters)
        if best is None or f > best[1]:
            best = (U, f, name)
    return best


def describe(U):
    Y = np.abs(U) ** 2
    pr = 1.0 / np.sum(Y ** 2, axis=0)          # participation ratio per column
    return {"max_|u|^2*N": float(Y.max() * U.shape[0]),
            "min_|u|^2*N": float(Y.min() * U.shape[0]),
            "mean_PR": float(pr.mean()), "min_PR": float(pr.min()), "max_PR": float(pr.max())}


# ----------------------------------------------------------------------------- stage: MC + checks
def amb_batch(X, P, wmask):
    """X: (N,S). returns sum_{k,d} w(k,d)|A_x(k,d)|^2 per sample."""
    N, S = X.shape
    tot = np.zeros(S)
    for k in range(-(N - 1), N):
        ns = np.arange(max(0, k), min(N, N + k))
        g = X[ns] * np.conj(X[ns - k])
        E = np.exp(-2j * np.pi * np.outer(np.arange(P), ns) / P)
        A = E @ g
        tot += np.sum(wmask[k + N - 1][:, None] * np.abs(A) ** 2, axis=0)
    return tot


def amb_col(u, P):
    N = len(u)
    out = np.zeros((2 * N - 1, P), dtype=complex)
    for k in range(-(N - 1), N):
        ns = np.arange(max(0, k), min(N, N + k))
        g = u[ns] * np.conj(u[ns - k])
        out[k + N - 1] = np.exp(-2j * np.pi * np.outer(np.arange(P), ns) / P) @ g
    return out


def predicted(U, P, w, mu4, sig2=0.0):
    N = U.shape[0]
    const = 0.0
    for k in range(-(N - 1), N):
        const += np.sum(w[k + N - 1]) * (N - abs(k))
    tr = np.array([np.sum(np.exp(-2j * np.pi * d * np.arange(N) / P)) for d in range(P)])
    const += np.sum(w[N - 1] * np.abs(tr) ** 2)
    col = sum(np.sum(w * np.abs(amb_col(U[:, j], P)) ** 2) for j in range(N))
    extra = 0.0
    if sig2:
        for k in range(-(N - 1), N):
            for d in range(P):
                if w[k + N - 1, d] == 0:
                    continue
                M = np.zeros((N, N), dtype=complex)
                for n in range(max(0, k), min(N, N + k)):
                    M[n - k, n] = np.exp(-2j * np.pi * d * n / P)
                B = U.conj().T @ M @ U
                extra += w[k + N - 1, d] * np.real(np.sum(B * np.conj(B.T)) - np.sum(np.abs(np.diag(B)) ** 2))
    return const + (mu4 - 2) * col + sig2 * extra, const, col


def stage_mc():
    rng = np.random.default_rng(SEED)
    out = []
    for (N, P) in [(6, 8), (6, 6), (5, 16)]:
        U = haar(N, rng)
        w = rng.uniform(0, 1, size=(2 * N - 1, P)) * (rng.uniform(size=(2 * N - 1, P)) < 0.6)
        lv = np.array([-3, -1, 1, 3]) / np.sqrt(10)
        for cname in ["16QAM", "BPSK"]:
            S_total, chunk = 1_000_000, 20_000
            vals = []
            for _ in range(S_total // chunk):
                if cname == "16QAM":
                    s = rng.choice(lv, (N, chunk)) + 1j * rng.choice(lv, (N, chunk))
                    mu4, sig2 = 1.32, 0.0
                else:
                    s = rng.choice([-1.0, 1.0], (N, chunk)).astype(complex)
                    mu4, sig2 = 1.0, 1.0
                vals.append(amb_batch(U @ s, P, w))
            v = np.concatenate(vals)
            mean, se = v.mean(), v.std(ddof=1) / np.sqrt(len(v))
            pred0, const, col = predicted(U, P, w, mu4, 0.0)
            rec = {"N": N, "P": P, "const": cname, "mu4": mu4, "MC_mean": mean, "MC_se": se,
                   "pred_circular": pred0, "z_circular": (mean - pred0) / se}
            if sig2:
                pred1, _, _ = predicted(U, P, w, mu4, sig2)
                rec.update({"pred_with_sig": pred1, "z_with_sig": (mean - pred1) / se})
            out.append(rec)
            print(rec)
    json.dump(out, open(os.path.join(OUT, "R3_mc.json"), "w"), indent=1, default=float)


def stage_checks():
    rng = np.random.default_rng(SEED + 1)
    res = {}
    # volume identity
    vol = []
    for N in (4, 7):
        u = rng.standard_normal(N) + 1j * rng.standard_normal(N)
        for P in (N - 1, N, 2 * N, 3 * N + 1):
            s = np.sum(np.abs(amb_col(u, P)) ** 2)
            vol.append({"N": N, "P": P, "sum|A|^2": s, "P||u||^4": P * np.linalg.norm(u) ** 4})
    res["volume"] = vol
    # zero-Doppler 1D constants vs paper Eq.(1)
    zd = []
    for N in (4, 6, 9):
        U = haar(N, rng)
        a = band_a(N, N - 1, include0=False) * (np.arange(-(N - 1), N) > 0)  # one-sided k=1..N-1
        col = J(U, a, np.ones(2 * N - 1))
        FU = np.fft.fft(np.vstack([U, np.zeros((N, N))]), axis=0) / np.sqrt(2 * N)
        l4 = np.sum(np.abs(FU) ** 4)
        mu4 = 1.32
        ours = N * (N - 1) / 2 + (mu4 - 2) * col
        paper = N * (N - 1) / 2 + (mu4 - 2) * N * (l4 - 0.5)
        zd.append({"N": N, "ours": ours, "paper_eq1": paper})
    res["zero_doppler_vs_paper"] = zd
    # gradient check
    N = 5
    U = haar(N, rng)
    a = rng.uniform(size=2 * N - 1); a = (a + a[::-1]) / 2
    K = gauss_K(N, 1.3)
    f, G = J_and_grad(U, a, K)
    D = rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))
    h = 1e-6
    fd = (J(U + h * D, a, K) - J(U - h * D, a, K)) / (2 * h)
    res["grad_check"] = {"fd": fd, "analytic": float(np.real(np.vdot(G, D)))}
    # duality J_{a,K} = J_{K,a}
    res["duality"] = {"J_aK": J(U, a, K), "J_Ka": J(U, K, a)}
    # all-delay identity with a discrete Doppler grid
    P = 9
    b = rng.uniform(size=P)
    Kd = np.array([np.sum(b * np.exp(-2j * np.pi * np.arange(P) * t / P)) for t in range(-(N - 1), N)])
    lhs = sum(np.sum(b[None, :] * np.abs(amb_col(U[:, j], P)) ** 2) for j in range(N))
    res["all_delay_identity"] = {"lhs_2D": lhs, "rhs_lagweighted": J(U, np.ones(2 * N - 1), Kd)}
    # closed form for OFDM
    res["ofdm_closed"] = {"J": J(dft_h(N), a, K), "closed": J_ofdm_closed(N, a, K)}
    # optimiser control: zero Doppler full band two-sided incl k=0 -> N*(2N^2+1)/(3N) * ... :
    # J = sum_j sum_k |r_j(k)|^2 = sum_j 2N||F~u_j||^4 => max = 2N (2N^2+1)/(6N) = (2N^2+1)/3
    ctl = []
    for N in (4, 6, 8):
        U, f, nm = multistart(N, np.ones(2 * N - 1), np.ones(2 * N - 1), n_rand=4)
        ctl.append({"N": N, "opt": f, "closed_(2N^2+1)/3": (2 * N * N + 1) / 3, "start": nm})
    res["optimizer_control"] = ctl
    for kk, vv in res.items():
        print(kk, vv)
    json.dump(res, open(os.path.join(OUT, "R3_checks.json"), "w"), indent=1,
              default=lambda o: float(np.real(o)))


# ----------------------------------------------------------------------------- stage: phase diagram
LGRID = [0.0, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0, 5.0, 10.0, np.inf]


def families(N):
    fam = []
    for L in LGRID:
        fam.append(("ALLdelay_gauss", L, np.ones(2 * N - 1), gauss_K(N, L)))
        fam.append(("band1_gauss", L, band_a(N, 1), gauss_K(N, L)))
        fam.append(("band2_gauss", L, band_a(N, 2), gauss_K(N, L)))
    for beta in [0.5, 1.0, 2.0, 3.0, N / 2]:
        fam.append(("ALLdelay_fejer", beta, np.ones(2 * N - 1), fejer_K(N, beta)))
        fam.append(("band1_fejer", beta, band_a(N, 1), fejer_K(N, beta)))
    for Kd in range(1, N):
        fam.append(("zeroDoppler_band_k1..Kd", Kd, band_a(N, Kd, include0=False), np.ones(2 * N - 1)))
    return fam


def run_one(args):
    N, fname, width, a, K = args
    t0 = time.time()
    U, f, nm = multistart(N, a, K)
    base = baselines(N, a, K)
    rec = {"N": N, "family": fname, "width": float(width), "maxJ": float(f), "best_start": nm,
           "J_OFDM": float(base["OFDM"]), "J_OFDM_closed": J_ofdm_closed(N, a, K),
           "J_SC": float(base["SC"]),
           "J_OTFS_best": None if base["OTFS_best"] is None else float(base["OTFS_best"]),
           "OTFS_best_name": base["OTFS_best_name"],
           "J_AFDM_1/2N": float(base["AFDM_c1=1/2N"]), "J_AFDM_best": float(base["AFDM_best"]),
           "AFDM_best_c1": base["AFDM_best_c1"],
           "rel_gap_opt_vs_OFDM": float((f - base["OFDM"]) / abs(base["OFDM"])),
           "opt_descr": describe(U), "secs": time.time() - t0}
    np.save(os.path.join(OUT, "R3_opt", f"U_{fname}_N{N}_w{width:g}.npy"), U)
    return rec


def stage_phase(Ns=range(4, 13), procs=8):
    os.makedirs(os.path.join(OUT, "R3_opt"), exist_ok=True)
    jobs = []
    for N in Ns:
        for (fname, width, a, K) in families(N):
            jobs.append((N, fname, width, a, K))
    jobs.sort(key=lambda j: -j[0])
    with Pool(procs) as pool:
        recs = pool.map(run_one, jobs, chunksize=1)
    recs.sort(key=lambda r: (r["family"], r["N"], r["width"]))
    json.dump(recs, open(os.path.join(OUT, "R3_phase.json"), "w"), indent=1)
    print("phase records:", len(recs))


# ----------------------------------------------------------------------------- critical width (bisection)
def ofdm_optimal(N, a, K, thr=1e-7):
    U, f, nm = multistart(N, a, K, n_rand=6)
    j0 = J(dft_h(N), a, K)
    return (f - j0) / abs(j0) <= thr, f, j0


def bisect_one(args):
    N, fname, Kd = args
    a = band_a(N, Kd)
    lo, hi = 0.0, None   # lo: OFDM not optimal (L=0), hi: OFDM optimal
    for L in [0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0, 5.0, 10.0, 30.0]:
        ok, _, _ = ofdm_optimal(N, a, gauss_K(N, L))
        if ok:
            hi = L
            break
        lo = L
    if hi is None:
        return {"N": N, "family": fname, "Lstar": None, "note": "OFDM not optimal up to L=30"}
    for _ in range(7):
        mid = 0.5 * (lo + hi)
        ok, _, _ = ofdm_optimal(N, a, gauss_K(N, mid))
        if ok:
            hi = mid
        else:
            lo = mid
    return {"N": N, "family": fname, "L_lo": lo, "L_hi": hi, "Lstar": 0.5 * (lo + hi),
            "doppler_std_bins_at_Lstar": N / (2 * np.pi * 0.5 * (lo + hi))}


def stage_bisect(Ns=range(4, 13), procs=8):
    jobs = [(N, f"band{Kd}_gauss", Kd) for N in Ns for Kd in (1, 2)]
    with Pool(procs) as pool:
        recs = pool.map(bisect_one, jobs, chunksize=1)
    json.dump(recs, open(os.path.join(OUT, "R3_bisect.json"), "w"), indent=1)
    for r in recs:
        print(r)


# ----------------------------------------------------------------------------- Hessian at OFDM
def hessian_ofdm(N, a, K, h=1e-4):
    """Second-difference Hessian of f(polar(F(I+Omega))) over skew-Hermitian Omega
    (exact Riemannian Hessian at a critical point; any retraction works there)."""
    F = dft_h(N)
    basis = []
    for i in range(N):
        E = np.zeros((N, N), dtype=complex); E[i, i] = 1j; basis.append(E)
    for i in range(N):
        for j in range(i + 1, N):
            E = np.zeros((N, N), dtype=complex); E[i, j] = 1; E[j, i] = -1; basis.append(E / np.sqrt(2))
            E = np.zeros((N, N), dtype=complex); E[i, j] = 1j; E[j, i] = 1j; basis.append(E / np.sqrt(2))
    B = np.array(basis)
    D = len(B)

    def fb(Oms):
        Us = np.array([polar(F @ (np.eye(N) + O)) for O in Oms])  # polar(F(I+O)) ~ F expm(O)
        return J(Us, a, K)
    f0 = J(F, a, K)
    H = np.zeros((D, D))
    plus = fb(h * B); minus = fb(-h * B)
    for i in range(D):
        H[i, i] = (plus[i] - 2 * f0 + minus[i]) / h ** 2
    for i in range(D):
        js = np.arange(i + 1, D)
        if len(js) == 0:
            continue
        pp = fb(h * (B[i] + B[js])); pm = fb(h * (B[i] - B[js]))
        mp = fb(h * (-B[i] + B[js])); mm = fb(-h * (B[i] + B[js]))
        H[i, js] = (pp - pm - mp + mm) / (4 * h * h)
        H[js, i] = H[i, js]
    ev = np.linalg.eigvalsh(H)
    return ev


def hess_one(args):
    N, fname, width, a, K = args
    ev = hessian_ofdm(N, a, K)
    tol = 1e-4 * max(1.0, np.max(np.abs(ev)))
    return {"N": N, "family": fname, "width": float(width), "lam_max": float(ev[-1]),
            "n_pos": int(np.sum(ev > tol)), "n_zero": int(np.sum(np.abs(ev) <= tol)),
            "lam_top3": [float(x) for x in ev[-3:]]}


def stage_hess(Ns=range(4, 13), procs=8):
    jobs = []
    for N in Ns:
        for L in [0.5, 1.0, 1.5, 2.0, 3.0, 5.0, np.inf]:
            jobs.append((N, "band1_gauss", L, band_a(N, 1), gauss_K(N, L)))
            jobs.append((N, "ALLdelay_gauss", L, np.ones(2 * N - 1), gauss_K(N, L)))
        for Kd in (1, 2, 3):
            if Kd < N:
                jobs.append((N, "zeroDoppler_band_k1..Kd", Kd, band_a(N, Kd, include0=False), np.ones(2 * N - 1)))
    with Pool(procs) as pool:
        recs = pool.map(hess_one, jobs, chunksize=1)
    json.dump(recs, open(os.path.join(OUT, "R3_hess.json"), "w"), indent=1)
    for r in recs:
        print(r)


# ----------------------------------------------------------------------------- certificates
def q_coeffs(N, a, K):
    """Coefficients of q(x)=sum_{k,t} a(k)K(t) sum_n x_n x_{n-k} x_{n-t} x_{n-k-t} (real x)."""
    C = {}
    for k in range(-(N - 1), N):
        for t in range(-(N - 1), N):
            c = a[k + N - 1] * K[t + N - 1]
            if c == 0:
                continue
            for n in range(N):
                idx = (n, n - k, n - t, n - k - t)
                if min(idx) >= 0 and max(idx) < N:
                    key = tuple(sorted(idx))
                    C[key] = C.get(key, 0.0) + c
    return C


def cert_d(N, a, K):
    one = np.ones((N, 1))
    q1, g = J_and_grad(one.astype(complex), a, K)
    g = np.real(g[:, 0])
    return (g - 2 * q1 / N) / (2 * N), float(q1)


def P_val(x, d, a, K):
    x = np.asarray(x, float)
    return float(np.sum(x ** 2) * np.sum(d * x ** 2) - J(x[:, None].astype(complex), a, K))


def copos_min(N, d, a, K, n_starts=60, seed=SEED):
    rng = np.random.default_rng(seed + N)

    def obj(x):
        nx = np.sum(x ** 2)
        return P_val(x, d, a, K) / max(nx, 1e-30) ** 2
    best = (np.inf, None)
    for s in range(n_starts):
        x0 = rng.uniform(0, 1, N) ** (1 + 3 * rng.uniform())
        if s % 3 == 0:
            x0 = np.zeros(N); x0[rng.choice(N, rng.integers(1, N + 1), replace=False)] = 1
            x0 += 1e-3
        r = minimize(obj, x0, method="L-BFGS-B", bounds=[(0, None)] * N)
        if r.fun < best[0]:
            best = (r.fun, r.x / np.linalg.norm(r.x))
    return best


def sos_sdp(N, d, a, K):
    import cvxpy as cp
    pairs = [(i, j) for i in range(N) for j in range(i, N)]
    M = len(pairs)
    Cq = q_coeffs(N, a, K)
    coef = {}
    for i in range(N):
        for m in range(N):
            key = tuple(sorted((i, i, m, m)))
            coef[key] = coef.get(key, 0.0) + d[m]
    for key, c in Cq.items():
        coef[key] = coef.get(key, 0.0) - c
    monos = {}
    rows, cols = [], []
    for p, (i, j) in enumerate(pairs):
        for q, (k, l) in enumerate(pairs):
            key = tuple(sorted((i, j, k, l)))
            if key not in monos:
                monos[key] = len(monos)
            rows.append(monos[key]); cols.append(p * M + q)
    import scipy.sparse as sps
    A = sps.csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(monos), M * M))
    c = np.zeros(len(monos))
    for key, v in coef.items():
        c[monos[key]] = v
    v1 = np.ones(M)
    v2 = np.array([(-1.0) ** (i + j) for (i, j) in pairs])
    V = np.linalg.qr(np.stack([v1, v2], 1))[0]
    Pi = np.eye(M) - V @ V.T
    Q = cp.Variable((M, M), symmetric=True)
    t = cp.Variable()
    cons = [A @ cp.vec(Q, order="C") == c, Q - t * Pi >> 0]
    prob = cp.Problem(cp.Maximize(t), cons + [t <= 1.0])
    try:
        prob.solve(solver="CLARABEL")
    except Exception:
        prob.solve(solver="SCS", eps=1e-9, max_iters=200000)
    return prob.status, (None if t.value is None else float(t.value))


def cert_one(args):
    N, fname, width, a, K, do_sdp = args
    d, q1 = cert_d(N, a, K)
    mn, xm = copos_min(N, d, a, K)
    rec = {"N": N, "family": fname, "width": float(width), "sum_d": float(d.sum()),
           "N*q(1/sqrtN)=q(1)/N": q1 / N, "d_min": float(d.min()),
           "copos_min": float(mn), "argmin": [round(float(v), 4) for v in xm]}
    if do_sdp:
        st, tv = sos_sdp(N, d, a, K)
        rec.update({"sdp_status": st, "sdp_t": tv})
    return rec


def stage_cert(Ns=range(3, 13), procs=8):
    jobs = []
    for N in Ns:
        sdp = N <= 10
        for L in [0.5, 1.0, 1.5, 2.0, 3.0, 5.0, np.inf]:
            jobs.append((N, "ALLdelay_gauss", L, np.ones(2 * N - 1), gauss_K(N, L), sdp))
            jobs.append((N, "band1_gauss", L, band_a(N, 1), gauss_K(N, L), sdp))
            jobs.append((N, "band2_gauss", L, band_a(N, 2), gauss_K(N, L), sdp))
        for beta in [0.5, 1.0, 2.0, N / 2]:
            jobs.append((N, "ALLdelay_fejer", beta, np.ones(2 * N - 1), fejer_K(N, beta), sdp))
        for Kd in range(1, N):
            jobs.append((N, "zeroDoppler_band_k1..Kd", Kd, band_a(N, Kd, include0=False), np.ones(2 * N - 1), sdp))
    with Pool(procs) as pool:
        recs = pool.map(cert_one, jobs, chunksize=1)
    json.dump(recs, open(os.path.join(OUT, "R3_cert.json"), "w"), indent=1)
    for r in recs:
        print(r)


def sinkhorn(Mpos, it=300):
    Y = Mpos.copy()
    for _ in range(it):
        Y /= Y.sum(axis=1, keepdims=True)
        Y /= Y.sum(axis=0, keepdims=True)
    return Y


def relax_one(args):
    """Doubly-stochastic relaxation  max sum_j q(sqrt(Y[:,j]))  over doubly-stochastic Y
    (Sinkhorn parametrisation, numeric L-BFGS, multi-start).  Compared to flat q(1)/N."""
    N, fname, width, a, K = args
    rng = np.random.default_rng(SEED + 7 * N)
    Ka = K.astype(complex)

    def val(z):
        Y = sinkhorn(np.exp(np.clip(z.reshape(N, N), -30, 30)))
        X = np.sqrt(Y).astype(complex)
        return -float(J(X, a, Ka))
    best = -np.inf
    flat = cert_d(N, a, K)[1] / N
    for s in range(8):
        z0 = rng.standard_normal(N * N) * (0.3 if s < 2 else 3.0)
        if s == 2:  # near identity
            z0 = (8 * np.eye(N) + 0.1 * rng.standard_normal((N, N))).ravel()
        r = minimize(val, z0, method="L-BFGS-B", options={"maxiter": 400})
        best = max(best, -r.fun)
    return {"N": N, "family": fname, "width": float(width), "relax_max": best, "flat": flat,
            "rel_gap": (best - flat) / flat}


def stage_relax(Ns=range(4, 9), procs=8):
    jobs = []
    for N in Ns:
        for L in [0.5, 1.0, 1.5, 2.0, 3.0, 5.0, np.inf]:
            jobs.append((N, "ALLdelay_gauss", L, np.ones(2 * N - 1), gauss_K(N, L)))
            jobs.append((N, "band1_gauss", L, band_a(N, 1), gauss_K(N, L)))
            jobs.append((N, "band2_gauss", L, band_a(N, 2), gauss_K(N, L)))
        for Kd in range(1, N):
            jobs.append((N, "zeroDoppler_band_k1..Kd", Kd, band_a(N, Kd, include0=False), np.ones(2 * N - 1)))
    with Pool(procs) as pool:
        recs = pool.map(relax_one, jobs, chunksize=1)
    json.dump(recs, open(os.path.join(OUT, "R3_relax.json"), "w"), indent=1)
    for r in recs:
        print(r)


if __name__ == "__main__":
    stage = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    if stage in ("relax", "all"):
        stage_relax()
    if stage in ("mc", "all"):
        stage_mc()
    if stage in ("checks", "all"):
        stage_checks()
    if stage in ("phase", "all"):
        stage_phase()
    if stage in ("bisect", "all"):
        stage_bisect()
    if stage in ("hess", "all"):
        stage_hess()
    if stage in ("cert", "all"):
        stage_cert()
    print("done in %.1f s" % (time.time() - t0))
