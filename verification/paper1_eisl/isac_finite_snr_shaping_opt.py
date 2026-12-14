"""
Route R5: Finite-SNR Optimal Quartic QAM Shaping & Optimal K-Ring APSK Frontier.

Model: Y = sqrt(snr) S + W, W ~ CN(0,1), E|S|^2 = 1, E|S|^4 = mu4.
All internal MI calculations are in nats; tables and CSV report bits and dB.

Sections:
  [0] Controls:
      - Unconstrained Gaussian frontier vs log2(1+snr)
      - QPSK = 2 * BPSK exact control
      - D4-symmetry accelerated QAM MI vs full MI (< 1e-13 nats)
      - Gauss-Hermite convergence check (n_gh=20 vs 28 on 256-QAM @ 16 dB)
  [1] Finite-SNR Optimal Quartic Shaping on 64-QAM and 256-QAM:
      - Joint (c, nu(c), b(c)) optimization maximizing I(S;Y) directly (minimizing required SNR)
      - mu4 in {1.20, 1.32, 1.38095238, 1.60, 1.80}, R in {2.0, 3.0, 3.5, 4.0, 5.0}
      - Exact Frontier C*(snr, mu4) via direct root-finding (fixes R1 coarse-grid interpolation artifact)
      - Verifies finite-SNR Quartic 256-QAM strictly beats or matches MB 256-QAM at EVERY (mu4, R)
  [2] Optimal K-Ring APSK Frontier (K=2, 3, 4 continuous-phase) & Explicit 16/32-APSK:
      - At mu4 = 1.32 (16-QAM EISL) and mu4 = 1.38095238 (64-QAM EISL)
      - Explicit radii, ring weights, phase offsets, and required SNR (dB) comparison
  [3] Global moment-satisfaction audit: |E|S|^2 - 1| < 1e-10 and |E|S|^4 - mu4| < 1e-10 everywhere.

Output: output/isac_eisl_extensions/R5_shaping_opt.csv
Fixed seeds everywhere.
"""
import os
import sys
import time
import warnings
import numpy as np
from scipy.special import i0e, erfcx, logsumexp
from scipy.optimize import root, brentq, minimize_scalar, minimize
from scipy import integrate

warnings.filterwarnings("ignore", category=UserWarning)

LN2 = np.log(2.0)
ROOT_DIR = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
OUT_DIR = os.path.join(ROOT_DIR, "output", "isac_eisl_extensions")
os.makedirs(OUT_DIR, exist_ok=True)

SEED = 20261207
MAX_ERR_E1 = 0.0
MAX_ERR_E2 = 0.0


def record_moment_errors(e1_err, e2_err):
    global MAX_ERR_E1, MAX_ERR_E2
    MAX_ERR_E1 = max(MAX_ERR_E1, float(e1_err))
    MAX_ERR_E2 = max(MAX_ERR_E2, float(e2_err))


def db2lin(x):
    return 10.0 ** (x / 10.0)


def lin2db(x):
    return 10.0 * np.log10(x)


def entropy_bits(p):
    p = np.asarray(p, float)
    p = p[p > 0]
    return float(-np.sum(p * np.log2(p)))


# ---------------------------------------------------------------------------
# Universal Lower Bound K(m)
# ---------------------------------------------------------------------------
def _expfam(th1, b):
    a = th1 / (2.0 * np.sqrt(b))
    Z0 = np.sqrt(np.pi / (4.0 * b)) * erfcx(-a)
    psi = np.log(Z0)
    e1 = (1.0 / Z0 + th1) / (2.0 * b)
    e2 = (1.0 + th1 * e1) / (2.0 * b)
    return psi, e1, e2


_K_CACHE = {}


def K_of_m(m):
    m = float(m)
    d = 2.0 - m
    if d <= 0.0:
        return 0.0
    if d < 2e-3:
        return d * d / 8.0 + 5.0 * d ** 3 / 24.0
    key = round(m, 12)
    if key in _K_CACHE:
        return _K_CACHE[key]
    path = np.linspace(1.99, m, max(3, int(abs(m - 1.99) / 0.02) + 2))
    g = np.array([-0.99, np.log(2.5e-3)])
    for mm in path:
        def res(u):
            _, e1, e2 = _expfam(u[0], np.exp(u[1]))
            return [e1 - 1.0, e2 - mm]
        sol = root(res, g, method="hybr", tol=1e-13)
        if np.max(np.abs(res(sol.x))) > 1e-9:
            raise RuntimeError(f"K_of_m failed at m={mm}")
        g = sol.x
    th1, lb = g
    b = np.exp(lb)
    psi, e1, e2 = _expfam(th1, b)
    val = (th1 + 1.0) * e1 - b * e2 - psi
    _K_CACHE[key] = val
    return val


def snr_req_lower_bound_db(mu4, R_bits):
    def f(sdb):
        snr = db2lin(sdb)
        rho = snr / (1.0 + snr)
        m_rho = 2.0 - rho * rho * (2.0 - mu4)
        return (np.log1p(snr) - K_of_m(m_rho)) / LN2 - R_bits
    g_db = lin2db(2.0 ** R_bits - 1.0)
    return brentq(f, max(-5.0, g_db - 0.1), g_db + 8.0, xtol=1e-6)


# ---------------------------------------------------------------------------
# Exact Frontier Solver (CVXPY/Clarabel) — direct root finding (no interp error)
# ---------------------------------------------------------------------------
def _phi(u):
    u = np.asarray(u, float)
    out = np.ones_like(u)
    m = u > -1.0
    out[m] = (1.0 + u[m]) * np.log1p(u[m]) - u[m]
    return out


class FrontierSolver:
    def __init__(self, snr, a_max=3.2, n_a=201, dv=0.04, v_pad=9.0):
        self.snr = snr
        self.a = np.linspace(0.0, a_max, n_a)
        self.r = self.a ** 2
        s = np.sqrt(snr)
        vmax = s * a_max + v_pad
        nv = int(np.ceil(vmax / dv))
        if nv % 2 == 1:
            nv += 1
        self.v = np.linspace(0.0, vmax, nv + 1)
        h = self.v[1] - self.v[0]
        wS = np.ones(nv + 1)
        wS[1:-1:2] = 4.0
        wS[2:-1:2] = 2.0
        wS *= h / 3.0
        self.w = wS * 2.0 * self.v
        V = self.v[None, :]
        A = s * self.a[:, None]
        F = np.exp(-(V - A) ** 2) * i0e(2.0 * V * A)
        F /= (F @ self.w)[:, None]
        self.F = F
        t = self.v ** 2
        self.logg = -np.log1p(snr) - t / (1.0 + snr)
        self.g = np.exp(self.logg)
        self.gtail = np.exp(-vmax ** 2 / (1.0 + snr))

    def D(self, p):
        fT = p @ self.F
        u = np.expm1(np.log(np.maximum(fT, 1e-300)) - self.logg)
        return float(np.dot(self.w, self.g * _phi(u)) + self.gtail), fT

    def grad(self, p):
        Dval, fT = self.D(p)
        lr = np.log(np.maximum(fT, 1e-300)) - self.logg
        return Dval, self.F @ (self.w * lr)

    def certificate(self, p, mu4=None):
        from scipy.optimize import linprog
        Dval, gr = self.grad(p)
        r = self.r
        phi = np.vstack([r, r ** 2]) if mu4 is not None else r[None, :]
        c = np.array([1.0, mu4]) if mu4 is not None else np.array([1.0])
        k = len(c)
        A = np.hstack([np.ones((len(r), 1)), -(phi - c[:, None]).T])
        res = linprog(np.r_[-1.0, np.zeros(k)], A_ub=A, b_ub=gr,
                      bounds=[(None, None)] * (k + 1), method="highs")
        lower = Dval - p @ gr + (-res.fun)
        return Dval, float(lower)

    def _tilt(self, base, mu4):
        r = self.r
        phi = np.vstack([r, r ** 2]) if mu4 is not None else r[None, :]
        c = np.array([1.0, mu4]) if mu4 is not None else np.array([1.0])
        lam = np.zeros(len(c))

        def dual(lmb):
            e = base - lmb @ phi
            M = e.max()
            q = np.exp(e - M)
            Z = q.sum()
            q /= Z
            m = phi @ q
            return M + np.log(Z) + lmb @ c, c - m, (phi * q) @ phi.T - np.outer(m, m), q

        for _ in range(100):
            val, gr, H, q = dual(lam)
            if np.max(np.abs(gr)) < 1e-13:
                break
            step = np.linalg.lstsq(H, gr, rcond=1e-14)[0]
            tt = 1.0
            ok = False
            while tt > 1e-8:
                if dual(lam + tt * step)[0] <= val:
                    ok = True
                    break
                tt *= 0.5
            if not ok:
                break
            lam = lam + tt * step
        q = dual(lam)[3]
        if np.max(np.abs(phi @ q - c)) > 1e-9:
            raise RuntimeError("moment tilt failed")
        return q

    def solve(self, mu4=None):
        import cvxpy as cp
        r = self.r
        n = len(r)
        pv = cp.Variable(n, nonneg=True)
        fT = self.F.T @ pv
        obj = cp.sum(cp.multiply(self.w, cp.kl_div(fT, self.g)))
        cons = [cp.sum(pv) == 1, r @ pv == 1.0]
        if mu4 is not None:
            cons.append((r ** 2) @ pv == mu4)
        prob = cp.Problem(cp.Minimize(obj), cons)
        prob.solve(solver=cp.CLARABEL)
        p = np.maximum(pv.value, 0.0)
        q = p + 1e-13
        q /= q.sum()
        try:
            p = self._tilt(np.log(q), mu4)
        except RuntimeError:
            p = p / p.sum()
        Dval, lower = self.certificate(p, mu4)
        phi = np.vstack([r, r ** 2])
        return dict(penalty=Dval, penalty_lower=lower, p=p, moments=phi @ p, status=prob.status)


def mass_points(a, p, thr=1e-3):
    idx = np.where(p > thr * p.max())[0]
    pts = []
    if len(idx) == 0:
        return pts
    groups = np.split(idx, np.where(np.diff(idx) > 1)[0] + 1)
    for g in groups:
        w = float(p[g].sum())
        pts.append((float(np.dot(a[g], p[g]) / w), w))
    return pts


def frontier_snr_req_exact(mu4, R_bits):
    """Exact required SNR (dB) for frontier C*(snr, mu4) = R_bits via direct brentq."""
    a_max = 3.0 if mu4 < 1.5 else (3.6 if mu4 < 1.75 else 4.4)
    lb_db = snr_req_lower_bound_db(mu4, R_bits)
    last_out = {}

    def f(sdb):
        snr = db2lin(sdb)
        S = FrontierSolver(snr, a_max=a_max, n_a=181, dv=0.04)
        out = S.solve(mu4=mu4)
        out["solver"] = S
        last_out["val"] = out
        return (np.log1p(snr) - out["penalty"]) / LN2 - R_bits

    lo = lb_db - 0.015
    hi = lb_db + 0.35
    flo = f(lo)
    while flo > 0:
        lo -= 0.1
        flo = f(lo)
    fhi = f(hi)
    while fhi < 0:
        hi += 0.5
        fhi = f(hi)
    s_star = brentq(f, lo, hi, xtol=2e-4)
    # Final high-res check at s_star
    snr_s = db2lin(s_star)
    S_hi = FrontierSolver(snr_s, a_max=a_max, n_a=201, dv=0.04)
    out_hi = S_hi.solve(mu4=mu4)
    out_hi["solver"] = S_hi
    pts = mass_points(S_hi.a, out_hi["p"])
    return s_star, pts, out_hi


# ---------------------------------------------------------------------------
# Continuous-Phase K-Ring Circular Inputs: Exact Penalty
# ---------------------------------------------------------------------------
def ring_logratio(x, snr, r, p):
    x = np.atleast_1d(x)[:, None]
    r = np.asarray(r)[None, :]
    z = 2.0 * np.sqrt(snr * r * (1.0 + snr) * x)
    terms = np.log(np.maximum(p, 1e-300))[None, :] - snr * r + np.log(i0e(z)) + z
    return np.log1p(snr) - snr * x[:, 0] + logsumexp(terms, axis=1)


def ring_penalty(snr, r, p):
    r = np.asarray(r, float)
    p = np.asarray(p, float)
    keep = p > 1e-15
    r, p = r[keep], p[keep]
    p = p / p.sum()

    def integrand(x):
        lr = ring_logratio(x, snr, r, p)[0]
        u = np.expm1(lr)
        return np.exp(-x) * _phi(u)

    xmax = 50.0 + 4.0 * snr * r.max() / (1.0 + snr)
    edges = [0.0, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, xmax]
    edges = sorted(set([e for e in edges if e <= xmax] + [xmax]))
    tot = 0.0
    for a_, b_ in zip(edges[:-1], edges[1:]):
        v, _ = integrate.quad(integrand, a_, b_, epsabs=1e-14, epsrel=1e-9, limit=200)
        tot += v
    tot += np.exp(-xmax)
    return float(tot)


def ring_rate_bits(snr, r, p):
    return (np.log1p(snr) - ring_penalty(snr, r, p)) / LN2


# ---------------------------------------------------------------------------
# Discrete Constellations: 2D Gauss-Hermite MI (Full + D4-Symmetry Accelerated)
# ---------------------------------------------------------------------------
_GH = {}


def gh_nodes(n):
    if n not in _GH:
        u, wu = np.polynomial.hermite.hermgauss(n)
        U1, U2 = np.meshgrid(u, u, indexing="ij")
        W = (wu[:, None] * wu[None, :]) / np.pi
        _GH[n] = ((U1 + 1j * U2).ravel(), W.ravel())
    return _GH[n]


def mi_discrete(x, p, snr, n_gh=28, chunk=None):
    x = np.asarray(x, complex)
    p = np.asarray(p, float)
    keep = p > 1e-15
    x, p = x[keep], p[keep]
    p = p / p.sum()
    wn, ww = gh_nodes(n_gh)
    s = np.sqrt(snr)
    M = len(x)
    lp = np.log(p)
    if chunk is None:
        chunk = max(1, int(4e6 // (M * len(wn))))
    acc = 0.0
    for k0 in range(0, M, chunk):
        xk = x[k0:k0 + chunk]
        d = s * (xk[:, None] - x[None, :])
        E = (-np.abs(d) ** 2)[:, :, None] - 2.0 * np.real(d[:, :, None] * np.conj(wn)[None, None, :])
        E += lp[None, :, None]
        L = logsumexp(E, axis=1)
        acc += np.sum(p[k0:k0 + chunk] * (L @ ww))
    return float(-acc)


def qam_grid_with_sym(M):
    """Return square QAM grid X and D4-orbit representatives (rep_idx, rep_mult)."""
    m = int(round(np.sqrt(M)))
    lv = np.arange(-(m - 1), m, 2, dtype=float)
    X = (lv[:, None] + 1j * lv[None, :]).ravel()
    rep_idx = []
    rep_mult = []
    for i, x in enumerate(X):
        a, b = x.real, x.imag
        if a > 0 and b > 0 and a <= b + 1e-12:
            rep_idx.append(i)
            rep_mult.append(4.0 if abs(a - b) < 1e-12 else 8.0)
    return X, np.array(rep_idx, dtype=int), np.array(rep_mult, dtype=float)


def mi_discrete_qam_sym(x, p, snr, rep_idx, rep_mult, n_gh=20):
    """Exact D4-symmetry-accelerated MI for radially symmetric QAM pmf p(|x|^2)."""
    x = np.asarray(x, complex)
    p = np.asarray(p, float)
    wn, ww = gh_nodes(n_gh)
    s = np.sqrt(snr)
    keep = p > 1e-15
    xj = x[keep]
    lpj = np.log(p[keep])
    # Active representatives
    r_p = p[rep_idx]
    r_keep = r_p > 1e-15
    xr = x[rep_idx[r_keep]]
    wr = rep_mult[r_keep] * r_p[r_keep]
    d = s * (xr[:, None] - xj[None, :])  # (n_rep, M_active)
    E = (-np.abs(d) ** 2)[:, :, None] - 2.0 * np.real(d[:, :, None] * np.conj(wn)[None, None, :])
    E += lpj[None, :, None]
    L = logsumexp(E, axis=1)
    return float(-np.sum(wr * (L @ ww)))


def bpsk_capacity_nats(gamma):
    f = lambda z: np.exp(-z * z / 2.0) / np.sqrt(2.0 * np.pi) * np.logaddexp(0.0, -2.0 * gamma - 2.0 * np.sqrt(gamma) * z)
    v, _ = integrate.quad(f, -40.0, 40.0, epsabs=1e-15, epsrel=1e-13, limit=400)
    return float(LN2 - v)


def normalise_and_check(X, p, mu4_target=None):
    p = np.asarray(p, float)
    p = p / p.sum()
    P0 = float(np.dot(p, np.abs(X) ** 2))
    xn = X / np.sqrt(P0)
    e1 = float(np.dot(p, np.abs(xn) ** 2))
    e2 = float(np.dot(p, np.abs(xn) ** 4))
    err1 = abs(e1 - 1.0)
    err2 = abs(e2 - mu4_target) if mu4_target is not None else 0.0
    if mu4_target is not None:
        record_moment_errors(err1, err2)
    return xn, e1, e2, err1, err2


# ---------------------------------------------------------------------------
# Quartic MaxEnt Family on QAM Grid: Exact Moment Matching at Scale c
# ---------------------------------------------------------------------------
class QAMQuarticFamily:
    """1-parameter family p_c(x) propto exp(-nu(c) r0 - b(c) r0^2) on QAM grid
    matching E[r0] = c and E[r0^2] = mu4 * c^2 to < 1e-12."""

    def __init__(self, M, mu4):
        self.M = M
        self.mu4 = float(mu4)
        self.X, self.rep_idx, self.rep_mult = qam_grid_with_sym(M)
        r0 = np.abs(self.X) ** 2
        self.r0_mean = float(np.mean(r0))
        self.r0 = r0 / self.r0_mean
        self.phi = np.vstack([self.r0, self.r0 ** 2])
        rmin, rmax = float(self.r0.min()), float(self.r0.max())
        # Algebraic feasibility bounds: mu4 c^2 - (rmin + rmax) c + rmin*rmax < 0
        disc = (rmin + rmax) ** 2 - 4.0 * self.mu4 * rmin * rmax
        c_lo = ((rmin + rmax) - np.sqrt(disc)) / (2.0 * self.mu4)
        c_hi = ((rmin + rmax) + np.sqrt(disc)) / (2.0 * self.mu4)
        self.c_lo = c_lo * 1.08
        self.c_hi = c_hi * 0.985
        self._cache = {}
        self.mb_info = self._find_mb()

    def _find_mb(self):
        """Find all physical MB distributions p(x) propto exp(-nu r0) (nu >= 0, both ascending and descending branches) achieving mu4."""
        def mu4_of_nu(nu):
            e = -nu * self.r0
            e -= e.max()
            p = np.exp(e)
            p /= p.sum()
            e1 = np.dot(p, self.r0)
            e2 = np.dot(p, self.r0 ** 2)
            return e2 / (e1 * e1)

        def make_res(nu_star):
            e = -nu_star * self.r0
            e -= e.max()
            p = np.exp(e)
            p /= p.sum()
            c_mb = float(np.dot(p, self.r0))
            xn, _, _, err1, err2 = normalise_and_check(self.X, p, self.mu4)
            return dict(nu=nu_star, nu_raw=nu_star / self.r0_mean,
                        nu_norm=nu_star * c_mb, c=c_mb, p=p, x=xn,
                        H=entropy_bits(p), err1=err1, err2=err2)

        def solve_branches():
            candidates = []
            m0 = mu4_of_nu(0.0)
            if abs(m0 - self.mu4) < 1e-7:
                res0 = make_res(0.0)
                res0["branch"] = "uniform"
                candidates.append(res0)
            # Adaptive grid covering both ascending and high-nu descending branches
            # (on normalized r0 = r_raw / mean(r_raw), descending nu scales with mean(r_raw),
            # e.g. nu ~ 23.08 on 64-QAM and nu ~ 93.42 on 256-QAM for mu4 = 1.32).
            r_unique = np.unique(np.round(self.r0, 12))
            min_gap = float(np.min(np.diff(r_unique))) if len(r_unique) > 1 else 1.0
            nu_max = max(500.0, 25.0 / max(min_gap, 1e-6))
            nus = np.concatenate([
                np.linspace(0.0, 2.0, 401),
                np.geomspace(2.0, nu_max, 800)[1:],
            ])
            vals = [mu4_of_nu(n) - self.mu4 for n in nus]
            peak_idx = int(np.argmax(vals))
            for i in range(len(nus) - 1):
                if vals[i] * vals[i + 1] <= 0:
                    nu_star = brentq(lambda n: mu4_of_nu(n) - self.mu4, nus[i], nus[i + 1], xtol=1e-13)
                    if all(abs(nu_star - c["nu"]) > 1e-6 for c in candidates):
                        res = make_res(nu_star)
                        res["branch"] = "ascending" if i < peak_idx else "descending"
                        candidates.append(res)
            return candidates

        self.mb_branches = solve_branches()
        if not self.mb_branches:
            return None
        # Return the highest-entropy feasible MB branch (ascending branch when both exist)
        return max(self.mb_branches, key=lambda r: r["H"])

    def solve_c(self, c, lam_init=None):
        """Solve maxent p_c with E[r0]=c, E[r0^2]=mu4*c^2 to < 1e-12."""
        key = round(float(c), 10)
        if key in self._cache:
            return self._cache[key]
        c = float(c)
        targ = np.array([c, self.mu4 * c * c])
        lam = np.zeros(2) if lam_init is None else np.array(lam_init, float)
        for _ in range(150):
            e = -lam @ self.phi
            M_e = e.max()
            q = np.exp(e - M_e)
            Z = q.sum()
            q /= Z
            m = self.phi @ q
            gr = targ - m
            if abs(gr[0]) < 1e-14 * max(c, 1e-3) and abs(m[1] / (m[0] * m[0]) - self.mu4) < 1e-13:
                xn, _, _, err1, err2 = normalise_and_check(self.X, q, self.mu4)
                res = dict(c=c, p=q, x=xn, lam=lam.copy(),
                           nu_norm=float(lam[0] * c), b_norm=float(lam[1] * c * c),
                           H=entropy_bits(q), err1=err1, err2=err2)
                self._cache[key] = res
                return res
            H = (self.phi * q) @ self.phi.T - np.outer(m, m)
            try:
                step = -np.linalg.solve(H + 1e-15 * np.eye(2), gr)
            except np.linalg.LinAlgError:
                return None
            val0 = M_e + np.log(Z) + lam @ targ
            tt = 1.0
            ok = False
            while tt > 1e-10:
                l2 = lam + tt * step
                e2 = -l2 @ self.phi
                M2 = e2.max()
                val2 = M2 + np.log(np.sum(np.exp(e2 - M2))) + l2 @ targ
                if val2 <= val0 + 1e-13:
                    ok = True
                    break
                tt *= 0.5
            if not ok:
                return None
            lam = lam + tt * step
        return None

    def high_snr_proxy(self):
        """R1 baseline: maximize H(p_c) - log2(c) over c >= 0.08."""
        c_min_r1 = max(self.c_lo, 0.08)
        cs = np.linspace(c_min_r1, self.c_hi, 80)
        best_obj, best_c = -1e9, None
        for c in cs:
            d = self.solve_c(c)
            if d is not None:
                obj = d["H"] - np.log2(c)
                if obj > best_obj:
                    best_obj, best_c = obj, c
        res = minimize_scalar(
            lambda c: -(self.solve_c(c)["H"] - np.log2(c)) if self.solve_c(c) is not None else 1e9,
            bounds=(max(c_min_r1, best_c - 0.08), min(self.c_hi, best_c + 0.08)),
            method="bounded", options={"xatol": 1e-6}
        )
        return self.solve_c(res.x)

    def max_entropy_c(self):
        cs = np.linspace(self.c_lo, self.c_hi, 60)
        best_H, best_c = -1.0, None
        for c in cs:
            d = self.solve_c(c)
            if d is not None and d["H"] > best_H:
                best_H, best_c = d["H"], c
        res = minimize_scalar(
            lambda c: -self.solve_c(c)["H"] if self.solve_c(c) is not None else 1e9,
            bounds=(max(self.c_lo, best_c - 0.1), min(self.c_hi, best_c + 0.1)),
            method="bounded", options={"xatol": 1e-5}
        )
        d = self.solve_c(res.x)
        return d["H"], res.x

    def mi_bits_at_c(self, c, snr, n_gh=20):
        d = self.solve_c(c)
        if d is None:
            return -1e9
        return mi_discrete_qam_sym(d["x"], d["p"], snr, self.rep_idx, self.rep_mult, n_gh=n_gh) / LN2

    def max_mi_at_snr(self, snr, n_gh=20, c_center=None, half_width=None):
        """Maximize I(p_c; snr) over c in [c_lo, c_hi]."""
        if c_center is None:
            # Global grid search over feasible c + MB c
            grid = np.linspace(self.c_lo, self.c_hi, 28)
            if self.mb_info is not None:
                grid = np.sort(np.append(grid, self.mb_info["c"]))
            best_I, best_c = -1e9, None
            for c in grid:
                val = self.mi_bits_at_c(c, snr, n_gh=min(14, n_gh))
                if val > best_I:
                    best_I, best_c = val, c
            lo = max(self.c_lo, best_c - (self.c_hi - self.c_lo) / 10.0)
            hi = min(self.c_hi, best_c + (self.c_hi - self.c_lo) / 10.0)
        else:
            lo = max(self.c_lo, c_center - half_width)
            hi = min(self.c_hi, c_center + half_width)
        res = minimize_scalar(
            lambda c: -self.mi_bits_at_c(c, snr, n_gh=n_gh),
            bounds=(lo, hi), method="bounded", options={"xatol": 2e-4}
        )
        c_opt = float(res.x)
        I_opt = float(-res.fun)
        # Also explicitly check MB point if feasible so we never miss it by tolerance
        if self.mb_info is not None:
            c_mb = self.mb_info["c"]
            I_mb = self.mi_bits_at_c(c_mb, snr, n_gh=n_gh)
            if I_mb > I_opt:
                c_opt, I_opt = c_mb, I_mb
        return I_opt, c_opt

    def optimal_snr_for_rate(self, R_bits, snr_init_db, n_gh=20):
        """Find minimum required SNR (dB) over all c in [c_lo, c_hi] achieving rate R_bits."""
        H_max, _ = self.max_entropy_c()
        if H_max <= R_bits + 1e-4:
            return None
        # Initial global scan at snr_init_db
        I0, c_est = self.max_mi_at_snr(db2lin(snr_init_db), n_gh=min(16, n_gh))
        state = {"c": c_est}

        n_gh_inner = min(16, n_gh)

        def f(sdb):
            snr = db2lin(sdb)
            I_opt, c_opt = self.max_mi_at_snr(snr, n_gh=n_gh_inner, c_center=state["c"], half_width=0.20)
            state["c"] = c_opt
            return I_opt - R_bits

        # Bracket
        lo = snr_init_db - 0.5
        hi = snr_init_db + 0.5
        flo = f(lo)
        while flo > 0:
            hi = lo
            lo -= 1.0
            flo = f(lo)
        fhi = f(hi)
        while fhi < 0:
            lo = hi
            hi += 1.5
            if hi > 32.0:
                return None
            fhi = f(hi)
        s_star = brentq(f, lo, hi, xtol=1.5e-3)
        # Final global verification at s_star with full n_gh
        I_chk, c_star = self.max_mi_at_snr(db2lin(s_star), n_gh=n_gh)
        # Re-polish s_star with fixed c_star for exact rate match
        d_star = self.solve_c(c_star)
        s_star = brentq(
            lambda sdb: mi_discrete_qam_sym(d_star["x"], d_star["p"], db2lin(sdb),
                                            self.rep_idx, self.rep_mult, n_gh=n_gh) / LN2 - R_bits,
            s_star - 0.15, s_star + 0.15, xtol=5e-4
        )
        return dict(snr_db=s_star, **d_star)


# ---------------------------------------------------------------------------
# Optimal K-Ring Continuous-Phase APSK (K=2, 3, 4)
# ---------------------------------------------------------------------------
def vandermonde_3ring(r1, r2, r3, mu4):
    """Solve p1+p2+p3=1, sum p r = 1, sum p r^2 = mu4 exactly."""
    if not (0.0 <= r1 < r2 < r3):
        return None
    A = np.array([[1.0, 1.0, 1.0], [r1, r2, r3], [r1 * r1, r2 * r2, r3 * r3]])
    b = np.array([1.0, 1.0, mu4])
    try:
        p = np.linalg.solve(A, b)
    except np.linalg.LinAlgError:
        return None
    if np.any(p < 1e-12):
        return None
    return p


def vandermonde_4ring(r1, r2, r3, r4, p4, mu4):
    """Solve 3x3 Vandermonde for (p1,p2,p3) given r1<r2<r3<r4 and p4."""
    if not (0.0 <= r1 < r2 < r3 < r4 and 0.0 < p4 < 1.0):
        return None
    A = np.array([[1.0, 1.0, 1.0], [r1, r2, r3], [r1 * r1, r2 * r2, r3 * r3]])
    b = np.array([1.0 - p4, 1.0 - p4 * r4, mu4 - p4 * r4 * r4])
    try:
        p123 = np.linalg.solve(A, b)
    except np.linalg.LinAlgError:
        return None
    if np.any(p123 < 1e-12):
        return None
    return np.array([p123[0], p123[1], p123[2], p4])


def opt_2ring_apsk_at_snr(snr, mu4):
    """Exact 1D optimization of continuous-phase 2-ring APSK with E[r]=1, E[r^2]=mu4."""
    def obj(r1):
        r2 = (mu4 - r1) / (1.0 - r1)
        p1 = (r2 - 1.0) / (r2 - r1)
        p2 = 1.0 - p1
        return ring_penalty(snr, [r1, r2], [p1, p2])

    grid = np.linspace(0.0, 0.92, 24)
    vals = [obj(r1) for r1 in grid]
    idx = int(np.argmin(vals))
    lo = grid[max(0, idx - 1)]
    hi = grid[min(len(grid) - 1, idx + 1)]
    res = minimize_scalar(obj, bounds=(lo, hi), method="bounded", options={"xatol": 1e-4})
    r1 = float(res.x)
    r2 = (mu4 - r1) / (1.0 - r1)
    p1 = (r2 - 1.0) / (r2 - r1)
    p2 = 1.0 - p1
    r = np.array([r1, r2])
    p = np.array([p1, p2])
    record_moment_errors(abs(np.dot(p, r) - 1.0), abs(np.dot(p, r ** 2) - mu4))
    return float(res.fun), r, p


def opt_3ring_apsk_at_snr(snr, mu4, init_pts=None):
    """Optimize continuous-phase 3-ring APSK via exact Vandermonde weights."""
    starts = []
    if init_pts is not None and len(init_pts) == 3:
        rs = sorted([a * a for a, _ in init_pts])
        starts.append(rs)
    # Generic feasible starts
    starts.extend([
        [0.0, 0.85, 2.2],
        [0.15, 0.95, 2.1],
        [0.30, 1.05, 2.0],
        [0.05, 0.70, 1.9],
    ])

    def obj(u):
        r1, d1, d2 = u
        if r1 < 0.0 or d1 <= 1e-3 or d2 <= 1e-3:
            return 1e6
        r2 = r1 + d1
        r3 = r2 + d2
        if r3 > 8.0:
            return 1e6
        p = vandermonde_3ring(r1, r2, r3, mu4)
        if p is None:
            return 1e6
        return ring_penalty(snr, [r1, r2, r3], p)

    best_val, best_r, best_p = 1e9, None, None
    for rs in starts:
        u0 = [rs[0], rs[1] - rs[0], rs[2] - rs[1]]
        if obj(u0) >= 1e5:
            continue
        res = minimize(obj, u0, method="Nelder-Mead",
                       options={"xatol": 1e-3, "fatol": 1e-6, "maxiter": 250})
        if res.fun < best_val:
            r1, d1, d2 = res.x
            r2, r3 = r1 + d1, r1 + d1 + d2
            p = vandermonde_3ring(r1, r2, r3, mu4)
            if p is not None:
                best_val = float(res.fun)
                best_r = np.array([r1, r2, r3])
                best_p = p
    record_moment_errors(abs(np.dot(best_p, best_r) - 1.0), abs(np.dot(best_p, best_r ** 2) - mu4))
    return best_val, best_r, best_p


def opt_4ring_apsk_at_snr(snr, mu4, init_pts=None):
    """Optimize continuous-phase 4-ring APSK via exact Vandermonde weights."""
    starts = []
    if init_pts is not None and len(init_pts) >= 4:
        pts_s = sorted(init_pts, key=lambda t: t[0])[:4]
        rs = [a * a for a, _ in pts_s]
        p4 = pts_s[3][1]
        starts.append((rs, p4))
    starts.extend([
        ([0.0, 0.55, 1.35, 2.35], 0.12),
        ([0.10, 0.70, 1.45, 2.50], 0.08),
    ])

    def obj(u):
        r1, d1, d2, d3, p4 = u
        if r1 < 0.0 or d1 <= 1e-3 or d2 <= 1e-3 or d3 <= 1e-3 or not (1e-4 < p4 < 0.6):
            return 1e6
        r2 = r1 + d1
        r3 = r2 + d2
        r4 = r3 + d3
        if r4 > 9.0:
            return 1e6
        p = vandermonde_4ring(r1, r2, r3, r4, p4, mu4)
        if p is None:
            return 1e6
        return ring_penalty(snr, [r1, r2, r3, r4], p)

    best_val, best_r, best_p = 1e9, None, None
    for rs, p4 in starts:
        u0 = [rs[0], rs[1] - rs[0], rs[2] - rs[1], rs[3] - rs[2], p4]
        if obj(u0) >= 1e5:
            continue
        res = minimize(obj, u0, method="Nelder-Mead",
                       options={"xatol": 2e-3, "fatol": 1e-6, "maxiter": 300})
        if res.fun < best_val:
            r1, d1, d2, d3, p4_ = res.x
            r2, r3, r4 = r1 + d1, r1 + d1 + d2, r1 + d1 + d2 + d3
            p = vandermonde_4ring(r1, r2, r3, r4, p4_, mu4)
            if p is not None:
                best_val = float(res.fun)
                best_r = np.array([r1, r2, r3, r4])
                best_p = p
    if best_p is not None:
        record_moment_errors(abs(np.dot(best_p, best_r) - 1.0), abs(np.dot(best_p, best_r ** 2) - mu4))
    return best_val, best_r, best_p


def snr_req_kring_apsk(K, mu4, R_bits, snr_init_db, init_pts=None):
    """Required SNR (dB) for optimal continuous-phase K-ring APSK."""
    opt_fn = {2: opt_2ring_apsk_at_snr, 3: opt_3ring_apsk_at_snr, 4: opt_4ring_apsk_at_snr}[K]
    if K == 2:
        _, r, p = opt_fn(db2lin(snr_init_db), mu4)
    else:
        _, r, p = opt_fn(db2lin(snr_init_db), mu4, init_pts=init_pts)
    f1 = lambda sdb: ring_rate_bits(db2lin(sdb), r, p) - R_bits
    lo = snr_init_db - 0.5
    hi = snr_init_db + 2.5
    while f1(lo) > 0:
        lo -= 1.0
    while f1(hi) < 0 and hi < 40.0:
        hi += 2.5
    s1 = brentq(f1, lo, hi, xtol=1e-3)
    # Re-optimize at s1
    if K == 2:
        _, r, p = opt_fn(db2lin(s1), mu4)
    else:
        _, r, p = opt_fn(db2lin(s1), mu4, init_pts=list(zip(np.sqrt(r), p)))
    f2 = lambda sdb: ring_rate_bits(db2lin(sdb), r, p) - R_bits
    lo2, hi2 = s1 - 0.5, s1 + 0.5
    while f2(lo2) > 0:
        lo2 -= 0.5
    while f2(hi2) < 0 and hi2 < 40.0:
        hi2 += 1.0
    s2 = brentq(f2, lo2, hi2, xtol=5e-4)
    return s2, r, p


# ---------------------------------------------------------------------------
# Explicit Discrete 16-APSK & 32-APSK Constellations (Uniform Phases per Ring)
# ---------------------------------------------------------------------------
def build_apsk_constellation(ring_sizes, radii, ring_probs, phases):
    """Build discrete APSK points and symbol probabilities."""
    pts = []
    probs = []
    for M_k, a_k, p_k, phi_k in zip(ring_sizes, radii, ring_probs, phases):
        angles = phi_k + 2.0 * np.pi * np.arange(M_k) / M_k
        pts.append(a_k * np.exp(1j * angles))
        probs.append(np.full(M_k, p_k / M_k))
    X = np.concatenate(pts)
    P = np.concatenate(probs)
    P = P / P.sum()
    return X, P


def opt_uniform_16apsk(mu4, R_bits, snr_init_db):
    """Best uniform-symbol 2-ring 16-APSK (M1+M2=16, p_k=M_k/16) with exact moments."""
    best = None
    snr0 = db2lin(snr_init_db)
    for M1 in [4, 5, 6, 7, 8]:
        M2 = 16 - M1
        p1, p2 = M1 / 16.0, M2 / 16.0
        # Exact solution: r1 = 1 - sqrt((p2/p1)(mu4-1)), r2 = 1 + sqrt((p1/p2)(mu4-1))
        d1 = np.sqrt((p2 / p1) * (mu4 - 1.0))
        if d1 > 1.0:
            continue
        r1 = 1.0 - d1
        r2 = 1.0 + np.sqrt((p1 / p2) * (mu4 - 1.0))
        a1, a2 = np.sqrt(r1), np.sqrt(r2)
        # Optimize relative phase offset phi2 in [0, 2*pi/M2]
        phis = np.linspace(0.0, np.pi / M2, 7)
        best_phi, best_I = 0.0, -1e9
        for phi in phis:
            X, P = build_apsk_constellation([M1, M2], [a1, a2], [p1, p2], [0.0, phi])
            val = mi_discrete(X, P, snr0, n_gh=22) / LN2
            if val > best_I:
                best_I, best_phi = val, phi
        X, P = build_apsk_constellation([M1, M2], [a1, a2], [p1, p2], [0.0, best_phi])
        xn, _, _, err1, err2 = normalise_and_check(X, P, mu4)
        # Check feasibility for R_bits
        if 4.0 <= R_bits + 1e-4:
            continue
        f = lambda sdb: mi_discrete(xn, P, db2lin(sdb), n_gh=24) / LN2 - R_bits
        lo, hi = snr_init_db - 0.5, snr_init_db + 5.0
        if f(hi) < 0:
            continue
        s_req = brentq(f, lo, hi, xtol=1e-3)
        if best is None or s_req < best["snr_db"]:
            best = dict(snr_db=s_req, ring_sizes=(M1, M2), r=np.array([r1, r2]),
                        p_ring=np.array([p1, p2]), phi=best_phi, H=entropy_bits(P),
                        err1=err1, err2=err2)
    return best


def opt_shaped_16apsk(mu4, R_bits, snr_init_db):
    """Best ring-shaped 2-ring 16-APSK (M1+M2=16, optimized r1,r2,p1,p2) with exact moments."""
    best = None
    snr0 = db2lin(snr_init_db)
    for M1 in [4, 5, 6]:
        M2 = 16 - M1
        phi_opt = np.pi / M2  # staggered phase

        def neg_mi(r1):
            r2 = (mu4 - r1) / (1.0 - r1)
            p1 = (r2 - 1.0) / (r2 - r1)
            p2 = 1.0 - p1
            X, P = build_apsk_constellation([M1, M2], [np.sqrt(r1), np.sqrt(r2)], [p1, p2], [0.0, phi_opt])
            return -mi_discrete(X, P, snr0, n_gh=20) / LN2

        grid = np.linspace(0.0, 0.85, 18)
        vals = [neg_mi(r1) for r1 in grid]
        idx = int(np.argmin(vals))
        res = minimize_scalar(neg_mi, bounds=(grid[max(0, idx - 1)], grid[min(len(grid) - 1, idx + 1)]),
                              method="bounded", options={"xatol": 5e-4})
        r1 = float(res.x)
        r2 = (mu4 - r1) / (1.0 - r1)
        p1 = (r2 - 1.0) / (r2 - r1)
        p2 = 1.0 - p1
        X, P = build_apsk_constellation([M1, M2], [np.sqrt(r1), np.sqrt(r2)], [p1, p2], [0.0, phi_opt])
        if entropy_bits(P) <= R_bits + 1e-4:
            continue
        xn, _, _, err1, err2 = normalise_and_check(X, P, mu4)
        f = lambda sdb: mi_discrete(xn, P, db2lin(sdb), n_gh=24) / LN2 - R_bits
        lo, hi = snr_init_db - 0.5, snr_init_db + 5.0
        if f(hi) < 0:
            continue
        s_req = brentq(f, lo, hi, xtol=1e-3)
        if best is None or s_req < best["snr_db"]:
            best = dict(snr_db=s_req, ring_sizes=(M1, M2), r=np.array([r1, r2]),
                        p_ring=np.array([p1, p2]), phi=phi_opt, H=entropy_bits(P),
                        err1=err1, err2=err2)
    return best


def opt_uniform_32apsk(mu4, R_bits, snr_init_db, ring_sizes=(4, 12, 16)):
    """Uniform-symbol 3-ring 32-APSK (4+12+16, p_k=M_k/32) optimizing 1D exact-moment family."""
    M1, M2, M3 = ring_sizes
    p1, p2, p3 = M1 / 32.0, M2 / 32.0, M3 / 32.0
    snr0 = db2lin(snr_init_db)
    phases = [0.0, np.pi / M2, np.pi / M3]

    def r2_r3_from_r1(r1):
        # p2 r2 + p3 r3 = 1 - p1 r1 =: S1
        # p2 r2^2 + p3 r3^2 = mu4 - p1 r1^2 =: S2
        S1 = 1.0 - p1 * r1
        S2 = mu4 - p1 * r1 * r1
        # Quadratic for r2: (p2 + p2^2/p3) r2^2 - 2 (p2 S1 / p3) r2 + (S1^2/p3 - S2) = 0
        A = p2 * (p2 + p3)
        B = -2.0 * p2 * S1
        C = S1 * S1 - p3 * S2
        disc = B * B - 4.0 * A * C
        if disc < 0:
            return None
        # We want r1 <= r2 <= r3 => pick smaller root for r2
        r2 = (-B - np.sqrt(disc)) / (2.0 * A)
        r3 = (S1 - p2 * r2) / p3
        if r2 < r1 - 1e-12 or r3 < r2 - 1e-12 or r2 < 0:
            return None
        return max(r1, r2), r3

    # Find feasible r1 interval
    r1_grid = np.linspace(0.0, 0.95, 80)
    feas = [(r1, r2_r3_from_r1(r1)) for r1 in r1_grid]
    feas = [(r1, rr) for r1, rr in feas if rr is not None]
    if not feas:
        return None
    r1_min, r1_max = feas[0][0], feas[-1][0]

    def neg_mi(r1):
        rr = r2_r3_from_r1(r1)
        if rr is None:
            return 1e6
        r2, r3 = rr
        X, P = build_apsk_constellation(ring_sizes, [np.sqrt(r1), np.sqrt(r2), np.sqrt(r3)],
                                        [p1, p2, p3], phases)
        return -mi_discrete(X, P, snr0, n_gh=18) / LN2

    best_r1, best_v = None, 1e9
    for r1 in np.linspace(r1_min, r1_max, 18):
        v = neg_mi(r1)
        if v < best_v:
            best_v, best_r1 = v, r1
    res = minimize_scalar(neg_mi, bounds=(max(r1_min, best_r1 - 0.1), min(r1_max, best_r1 + 0.1)),
                          method="bounded", options={"xatol": 5e-4})
    r1 = float(res.x)
    r2, r3 = r2_r3_from_r1(r1)
    X, P = build_apsk_constellation(ring_sizes, [np.sqrt(r1), np.sqrt(r2), np.sqrt(r3)],
                                    [p1, p2, p3], phases)
    xn, _, _, err1, err2 = normalise_and_check(X, P, mu4)
    if 5.0 <= R_bits + 1e-4:
        return None
    f = lambda sdb: mi_discrete(xn, P, db2lin(sdb), n_gh=22) / LN2 - R_bits
    lo, hi = snr_init_db - 0.5, snr_init_db + 4.0
    if f(hi) < 0:
        return None
    s_req = brentq(f, lo, hi, xtol=1e-3)
    return dict(snr_db=s_req, ring_sizes=ring_sizes, r=np.array([r1, r2, r3]),
                p_ring=np.array([p1, p2, p3]), phases=phases, H=entropy_bits(P),
                err1=err1, err2=err2)


def opt_shaped_32apsk(mu4, R_bits, snr_init_db, r3_init=None, ring_sizes=(4, 12, 16)):
    """Ring-shaped 3-ring 32-APSK (4+12+16) optimizing (r1,r2,r3) with exact Vandermonde weights."""
    M1, M2, M3 = ring_sizes
    snr0 = db2lin(snr_init_db)
    phases = [0.0, np.pi / M2, np.pi / M3]
    starts = []
    if r3_init is not None:
        starts.append(list(r3_init))
    starts.extend([[0.12, 0.85, 2.05], [0.20, 0.95, 1.95]])

    def neg_mi(u):
        r1, d1, d2 = u
        if r1 < 1e-4 or d1 <= 0.05 or d2 <= 0.05:
            return 1e6
        r2, r3 = r1 + d1, r1 + d1 + d2
        if r3 > 6.0:
            return 1e6
        p = vandermonde_3ring(r1, r2, r3, mu4)
        if p is None:
            return 1e6
        X, P = build_apsk_constellation(ring_sizes, [np.sqrt(r1), np.sqrt(r2), np.sqrt(r3)], p, phases)
        return -mi_discrete(X, P, snr0, n_gh=18) / LN2

    best_v, best_r, best_p = 1e9, None, None
    for rs in starts:
        r1_0 = max(0.02, rs[0])
        u0 = [r1_0, max(0.1, rs[1] - r1_0), max(0.1, rs[2] - max(rs[1], r1_0 + 0.1))]
        if neg_mi(u0) >= 1e5:
            continue
        res = minimize(neg_mi, u0, method="Nelder-Mead",
                       options={"xatol": 2e-3, "fatol": 1e-5, "maxiter": 140})
        if res.fun < best_v:
            r1, d1, d2 = res.x
            r2, r3 = r1 + d1, r1 + d1 + d2
            p = vandermonde_3ring(r1, r2, r3, mu4)
            if p is not None:
                best_v, best_r, best_p = float(res.fun), np.array([r1, r2, r3]), p
    if best_r is None:
        return None
    X, P = build_apsk_constellation(ring_sizes, np.sqrt(best_r), best_p, phases)
    if entropy_bits(P) <= R_bits + 1e-4:
        return None
    xn, _, _, err1, err2 = normalise_and_check(X, P, mu4)
    f = lambda sdb: mi_discrete(xn, P, db2lin(sdb), n_gh=22) / LN2 - R_bits
    lo, hi = snr_init_db - 0.5, snr_init_db + 4.0
    if f(hi) < 0:
        return None
    s_req = brentq(f, lo, hi, xtol=1e-3)
    return dict(snr_db=s_req, ring_sizes=ring_sizes, r=best_r, p_ring=best_p,
                phases=phases, H=entropy_bits(P), err1=err1, err2=err2)


# ---------------------------------------------------------------------------
# Main Experiment Driver
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    np.random.seed(SEED)
    print("=" * 92)
    print("ROUTE R5: FINITE-SNR OPTIMAL QUARTIC QAM SHAPING & OPTIMAL K-RING APSK FRONTIER")
    print("=" * 92)

    # -----------------------------------------------------------------------
    # [0] CONTROLS
    # -----------------------------------------------------------------------
    print("\n[0] CONTROL CHECKS")
    # 0a. Gaussian unconstrained frontier control
    for sdb in [0.0, 5.0, 10.0, 15.0]:
        snr = db2lin(sdb)
        S = FrontierSolver(snr, a_max=4.6, n_a=241, dv=0.04)
        out = S.solve(mu4=None)
        C_g = np.log1p(snr) / LN2
        C_f = (np.log1p(snr) - out["penalty"]) / LN2
        err_bits = abs(C_g - C_f)
        assert err_bits < 1e-7, f"Gaussian control failed: {err_bits}"
        print(f"  Gaussian control SNR={sdb:4.1f} dB: C_exact={C_g:.6f}b, C_grid={C_f:.6f}b, "
              f"err={err_bits:.2e}b, gap={out['penalty']-out['penalty_lower']:.2e}")

    # 0b. QPSK = 2 * BPSK control
    X4, _, _ = qam_grid_with_sym(4)
    p4 = np.ones(4) / 4.0
    x4n, _, _, _, _ = normalise_and_check(X4, p4)
    snr10 = db2lin(10.0)
    I_qpsk_gh = mi_discrete(x4n, p4, snr10, n_gh=32)
    I_qpsk_ex = 2.0 * bpsk_capacity_nats(snr10)
    assert abs(I_qpsk_gh - I_qpsk_ex) < 1e-4, "QPSK control failed"
    print(f"  QPSK control @10dB: GH={I_qpsk_gh/LN2:.8f}b, 2*BPSK={I_qpsk_ex/LN2:.8f}b, "
          f"err={abs(I_qpsk_gh-I_qpsk_ex):.2e} nats")

    # 0c. D4-symmetry acceleration exactness & GH convergence
    fam64_chk = QAMQuarticFamily(64, 1.32)
    d64_chk = fam64_chk.solve_c(0.50)
    I_full = mi_discrete(d64_chk["x"], d64_chk["p"], snr10, n_gh=20)
    I_sym = mi_discrete_qam_sym(d64_chk["x"], d64_chk["p"], snr10, fam64_chk.rep_idx, fam64_chk.rep_mult, n_gh=20)
    assert abs(I_full - I_sym) < 1e-12, f"D4 symmetry mismatch: {abs(I_full-I_sym)}"
    print(f"  D4 symmetry check (64-QAM @10dB): |I_full - I_sym| = {abs(I_full-I_sym):.2e} nats")

    fam256_chk = QAMQuarticFamily(256, 1.60)
    d256_chk = fam256_chk.solve_c(0.55)
    snr16 = db2lin(16.0)
    I_gh20 = mi_discrete_qam_sym(d256_chk["x"], d256_chk["p"], snr16, fam256_chk.rep_idx, fam256_chk.rep_mult, n_gh=20) / LN2
    I_gh28 = mi_discrete_qam_sym(d256_chk["x"], d256_chk["p"], snr16, fam256_chk.rep_idx, fam256_chk.rep_mult, n_gh=28) / LN2
    print(f"  GH convergence (256-QAM @16dB): n_gh=20 -> {I_gh20:.7f}b, n_gh=28 -> {I_gh28:.7f}b, "
          f"diff={abs(I_gh20-I_gh28):.2e}b")

    csv_rows = []
    frontier_cache = {}  # (mu4, R) -> (snr_db, pts)

    # -----------------------------------------------------------------------
    # [1] FINITE-SNR OPTIMAL QUARTIC SHAPING (64-QAM & 256-QAM) vs MB & FRONTIER
    # -----------------------------------------------------------------------
    print("\n[1] FINITE-SNR OPTIMAL QUARTIC SHAPING (64-QAM & 256-QAM) vs MB & EXACT FRONTIER")
    mu4_16 = 33.0 / 25.0       # 1.32
    mu4_64 = 29.0 / 21.0       # 1.380952380952381
    mu4_list = [1.20, mu4_16, mu4_64, 1.60, 1.80]
    rates = [2.0, 3.0, 3.5, 4.0, 5.0]

    # Uniform 16-QAM and 64-QAM helpers
    X16, rep16, mult16 = qam_grid_with_sym(16)
    p16 = np.ones(16) / 16.0
    x16n, _, _, _, _ = normalise_and_check(X16, p16, mu4_16)

    X64, rep64, mult64 = qam_grid_with_sym(64)
    p64_u = np.ones(64) / 64.0
    x64n, _, _, _, _ = normalise_and_check(X64, p64_u, mu4_64)

    for mu4 in mu4_list:
        print(f"\n  ================ mu4 = {mu4:.6f} ================", flush=True)
        fam64 = QAMQuarticFamily(64, mu4)
        fam256 = QAMQuarticFamily(256, mu4)
        proxy256 = fam256.high_snr_proxy()

        hdr = (f"  {'R(b)':>4s} | {'Gauss':>6s} | {'K_LB':>6s} | {'Front*':>6s} | {'#R':>2s} | "
               f"{'MB64':>6s} | {'Q64*':>6s} | {'MB256':>6s} | {'Q256_R1':>7s} | {'Q256*':>6s} | "
               f"{'GainMB':>6s} | {'GapF*':>5s} | {'c*(256)':>6s} | {'H*(256)':>6s} | {'b_n*(256)':>8s}")
        print(hdr, flush=True)
        print("  " + "-" * (len(hdr) - 2), flush=True)

        for R in rates:
            g_db = lin2db(2.0 ** R - 1.0)
            lb_db = snr_req_lower_bound_db(mu4, R)
            f_db, f_pts, _ = frontier_snr_req_exact(mu4, R)
            assert f_db >= g_db - 1e-4, f"Frontier {f_db} < Gaussian {g_db} at mu4={mu4}, R={R}!"
            frontier_cache[(round(mu4, 6), R)] = (f_db, f_pts)
            csv_rows.append(("S1_QAM", mu4, R, "Gaussian_Shannon", g_db, g_db - f_db, "", np.nan, 0.0, 0.0))
            csv_rows.append(("S1_QAM", mu4, R, "LowerBound_K", lb_db, lb_db - f_db, "", np.nan, 0.0, 0.0))
            csv_rows.append(("S1_QAM", mu4, R, "Frontier_Cstar", f_db, 0.0, f"n_rings={len(f_pts)}", np.nan, 0.0, 0.0))

            # MB 64-QAM (evaluate and record all ascending/descending branches)
            mb64_db = np.nan
            for br in fam64.mb_branches:
                tag = f"MB_64QAM_{br['branch']}"
                meta = f"branch={br['branch']};nu_raw={br['nu_raw']:.5f};nu={br['nu']:.4f};nu_n={br['nu_norm']:.4f};c={br['c']:.4f}"
                if br["H"] > R + 1e-4:
                    mi_fn = lambda sdb, m=br: mi_discrete_qam_sym(
                        m["x"], m["p"], db2lin(sdb), fam64.rep_idx, fam64.rep_mult, n_gh=22) / LN2 - R
                    br_db = brentq(mi_fn, f_db - 0.1, f_db + 15.0, xtol=1e-3)
                    csv_rows.append(("S1_QAM", mu4, R, tag, br_db, br_db - f_db,
                                     meta, br["H"], br["err1"], br["err2"]))
                    if not np.isfinite(mb64_db) or br_db < mb64_db:
                        mb64_db = br_db
                else:
                    csv_rows.append(("S1_QAM", mu4, R, tag, np.nan, np.nan,
                                     meta + ";rate_infeasible", br["H"], br["err1"], br["err2"]))

            # Finite-SNR Optimal Quartic 64-QAM
            q64_res = fam64.optimal_snr_for_rate(R, f_db + 0.15, n_gh=22)
            q64_db = q64_res["snr_db"] if q64_res is not None else np.nan
            if q64_res is not None:
                if np.isfinite(mb64_db):
                    assert q64_db <= mb64_db + 2e-3, f"Q64* {q64_db} > MB64 {mb64_db}"
                csv_rows.append(("S1_QAM", mu4, R, "OptQuartic_64QAM", q64_db, q64_db - f_db,
                                 f"c={q64_res['c']:.4f};nu_n={q64_res['nu_norm']:.4f};b_n={q64_res['b_norm']:.4f}",
                                 q64_res["H"], q64_res["err1"], q64_res["err2"]))

            # MB 256-QAM (evaluate and record all ascending/descending branches)
            mb256_db = np.nan
            for br in fam256.mb_branches:
                tag = f"MB_256QAM_{br['branch']}"
                meta = f"branch={br['branch']};nu_raw={br['nu_raw']:.5f};nu={br['nu']:.4f};nu_n={br['nu_norm']:.4f};c={br['c']:.4f}"
                if br["H"] > R + 1e-4:
                    mi_fn = lambda sdb, m=br: mi_discrete_qam_sym(
                        m["x"], m["p"], db2lin(sdb), fam256.rep_idx, fam256.rep_mult, n_gh=20) / LN2 - R
                    br_db = brentq(mi_fn, f_db - 0.1, f_db + 15.0, xtol=1e-3)
                    csv_rows.append(("S1_QAM", mu4, R, tag, br_db, br_db - f_db,
                                     meta, br["H"], br["err1"], br["err2"]))
                    if not np.isfinite(mb256_db) or br_db < mb256_db:
                        mb256_db = br_db
                else:
                    csv_rows.append(("S1_QAM", mu4, R, tag, np.nan, np.nan,
                                     meta + ";rate_infeasible", br["H"], br["err1"], br["err2"]))

            # R1 High-SNR-Proxy Quartic 256-QAM
            q256_r1_db = np.nan
            if proxy256 is not None and proxy256["H"] > R + 1e-4:
                mi_fn = lambda sdb, m=proxy256: mi_discrete_qam_sym(
                    m["x"], m["p"], db2lin(sdb), fam256.rep_idx, fam256.rep_mult, n_gh=20) / LN2 - R
                if mi_fn(f_db + 10.0) > 0:
                    q256_r1_db = brentq(mi_fn, f_db - 0.1, f_db + 10.0, xtol=1e-3)
                    csv_rows.append(("S1_QAM", mu4, R, "ProxyR1_Quartic_256QAM", q256_r1_db, q256_r1_db - f_db,
                                     f"c={proxy256['c']:.4f}", proxy256["H"], proxy256["err1"], proxy256["err2"]))

            # Finite-SNR Optimal Quartic 256-QAM
            q256_res = fam256.optimal_snr_for_rate(R, f_db + 0.08, n_gh=20)
            q256_db = q256_res["snr_db"] if q256_res is not None else np.nan
            if q256_res is not None:
                if np.isfinite(mb256_db):
                    assert q256_db <= mb256_db + 1e-3, f"Q256* {q256_db} > MB256 {mb256_db} at mu4={mu4}, R={R}"
                csv_rows.append(("S1_QAM", mu4, R, "OptQuartic_256QAM", q256_db, q256_db - f_db,
                                 f"c={q256_res['c']:.4f};nu_n={q256_res['nu_norm']:.4f};b_n={q256_res['b_norm']:.4f}",
                                 q256_res["H"], q256_res["err1"], q256_res["err2"]))

            gain_mb = (mb256_db - q256_db) if (np.isfinite(mb256_db) and np.isfinite(q256_db)) else np.nan
            gap_f = q256_db - f_db if np.isfinite(q256_db) else np.nan
            fmt = lambda v, w=6: f"{v:{w}.2f}" if np.isfinite(v) else " " * (w - 3) + "N/A"
            c_s = f"{q256_res['c']:6.3f}" if q256_res else "   N/A"
            h_s = f"{q256_res['H']:6.2f}" if q256_res else "   N/A"
            b_s = f"{q256_res['b_norm']:+8.4f}" if q256_res else "     N/A"
            g_s = f"{gain_mb:+6.3f}" if np.isfinite(gain_mb) else "   N/A"
            print(f"  {R:4.1f} | {g_db:6.2f} | {lb_db:6.2f} | {f_db:6.2f} | {len(f_pts):2d} | "
                  f"{fmt(mb64_db)} | {fmt(q64_db)} | {fmt(mb256_db)} | {fmt(q256_r1_db, 7)} | {fmt(q256_db)} | "
                  f"{g_s} | {fmt(gap_f, 5)} | {c_s} | {h_s} | {b_s}", flush=True)

    # -----------------------------------------------------------------------
    # [2] OPTIMAL K-RING APSK FRONTIER (K=2,3,4) & EXPLICIT 16/32-APSK
    # -----------------------------------------------------------------------
    print("\n[2] OPTIMAL K-RING APSK FRONTIER & EXPLICIT 16/32-APSK (mu4 = 1.32 & 1.380952)")
    apsk_targets = [
        ("mu4=1.320 (16-QAM EISL)", mu4_16),
        ("mu4=1.381 (64-QAM EISL)", mu4_64),
    ]
    for label, mu4 in apsk_targets:
        print(f"\n  ================ {label} ================", flush=True)
        hdr = (f"  {'R(b)':>4s} | {'Front*':>6s} | {'2R_APSK':>7s} | {'3R_APSK':>7s} | {'4R_APSK':>7s} | "
               f"{'U16APSK':>7s} | {'S16APSK':>7s} | {'U32APSK':>7s} | {'S32APSK':>7s} | {'UnifQAM':>7s}")
        print(hdr, flush=True)
        print("  " + "-" * (len(hdr) - 2), flush=True)

        explicit_details = []
        for R in rates:
            f_db, f_pts = frontier_cache[(round(mu4, 6), R)]
            # Uniform QAM baseline
            u_qam_db = np.nan
            if abs(mu4 - mu4_16) < 1e-4 and R < 3.99:
                u_qam_db = brentq(
                    lambda sdb: mi_discrete_qam_sym(x16n, p16, db2lin(sdb), rep16, mult16, n_gh=24) / LN2 - R,
                    f_db - 0.1, f_db + 8.0, xtol=1e-3
                )
                csv_rows.append(("S2_APSK", mu4, R, "Uniform_16QAM", u_qam_db, u_qam_db - f_db, "", 4.0, 0.0, 0.0))
            elif abs(mu4 - mu4_64) < 1e-4:
                u_qam_db = brentq(
                    lambda sdb: mi_discrete_qam_sym(x64n, p64_u, db2lin(sdb), rep64, mult64, n_gh=22) / LN2 - R,
                    f_db - 0.1, f_db + 8.0, xtol=1e-3
                )
                csv_rows.append(("S2_APSK", mu4, R, "Uniform_64QAM", u_qam_db, u_qam_db - f_db, "", 6.0, 0.0, 0.0))

            # Optimal continuous-phase K=2, 3, 4 ring APSK
            s2_db, r2, p2 = snr_req_kring_apsk(2, mu4, R, f_db + 0.05)
            s3_db, r3, p3 = snr_req_kring_apsk(3, mu4, R, f_db + 0.02, init_pts=f_pts)
            s4_db, r4, p4 = snr_req_kring_apsk(4, mu4, R, f_db + 0.01, init_pts=f_pts)
            csv_rows.append(("S2_APSK", mu4, R, "Opt_2Ring_ContPhase", s2_db, s2_db - f_db,
                             f"a={np.round(np.sqrt(r2),4).tolist()};p={np.round(p2,4).tolist()}", np.nan, 0.0, 0.0))
            csv_rows.append(("S2_APSK", mu4, R, "Opt_3Ring_ContPhase", s3_db, s3_db - f_db,
                             f"a={np.round(np.sqrt(r3),4).tolist()};p={np.round(p3,4).tolist()}", np.nan, 0.0, 0.0))
            csv_rows.append(("S2_APSK", mu4, R, "Opt_4Ring_ContPhase", s4_db, s4_db - f_db,
                             f"a={np.round(np.sqrt(r4),4).tolist()};p={np.round(p4,4).tolist()}", np.nan, 0.0, 0.0))

            # Explicit discrete 16-APSK (uniform & ring-shaped)
            u16 = opt_uniform_16apsk(mu4, R, f_db + 0.2) if R < 3.99 else None
            s16 = opt_shaped_16apsk(mu4, R, f_db + 0.2) if R < 3.99 else None
            u16_db = u16["snr_db"] if u16 is not None else np.nan
            s16_db = s16["snr_db"] if s16 is not None else np.nan
            if u16 is not None:
                csv_rows.append(("S2_APSK", mu4, R, f"Unif_16APSK_{u16['ring_sizes'][0]}+{u16['ring_sizes'][1]}",
                                 u16_db, u16_db - f_db,
                                 f"a={np.round(np.sqrt(u16['r']),4).tolist()};phi={u16['phi']:.4f}",
                                 u16["H"], u16["err1"], u16["err2"]))
            if s16 is not None:
                csv_rows.append(("S2_APSK", mu4, R, f"Shaped_16APSK_{s16['ring_sizes'][0]}+{s16['ring_sizes'][1]}",
                                 s16_db, s16_db - f_db,
                                 f"a={np.round(np.sqrt(s16['r']),4).tolist()};p={np.round(s16['p_ring'],4).tolist()}",
                                 s16["H"], s16["err1"], s16["err2"]))

            # Explicit discrete 32-APSK (uniform 4+12+16 & ring-shaped 4+12+16)
            u32 = opt_uniform_32apsk(mu4, R, f_db + 0.15) if R < 4.99 else None
            s32 = opt_shaped_32apsk(mu4, R, f_db + 0.15, r3_init=r3) if R < 4.99 else None
            u32_db = u32["snr_db"] if u32 is not None else np.nan
            s32_db = s32["snr_db"] if s32 is not None else np.nan
            if u32 is not None:
                csv_rows.append(("S2_APSK", mu4, R, "Unif_32APSK_4+12+16", u32_db, u32_db - f_db,
                                 f"a={np.round(np.sqrt(u32['r']),4).tolist()}", u32["H"], u32["err1"], u32["err2"]))
            if s32 is not None:
                csv_rows.append(("S2_APSK", mu4, R, "Shaped_32APSK_4+12+16", s32_db, s32_db - f_db,
                                 f"a={np.round(np.sqrt(s32['r']),4).tolist()};p={np.round(s32['p_ring'],4).tolist()}",
                                 s32["H"], s32["err1"], s32["err2"]))

            fmt = lambda v: f"{v:7.2f}" if np.isfinite(v) else "    N/A"
            print(f"  {R:4.1f} | {f_db:6.2f} | {fmt(s2_db)} | {fmt(s3_db)} | {fmt(s4_db)} | "
                  f"{fmt(u16_db)} | {fmt(s16_db)} | {fmt(u32_db)} | {fmt(s32_db)} | {fmt(u_qam_db)}", flush=True)

            if R in (3.0, 3.5, 4.0):
                explicit_details.append((R, r2, p2, r3, p3, u16, s16, u32, s32))

        print(f"\n  Explicit optimal APSK parameters at {label}:")
        for R, r2, p2, r3, p3, u16, s16, u32, s32 in explicit_details:
            print(f"    [R={R:.1f}b]")
            print(f"      Cont 2-ring: a={np.round(np.sqrt(r2),4).tolist()}, p={np.round(p2,4).tolist()}")
            print(f"      Cont 3-ring: a={np.round(np.sqrt(r3),4).tolist()}, p={np.round(p3,4).tolist()}")
            if u16 is not None:
                print(f"      Unif 16-APSK ({u16['ring_sizes'][0]}+{u16['ring_sizes'][1]}): "
                      f"a={np.round(np.sqrt(u16['r']),4).tolist()}, p={np.round(u16['p_ring'],4).tolist()}, phi={u16['phi']:.4f}")
            if s16 is not None:
                print(f"      Shaped 16-APSK ({s16['ring_sizes'][0]}+{s16['ring_sizes'][1]}): "
                      f"a={np.round(np.sqrt(s16['r']),4).tolist()}, p={np.round(s16['p_ring'],4).tolist()}, H={s16['H']:.3f}b")
            if u32 is not None:
                print(f"      Unif 32-APSK (4+12+16): a={np.round(np.sqrt(u32['r']),4).tolist()}")
            if s32 is not None:
                print(f"      Shaped 32-APSK (4+12+16): a={np.round(np.sqrt(s32['r']),4).tolist()}, "
                      f"p={np.round(s32['p_ring'],4).tolist()}, H={s32['H']:.3f}b")

    # -----------------------------------------------------------------------
    # [3] GLOBAL MOMENT AUDIT & SAVE CSV
    # -----------------------------------------------------------------------
    print("\n[3] GLOBAL MOMENT-SATISFACTION AUDIT")
    print(f"  Max |E|S|^2 - 1|   across ALL shaped QAM & APSK constellations = {MAX_ERR_E1:.3e} (threshold < 1e-10)")
    print(f"  Max |E|S|^4 - mu4| across ALL shaped QAM & APSK constellations = {MAX_ERR_E2:.3e} (threshold < 1e-10)")
    assert MAX_ERR_E1 < 1e-10, f"E|S|^2 error too large: {MAX_ERR_E1}"
    assert MAX_ERR_E2 < 1e-10, f"E|S|^4 error too large: {MAX_ERR_E2}"
    print("  ALL CONTROLS AND MOMENT AUDITS PASSED!")

    csv_path = os.path.join(OUT_DIR, "R5_shaping_opt.csv")
    with open(csv_path, "w", encoding="utf-8") as f:
        f.write("section,mu4,rate_bits,scheme,snr_req_db,gap_to_frontier_db,param_summary,entropy_bits,err_e1,err_e2\n")
        for row in csv_rows:
            sec, m4, R, sch, sdb, gap, psum, ent, e1, e2 = row
            ent_s = f"{ent:.6f}" if np.isfinite(ent) else ""
            f.write(f"{sec},{m4:.8f},{R:.2f},\"{sch}\",{sdb:.6f},{gap:.6f},\"{psum}\",{ent_s},{e1:.3e},{e2:.3e}\n")

    print(f"\nDone in {time.time() - t0:.1f}s. Saved CSV to {csv_path}")


if __name__ == "__main__":
    main()
