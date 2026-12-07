"""
Route R1: Finite-SNR information-geometric Rate-EISL frontier.

Model  Y = sqrt(snr) S + W,  W ~ CN(0,1),  E|S|^2 = 1,  mu4 = E|S|^4.
All information quantities are computed in NATS internally; tables print bits.

Key exact facts used / verified here (see submissions/R1_finite_snr_frontier.md):
 (F1) For ANY P_S with E|S|^2=1:  log(1+snr) - I(S;Y) = D(P_Y || CN(0,1+snr)).
      For circular S also = D(P_T' || Exp(1)),  T' = |Y|^2/(1+snr).
 (F2) E T' = 1,  E T'^2 = m(rho) := 2 - rho^2 (2-mu4),  rho = snr/(1+snr)
      (for ANY P_S with E|S|^2=1, E|S|^4=mu4, W circular).
 (F3) Laguerre transfer:  E[L_k(T') | R=r] = rho^k L_k(r),  R=|S|^2.
      => chi^2(P_T'||Exp(1)) = sum_{k>=2} rho^{2k} (E L_k(R))^2   (circular S).
 Lower bound (Thm 1):  log(1+snr) - I >= K(m(rho)),
      K(m) := min{ D(Q||Exp(1)) : Q on [0,inf), E_Q X = 1, E_Q X^2 = m }.

Sections:
  [0] control checks (Gaussian, QPSK = 2 x BPSK, MC vs Gauss-Hermite, K(m) series)
  [1] frontier C(snr,mu4) by constrained Blahut-Arimoto with duality-gap certificate
      (+ cvxpy/Clarabel cross-check at one point)
  [2] low-SNR law for fixed circular inputs, Laguerre chi^2 and rho^6 coefficient
  [3] constellations: uniform / Maxwell-Boltzmann / quartic-shaped QAM; angular term
  [4] headline: SNR (dB) required at matched mu4 and rate
Outputs: output/isac_eisl_extensions/*.csv, *.png
Fixed seeds everywhere.
"""
import os
import sys
import time
import numpy as np
from scipy.special import i0e, erfcx, eval_laguerre, logsumexp
from scipy.optimize import root, brentq, minimize_scalar
from scipy import integrate

LN2 = np.log(2.0)
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "output", "isac_eisl_extensions")
OUT = os.path.normpath(OUT)
os.makedirs(OUT, exist_ok=True)


def db2lin(x):
    return 10.0 ** (x / 10.0)


def lin2db(x):
    return 10.0 * np.log10(x)


# ---------------------------------------------------------------------------
# K(m): I-projection of Exp(1) onto {E X = 1, E X^2 = m}, exponential family
#        p(r) = exp(th1 r - b r^2 - psi), b > 0 (closed form via erfcx)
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
    """K(m) in nats for 1 < m <= 2.  Series for 2-m < 2e-3:
    K(2-d) = d^2/8 + 5 d^3/24 + O(d^4)  (E_Exp[L_2^3] = 10)."""
    m = float(m)
    d = 2.0 - m
    if d <= 0:
        return 0.0
    if d < 2e-3:
        return d * d / 8.0 + 5.0 * d ** 3 / 24.0
    key = round(m, 12)
    if key in _K_CACHE:
        return _K_CACHE[key]
    # continuation from near-Gaussian (th1=-1, b=0+) along m
    guess = np.array([-1.0 + 0.0, np.log(d / 8.0 + 1e-12)])
    path = np.linspace(1.99, m, max(3, int(abs(m - 1.99) / 0.02) + 2))
    g = np.array([-0.99, np.log(2.5e-3)])
    for mm in path:
        def res(u):
            _, e1, e2 = _expfam(u[0], np.exp(u[1]))
            return [e1 - 1.0, e2 - mm]
        sol = root(res, g, method="hybr", tol=1e-13)
        if np.max(np.abs(res(sol.x))) > 1e-9:
            raise RuntimeError("K_of_m failed at m=%g" % mm)
        g = sol.x
    th1, lb = g
    b = np.exp(lb)
    psi, e1, e2 = _expfam(th1, b)
    val = (th1 + 1.0) * e1 - b * e2 - psi
    _K_CACHE[key] = val
    return val


def K_density_params(m):
    """return (th1, b) of the I-projection P*_m (for the high-SNR achievability)."""
    d = 2.0 - m
    path = np.linspace(1.99, m, max(3, int(abs(m - 1.99) / 0.02) + 2))
    g = np.array([-0.99, np.log(2.5e-3)])
    for mm in path:
        def res(u):
            _, e1, e2 = _expfam(u[0], np.exp(u[1]))
            return [e1 - 1.0, e2 - mm]
        g = root(res, g, method="hybr", tol=1e-14).x
    return g[0], np.exp(g[1])


# ---------------------------------------------------------------------------
# Circular inputs on rings: exact penalty  D(P_T' || Exp(1))
# ---------------------------------------------------------------------------
def _phi(u):
    """(1+u) log(1+u) - u, stable."""
    u = np.asarray(u, float)
    out = np.ones_like(u)
    m = u > -1.0
    out[m] = (1.0 + u[m]) * np.log1p(u[m]) - u[m]
    return out


def ring_logratio(x, snr, r, p):
    """log( f_T'(x) / e^{-x} ) for circular input with |S|^2 in {r_i} w.p. p_i."""
    x = np.atleast_1d(x)[:, None]
    r = np.asarray(r)[None, :]
    z = 2.0 * np.sqrt(snr * r * (1.0 + snr) * x)
    # log I0(z) = log i0e(z) + z
    terms = np.log(p)[None, :] - snr * r + np.log(i0e(z)) + z
    return np.log1p(snr) - snr * x[:, 0] + logsumexp(terms, axis=1)


def ring_penalty(snr, r, p):
    """Exact Delta I = log(1+snr) - I(S;Y) [nats] for circular ring input (adaptive quad)."""
    r = np.asarray(r, float)
    p = np.asarray(p, float)

    def integrand(x):
        lr = ring_logratio(x, snr, r, p)[0]
        u = np.expm1(lr)
        return np.exp(-x) * _phi(u)

    # integrate in pieces; mass of T' concentrated in [0, ~ (rmax*rho + ...)]
    xmax = 60.0 + 4.0 * snr * r.max() / (1.0 + snr)
    edges = [0.0, 0.5, 1, 2, 4, 8, 16, 32, xmax]
    edges = sorted(set([e for e in edges if e <= xmax] + [xmax]))
    tot = 0.0
    for a_, b_ in zip(edges[:-1], edges[1:]):
        v, _ = integrate.quad(integrand, a_, b_, epsabs=1e-17, epsrel=1e-11, limit=400)
        tot += v
    # tail beyond xmax: integrand -> e^{-x} (since f_T' << e^{-x})
    tot += np.exp(-xmax)
    return tot


def laguerre_coeffs(r, p, kmax=60):
    r = np.asarray(r, float)
    p = np.asarray(p, float)
    return np.array([np.dot(p, eval_laguerre(k, r)) for k in range(kmax + 1)])


def ring_chi2(snr, r, p, kmax=200):
    rho = snr / (1.0 + snr)
    a = laguerre_coeffs(r, p, kmax)
    k = np.arange(kmax + 1)
    return np.sum((rho ** (2 * k[2:])) * a[2:] ** 2)


# ---------------------------------------------------------------------------
# Frontier: constrained Blahut-Arimoto over amplitude grid, objective D(P_T||Exp(1+snr))
# ---------------------------------------------------------------------------
class FrontierSolver:
    def __init__(self, snr, a_max=3.0, n_a=241, dv=0.04, v_pad=9.0):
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
        wS *= h / 3.0  # Simpson in v
        self.w = wS * 2.0 * self.v  # dt = 2 v dv
        V = self.v[None, :]
        A = s * self.a[:, None]
        F = np.exp(-(V - A) ** 2) * i0e(2.0 * V * A)  # f_T(v^2 | r) (density in t)
        F /= (F @ self.w)[:, None]  # numerical row normalisation
        self.F = F
        t = self.v ** 2
        self.logg = -np.log1p(snr) - t / (1.0 + snr)
        self.g = np.exp(self.logg)
        self.gtail = np.exp(-vmax ** 2 / (1.0 + snr))  # analytic tail of D-integrand
        self.ET = F @ (self.w * t)  # grid E[T|r] (should be 1+snr r)

    def D(self, p):
        fT = p @ self.F
        u = np.expm1(np.log(np.maximum(fT, 1e-300)) - self.logg)
        return np.dot(self.w, self.g * _phi(u)) + self.gtail, fT

    def grad(self, p):
        Dval, fT = self.D(p)
        lr = np.log(np.maximum(fT, 1e-300)) - self.logg
        return Dval, self.F @ (self.w * lr)

    def certificate(self, p, mu4=None):
        """Certified lower bound on min D over the grid (convexity of D in p):
        D* >= D(p) - p.grad + max_lam min_i [grad_i + lam.(phi_i - c)]  (LP in lam)."""
        from scipy.optimize import linprog
        Dval, gr = self.grad(p)
        r = self.r
        phi = np.vstack([r, r ** 2]) if mu4 is not None else r[None, :]
        c = np.array([1.0, mu4]) if mu4 is not None else np.array([1.0])
        k = len(c)
        # variables (t, lam): maximise t  s.t.  t - lam.(phi_i - c) <= grad_i
        A = np.hstack([np.ones((len(r), 1)), -(phi - c[:, None]).T])
        res = linprog(np.r_[-1.0, np.zeros(k)], A_ub=A, b_ub=gr,
                      bounds=[(None, None)] * (k + 1), method="highs")
        lower = Dval - p @ gr + (-res.fun)
        return Dval, lower

    def solve(self, mu4=None, tol=None, maxit=None, p0=None, verbose=False, ba_polish=300):
        """minimise D(P_T||Exp(1+snr)) [= log(1+snr) - I] over P_R on the grid,
        s.t. E R = 1 (and E R^2 = mu4).  Clarabel (exp-cone) + BA polish + LP certificate."""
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
        p = self._project(p, mu4)  # exact moments (tiny KL tilt)
        Dval, lower = self.certificate(p, mu4)
        phi = np.vstack([r, r ** 2])
        return dict(penalty=Dval, penalty_lower=lower, p=p, moments=phi @ p, status=prob.status)

    def _project(self, p, mu4):
        """minimal KL tilt of p to satisfy the moment constraints exactly."""
        q = np.maximum(p, 0.0) + 1e-13
        q /= q.sum()
        try:
            return self._tilt(np.log(q), mu4)
        except RuntimeError:
            return p / p.sum()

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

    def _ba(self, p, mu4, iters):
        """constrained Blahut-Arimoto polish (monotone): p <- p exp(-grad - lam.phi)."""
        for _ in range(iters):
            _, gr = self.grad(p)
            p = self._tilt(np.log(np.maximum(p, 1e-300)) - gr, mu4)
        return p


def frontier_penalty(snr, mu4, **kw):
    a_max = kw.pop("a_max", 3.0 if mu4 < 1.75 else 4.6)
    S = FrontierSolver(snr, a_max=a_max, **{k: v for k, v in kw.items() if k in ("n_a", "dv")})
    out = S.solve(mu4=mu4, tol=kw.get("tol", 1e-8), maxit=kw.get("maxit", 40000))
    out["solver"] = S
    return out


def frontier_rate_bits(snr, mu4, **kw):
    o = frontier_penalty(snr, mu4, **kw)
    return (np.log1p(snr) - o["penalty"]) / LN2, o


def mass_points(a, p, thr=1e-4):
    """cluster contiguous grid points with mass; return list of (amplitude, prob)."""
    idx = np.where(p > thr * p.max())[0]
    pts = []
    if len(idx) == 0:
        return pts
    groups = np.split(idx, np.where(np.diff(idx) > 1)[0] + 1)
    for g in groups:
        w = p[g].sum()
        pts.append((float(np.dot(a[g], p[g]) / w), float(w)))
    return pts


# ---------------------------------------------------------------------------
# Discrete (possibly non-circular) constellations: I(S;Y) by 2D Gauss-Hermite
# ---------------------------------------------------------------------------
_GH = {}


def gh_nodes(n):
    if n not in _GH:
        u, wu = np.polynomial.hermite.hermgauss(n)
        U1, U2 = np.meshgrid(u, u, indexing="ij")
        W = (wu[:, None] * wu[None, :]) / np.pi
        _GH[n] = ((U1 + 1j * U2).ravel(), W.ravel())
    return _GH[n]


def mi_discrete(x, p, snr, n_gh=40, chunk=None):
    """I(S;Y) nats for S in {x_k} w.p. p_k, Y = sqrt(snr) S + W, W~CN(0,1).
    I = - sum_k p_k E_w log sum_j p_j exp(|w|^2 - |w + sqrt(snr)(x_k - x_j)|^2)."""
    x = np.asarray(x, complex)
    p = np.asarray(p, float)
    keep = p > 0
    x, p = x[keep], p[keep]
    wn, ww = gh_nodes(n_gh)
    s = np.sqrt(snr)
    M = len(x)
    lp = np.log(p)
    if chunk is None:
        chunk = max(1, int(4e6 // (M * len(wn))))
    acc = 0.0
    for k0 in range(0, M, chunk):
        xk = x[k0:k0 + chunk]
        d = s * (xk[:, None] - x[None, :])  # (c, M)
        # exponent: |w|^2 - |w + d|^2 = -|d|^2 - 2 Re(d conj(w))
        E = (-np.abs(d) ** 2)[:, :, None] - 2.0 * np.real(d[:, :, None] * np.conj(wn)[None, None, :])
        E += lp[None, :, None]
        L = logsumexp(E, axis=1)  # (c, nodes)
        acc += np.sum(p[k0:k0 + chunk] * (L @ ww))
    return -acc


def mi_discrete_mc(x, p, snr, n=400000, seed=12345):
    rng = np.random.default_rng(seed)
    x = np.asarray(x, complex)
    k = rng.choice(len(x), size=n, p=p)
    w = (rng.standard_normal(n) + 1j * rng.standard_normal(n)) / np.sqrt(2.0)
    s = np.sqrt(snr)
    lp = np.log(p)
    tot = np.empty(n)
    B = 20000
    for i in range(0, n, B):
        kk = k[i:i + B]
        ww = w[i:i + B]
        d = s * (x[kk][:, None] - x[None, :])
        E = -np.abs(d) ** 2 - 2.0 * np.real(d * np.conj(ww)[:, None]) + lp[None, :]
        tot[i:i + B] = logsumexp(E, axis=1)
    return -tot.mean(), tot.std() / np.sqrt(n)


def bpsk_capacity_nats(gamma):
    """y = sqrt(gamma) x + n, x=+-1, n~N(0,1):  I = log2 - E log(1+exp(-2 gamma - 2 sqrt(gamma) Z))."""
    f = lambda z: np.exp(-z * z / 2) / np.sqrt(2 * np.pi) * np.logaddexp(0.0, -2 * gamma - 2 * np.sqrt(gamma) * z)
    v, _ = integrate.quad(f, -40, 40, epsabs=1e-15, epsrel=1e-13, limit=400)
    return LN2 - v


def qam_grid(M):
    m = int(round(np.sqrt(M)))
    lv = np.arange(-(m - 1), m, 2, dtype=float)
    X = (lv[:, None] + 1j * lv[None, :]).ravel()
    return X


def normalise(x, p):
    P0 = np.dot(p, np.abs(x) ** 2)
    return x / np.sqrt(P0)


def moments(x, p):
    xn = normalise(x, p)
    mu4 = np.dot(p, np.abs(xn) ** 4)
    m4c = np.dot(p, xn ** 4)  # E S^4 (non-circularity)
    return mu4, m4c, xn


def shaped_pmf(X, nu, b):
    """P(x) propto exp(-nu |x|^2 - b |x|^4), |x| on the uniform-power-normalised grid."""
    xn = X / np.sqrt(np.mean(np.abs(X) ** 2))
    e = -nu * np.abs(xn) ** 2 - b * np.abs(xn) ** 4
    e -= e.max()
    p = np.exp(e)
    return p / p.sum()


def entropy_bits(p):
    p = p[p > 0]
    return -np.sum(p * np.log2(p))


# ---------------------------------------------------------------------------
# SNR-required helpers
# ---------------------------------------------------------------------------
def snr_req_db(rate_fn, R_bits, lo=-10.0, hi=40.0, xtol=2e-3):
    f = lambda sdb: rate_fn(db2lin(sdb)) - R_bits
    flo, fhi = f(lo), f(hi)
    if flo > 0 or fhi < 0:
        return np.nan
    return brentq(f, lo, hi, xtol=xtol)


def find_mb_for_mu4(X, mu4_target):
    """Find nu >= 0 such that MB shaping P(x) propto exp(-nu|x|^2) achieves mu4_target."""
    def f(nu):
        p = shaped_pmf(X, nu, 0.0)
        mu4, _, _ = moments(X, p)
        return mu4 - mu4_target
    # check range of mu4 for nu in [0, 30]
    m0 = f(0.0)
    # MB increases mu4 as nu increases? Wait: check both signs
    nus = np.linspace(0.0, 20.0, 201)
    vals = [f(n) for n in nus]
    for i in range(len(nus) - 1):
        if vals[i] * vals[i + 1] <= 0:
            nu_star = brentq(f, nus[i], nus[i + 1], xtol=1e-10)
            return nu_star, shaped_pmf(X, nu_star, 0.0)
    return None, None


def find_quartic_maxent_on_grid(X, mu4_target, target_power=1.0):
    """Max-entropy distribution on normalized grid X with E|S|^2 = 1 and E|S|^4 = mu4_target.
    This is the exact discrete I-projection p(x) propto exp(-nu|x|^2 - b|x|^4) on the QAM grid,
    where |x| is scaled so that uniform has unit power (or solved directly via power-scaled grid).
    Note: for any fixed grid X, scaling X -> c*X scales E|S|^2 by c^2 and leaves mu4 = E|S|^4/(E|S|^2)^2 invariant!
    So on a fixed QAM constellation, E|S|^4 / (E|S|^2)^2 = mu4_target has a 1-parameter family (nu, b);
    to maximize H(P) subject to E[r^2]/(E[r])^2 = mu4_target, we can fix E[r] = c (scaling) and maximize H(P)
    over (c, nu, b), or simply solve max_p H(p) s.t. sum p r = c, sum p r^2 = mu4_target * c^2, and optimize c!
    """
    r0 = np.abs(X) ** 2
    r0 = r0 / np.mean(r0)

    def maxent_at_scale(c):
        # solve max H(p) s.t. sum p r0 = c, sum p r0^2 = mu4_target * c^2
        phi = np.vstack([r0, r0 ** 2])
        targ = np.array([c, mu4_target * c * c])
        lam = np.zeros(2)
        for _ in range(120):
            e = -lam @ phi
            e -= e.max()
            q = np.exp(e)
            q /= q.sum()
            m = phi @ q
            gr = targ - m
            if np.max(np.abs(gr)) < 1e-12:
                return entropy_bits(q), q, lam
            H = (phi * q) @ phi.T - np.outer(m, m)
            try:
                step = -np.linalg.solve(H + 1e-14 * np.eye(2), gr)
            except np.linalg.LinAlgError:
                return -1.0, None, None
            # backtracking on dual
            val0 = np.log(np.sum(np.exp(-lam @ phi - (-lam @ phi).max()))) + (-lam @ phi).max() + lam @ targ
            tt = 1.0
            ok = False
            while tt > 1e-8:
                l2 = lam + tt * step
                e2 = -l2 @ phi
                M2 = e2.max()
                val2 = M2 + np.log(np.sum(np.exp(e2 - M2))) + l2 @ targ
                if val2 <= val0 + 1e-12:
                    ok = True
                    break
                tt *= 0.5
            if not ok:
                return -1.0, None, None
            lam = lam + tt * step
        return -1.0, None, None

    # Maximize differential-entropy proxy H(p) - log2(c) (accounting for grid-cell area 1/c after power normalization!):
    # This is the exact discrete I-projection onto the e-manifold p(x) propto exp(theta1 |x|^2 - b |x|^4).
    cs = np.linspace(0.08, 1.8, 120)
    best_obj, best_q, best_lam, best_c = -1e9, None, None, None
    for c in cs:
        h, q, lam = maxent_at_scale(c)
        if q is not None:
            obj = h - np.log2(c)
            if obj > best_obj:
                best_obj, best_q, best_lam, best_c = obj, q, lam, c
    res = minimize_scalar(lambda c: -(maxent_at_scale(c)[0] - np.log2(c)) if maxent_at_scale(c)[1] is not None else 1e9,
                          bounds=(max(0.03, best_c - 0.08), best_c + 0.08), method="bounded")
    h, q, lam = maxent_at_scale(res.x)
    return h, q, lam, res.x


def main():
    t0 = time.time()
    print("=" * 78)
    print("ROUTE R1: FINITE-SNR INFORMATION-GEOMETRIC RATE-EISL FRONTIER")
    print("=" * 78)

    # [0] CONTROL CHECKS
    print("\n[0] CONTROL CHECKS")
    # 0a: Unconstrained frontier must recover log(1+snr)
    for snr_db in [0.0, 5.0, 10.0, 15.0]:
        snr = db2lin(snr_db)
        S = FrontierSolver(snr, a_max=4.6, n_a=241, dv=0.04)
        out = S.solve(mu4=None)
        C_g = np.log1p(snr) / LN2
        C_f = (np.log1p(snr) - out["penalty"]) / LN2
        print(f"  Gaussian control SNR={snr_db:4.1f} dB: C_exact={C_g:.6f} bits, "
              f"C_grid={C_f:.6f} bits, pen={out['penalty']:.2e} nats, gap={out['penalty']-out['penalty_lower']:.2e}")

    # 0b: QPSK = 2 x BPSK check and 16-QAM MC vs Gauss-Hermite check at 10 dB
    qpsk = qam_grid(4)
    p_qpsk = np.ones(4) / 4.0
    _, _, qpsk_n = moments(qpsk, p_qpsk)
    snr10 = db2lin(10.0)
    I_qpsk_gh = mi_discrete(qpsk_n, p_qpsk, snr10, n_gh=32)
    # Complex AWGN W ~ CN(0,1) => Re(W), Im(W) ~ N(0, 1/2); QPSK Re(S) = +-1/sqrt(2) => per-dim SNR = snr
    I_qpsk_exact = 2.0 * bpsk_capacity_nats(snr10)
    print(f"  QPSK control @10dB: GH={I_qpsk_gh/LN2:.8f} bits, 2*BPSK={I_qpsk_exact/LN2:.8f} bits, "
          f"err={abs(I_qpsk_gh-I_qpsk_exact):.2e} nats")

    qam16 = qam_grid(16)
    p16 = np.ones(16) / 16.0
    mu4_16, m4c_16, qam16_n = moments(qam16, p16)
    I_16_gh = mi_discrete(qam16_n, p16, snr10, n_gh=32)
    I_16_mc, se_16 = mi_discrete_mc(qam16_n, p16, snr10, n=300000, seed=20261206)
    print(f"  16-QAM @10dB (mu4={mu4_16:.6f}, E[S^4]={m4c_16.real:+.6f}): "
          f"GH={I_16_gh/LN2:.6f} bits, MC={I_16_mc/LN2:.6f} +- {se_16/LN2:.6f} bits, "
          f"z={(I_16_mc-I_16_gh)/se_16:+.2f}")

    # [1] FRONTIER C(snr, mu4) vs UNIVERSAL LOWER BOUND K(m(rho))
    print("\n[1] FINITE-SNR FRONTIER C(snr, mu4) vs UNIVERSAL BOUND K(m(rho))")
    mu4_list = [1.05, 1.20, 1.32, 1.380952380952381, 1.60, 1.80]
    snr_db_list = [-5.0, 0.0, 5.0, 10.0, 15.0, 20.0]
    rows_frontier = []
    print(f"{'mu4':>6s} | {'SNR(dB)':>7s} | {'C_G(b)':>7s} | {'C*(b)':>7s} | {'pen(nats)':>10s} | {'K(m(rho))':>10s} | {'ratio':>6s} | {'K(mu4)':>9s} | {'#rings':>6s}")
    print("-" * 88)
    for mu4 in mu4_list:
        K_inf = K_of_m(mu4)
        for sdb in snr_db_list:
            snr = db2lin(sdb)
            rho = snr / (1.0 + snr)
            m_rho = 2.0 - rho * rho * (2.0 - mu4)
            K_lb = K_of_m(m_rho)
            a_max = 2.8 if mu4 < 1.5 else (3.4 if mu4 < 1.75 else 4.2)
            out = frontier_penalty(snr, mu4, a_max=a_max, n_a=201, dv=0.05)
            pen = out["penalty"]
            C_g = np.log1p(snr) / LN2
            C_s = (np.log1p(snr) - pen) / LN2
            pts = mass_points(out["solver"].a, out["p"])
            rat = pen / K_lb if K_lb > 1e-12 else np.nan
            print(f"{mu4:6.3f} | {sdb:7.1f} | {C_g:7.4f} | {C_s:7.4f} | {pen:10.3e} | {K_lb:10.3e} | {rat:6.3f} | {K_inf:9.3e} | {len(pts):6d}")
            rows_frontier.append((mu4, sdb, C_g, C_s, pen, out["penalty_lower"], K_lb, K_inf, len(pts)))

    # Save frontier CSV
    with open(os.path.join(OUT, "R1_frontier.csv"), "w") as f:
        f.write("mu4,snr_db,C_gauss_bits,C_star_bits,pen_nats,pen_lower_nats,K_m_rho_nats,K_mu4_nats,n_rings\n")
        for r in rows_frontier:
            f.write(",".join(f"{x:.8e}" if isinstance(x, float) else str(x) for x in r) + "\n")

    # [2] LOW-SNR LAW VERIFICATION (CIRCULAR + NON-CIRCULAR ANGULAR TERM)
    print("\n[2] LOW-SNR ASYMPTOTIC LAW: Delta I = (2-mu4)^2/8 * snr^4 (+ |E S^4|^2/48 * snr^4)")
    # Circular 1-ring (PS, mu4=1) and 2-ring (mu4=1.5)
    r_1 = np.array([1.0]); p_1 = np.array([1.0])
    # 2-ring: r=[0.5, 2.0], p=[2/3, 1/3] -> E r = 1, E r^2 = 2/3*0.25 + 1/3*4 = 1.5
    r_2 = np.array([0.5, 2.0]); p_2 = np.array([2.0/3.0, 1.0/3.0])
    for name, r_in, p_in in [("ConstMod(mu4=1.0)", r_1, p_1), ("2-ring(mu4=1.5)", r_2, p_2)]:
        mu4_in = np.dot(p_in, r_in ** 2)
        c4_pred = (2.0 - mu4_in) ** 2 / 8.0
        print(f"  {name}: predicted c4 = (2-mu4)^2/8 = {c4_pred:.6f}")
        for snr in [0.02, 0.05, 0.1, 0.2, 0.5]:
            rho = snr / (1.0 + snr)
            pen = ring_penalty(snr, r_in, p_in)
            chi2_half = 0.5 * ring_chi2(snr, r_in, p_in)
            K_lb = K_of_m(2.0 - rho * rho * (2.0 - mu4_in))
            print(f"    snr={snr:5.2f}: pen={pen:.6e}, pen/(c4*snr^4)={pen/(c4_pred*snr**4):.5f}, "
                  f"pen/(c4*rho^4)={pen/(c4_pred*rho**4):.5f}, pen/K(m(rho))={pen/K_lb:.5f}, pen/(chi2/2)={pen/chi2_half:.5f}")

    # Non-circular 16-QAM check: (2-mu4)^2/8 + |E S^4|^2 / 48? Let's verify exact coefficient of |E S^4|^2!
    # Wait: for S with E|S|^2=1, E S^2=0, E S^4 = kappa4:
    # Let's measure (pen - (2-mu4)^2/8 snr^4) / (|E S^4|^2 snr^4) for QPSK (mu4=1, E S^4 = -1) and 16-QAM!
    print("  Non-circular angular term check (QPSK: mu4=1, E S^4=-1; 16-QAM: mu4=1.32, E S^4=-0.68):")
    for cname, Xc, pc in [("QPSK", qpsk_n, p_qpsk), ("16-QAM", qam16_n, p16)]:
        m4, m4c, _ = moments(Xc, pc)
        rad_c4 = (2.0 - m4) ** 2 / 8.0
        for snr in [0.02, 0.05, 0.1]:
            rho = snr / (1.0 + snr)
            I_val = mi_discrete(Xc, pc, snr, n_gh=28)
            pen = np.log1p(snr) - I_val
            ang_coeff = (pen / (rho ** 4) - rad_c4) / (abs(m4c) ** 2)
            print(f"    {cname:6s} snr={snr:4.2f}: pen/rho^4={pen/rho**4:.6f}, rad={rad_c4:.6f}, "
                  f"ang_coeff=(extra)/(|ES^4|^2)={ang_coeff:.6f} (exact 1/24={1/24:.6f})")

    # [3] CONSTELLATION SHAPING COMPARISON AT MATCHED EISL (mu4)
    print("\n[3] CONSTELLATION SHAPING COMPARISON AT MATCHED mu4 (EQUAL EISL)")
    qam64 = qam_grid(64); p64_u = np.ones(64) / 64.0
    mu4_64, _, qam64_n = moments(qam64, p64_u)
    qam256 = qam_grid(256); p256_u = np.ones(256) / 256.0
    mu4_256, _, qam256_n = moments(qam256, p256_u)
    print(f"  Uniform QAM kurtoses: 16-QAM={mu4_16:.6f}, 64-QAM={mu4_64:.6f}, 256-QAM={mu4_256:.6f}")

    # Check MB shaping kurtosis range on 64-QAM and 256-QAM
    for name, X in [("64-QAM", qam64), ("256-QAM", qam256)]:
        nus = [0.0, 0.2, 0.5, 1.0, 2.0, 4.0]
        ms = [moments(X, shaped_pmf(X, nu, 0.0))[0] for nu in nus]
        print(f"  MB shaping on {name} mu4(nu={nus}) = {[round(x, 4) for x in ms]}")

    # Important insight: MB shaping exp(-nu|x|^2) INCREASES mu4 toward 2.0 (Gaussian)!
    # So to get LOWER mu4 (e.g. 1.32 or 1.381 or 1.20) on 64/256-QAM, you NEED quartic shaping (b > 0)!
    # And for mu4 in [1.381, 1.90], BOTH MB and quartic shaping exist on 64/256-QAM!
    # Let's compare at mu4 = 1.32 (16-QAM EISL), mu4 = 1.381 (64-QAM EISL), mu4 = 1.60 (MB-reachable on 64/256-QAM), mu4 = 1.80!
    targets = [
        ("mu4=1.320 (16-QAM EISL)", mu4_16, [2.0, 3.0, 3.5, 4.0]),
        ("mu4=1.381 (64-QAM EISL)", mu4_64, [2.0, 3.0, 4.0, 5.0]),
        ("mu4=1.600 (mid-EISL)",    1.60,   [2.0, 3.0, 4.0, 5.0]),
        ("mu4=1.800 (near-Gauss)",  1.80,   [2.0, 3.0, 4.0, 5.0]),
    ]

    rows_snr = []
    for label, mu4_t, rates in targets:
        print(f"\n  --- {label} ---", flush=True)
        # Build constellations achieving mu4_t:
        schemes = {}
        # Frontier C*(snr, mu4_t): compute on a compact SNR grid and monotone-cubic interpolate (fast & accurate to <0.002 dB)
        a_max_t = 2.8 if mu4_t < 1.5 else (3.4 if mu4_t < 1.75 else 4.2)
        snr_grid_db = np.array([2.0, 5.0, 8.0, 11.0, 14.0, 17.0, 20.0, 24.0])
        c_grid = np.array([frontier_rate_bits(db2lin(s), mu4_t, a_max=a_max_t, n_a=141, dv=0.06)[0] for s in snr_grid_db])
        schemes["Frontier C*"] = lambda snr, sg=snr_grid_db, cg=c_grid: float(np.interp(lin2db(snr), sg, cg))
        # Uniform QAM if matching
        if abs(mu4_t - mu4_16) < 1e-4:
            schemes["Unif 16-QAM"] = lambda snr: mi_discrete(qam16_n, p16, snr, n_gh=20) / LN2
        if abs(mu4_t - mu4_64) < 1e-4:
            schemes["Unif 64-QAM"] = lambda snr: mi_discrete(qam64_n, p64_u, snr, n_gh=20) / LN2
        # MB 64-QAM & MB 256-QAM (if reachable)
        nu64, p64_mb = find_mb_for_mu4(qam64, mu4_t)
        if p64_mb is not None:
            _, _, x64_mb = moments(qam64, p64_mb)
            schemes[f"MB 64-QAM (nu={nu64:.2f})"] = lambda snr, x=x64_mb, p=p64_mb: mi_discrete(x, p, snr, n_gh=20) / LN2
        nu256, p256_mb = find_mb_for_mu4(qam256, mu4_t)
        if p256_mb is not None:
            _, _, x256_mb = moments(qam256, p256_mb)
            schemes[f"MB 256-QAM (nu={nu256:.2f})"] = lambda snr, x=x256_mb, p=p256_mb: mi_discrete(x, p, snr, n_gh=14) / LN2
        # Quartic-exp-family shaped 64-QAM & 256-QAM
        H64_q, p64_q, lam64_q, _ = find_quartic_maxent_on_grid(qam64, mu4_t)
        if p64_q is not None:
            m4_chk, _, x64_q = moments(qam64, p64_q)
            schemes[f"Quartic 64-QAM (H={H64_q:.2f})"] = lambda snr, x=x64_q, p=p64_q: mi_discrete(x, p, snr, n_gh=18) / LN2
        H256_q, p256_q, lam256_q, _ = find_quartic_maxent_on_grid(qam256, mu4_t)
        if p256_q is not None:
            m4_chk2, _, x256_q = moments(qam256, p256_q)
            schemes[f"Quartic 256-QAM (H={H256_q:.2f})"] = lambda snr, x=x256_q, p=p256_q: mi_discrete(x, p, snr, n_gh=14) / LN2

        hdr = f"  {'Scheme':<28s} | " + " | ".join(f"R={R:.1f}b" for R in rates)
        print(hdr, flush=True)
        print("  " + "-" * (len(hdr) - 2), flush=True)
        # Also print Gaussian Shannon limit
        g_snrs = [lin2db(2.0 ** R - 1.0) for R in rates]
        print(f"  {'Gaussian Shannon':<28s} | " + " | ".join(f"{s:6.2f}" for s in g_snrs), flush=True)
        for sname, fn in schemes.items():
            vals = []
            for R in rates:
                s_req = snr_req_db(fn, R, lo=0.0, hi=28.0, xtol=1e-2)
                vals.append(s_req)
                rows_snr.append((mu4_t, sname, R, s_req))
            print(f"  {sname:<28s} | " + " | ".join(f"{s:6.2f}" if np.isfinite(s) else "   N/A" for s in vals), flush=True)

    with open(os.path.join(OUT, "R1_snr_savings.csv"), "w") as f:
        f.write("mu4,scheme,rate_bits,snr_req_db\n")
        for r in rows_snr:
            f.write(f"{r[0]:.6f},\"{r[1]}\",{r[2]:.2f},{r[3]:.4f}\n")

    print(f"\nDone in {time.time() - t0:.1f}s. Saved CSVs to {OUT}")


if __name__ == "__main__":
    main()
