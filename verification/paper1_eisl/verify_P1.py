"""
Symbolic and numerical verification for Theorem 3(4) (Low-SNR Mutual Information Expansion).
Verifies:
  1. Complex Hermite polynomials H_{p,q}(z, z*) and exact Mehler kernel expansion up to r^8.
  2. Exact L^2(CN(0,1)) orthogonality and inner products.
  3. Exact expressions for g_2(z), g_3(z), E[g_2 g_3] = 0, and (1/2) E[g_2^2] = (2-mu_4)^2/8 + |E[S^4]|^2/24.
  4. High-precision 2D Gauss-Hermite numerical verification across 5 constellations
     (QPSK, 8-PSK, 16-QAM, complex-E[S^4] 4-fold constellation, continuous disk),
     confirming exact rho^4 coefficient and O(rho^6) residual scaling.
"""

import math
import numpy as np
import sympy as sp
from numpy.polynomial.hermite import hermgauss


def complex_hermite(p: int, q: int, z, zb):
    """Complex Hermite polynomial H_{p,q}(z, zb) = sum_{k=0}^{min(p,q)} (-1)^k k! C(p,k) C(q,k) z^{p-k} zb^{q-k}."""
    res = sp.Integer(0)
    for k in range(min(p, q) + 1):
        res += ((-1) ** k) * sp.factorial(k) * sp.binomial(p, k) * sp.binomial(q, k) * (z ** (p - k)) * (zb ** (q - k))
    return sp.expand(res)


def cn01_expectation(poly, z, zb):
    """Exact expectation E_{Z ~ CN(0,1)}[poly(Z, Z*)] using E[Z^a (Z*)^b] = a! delta_{a,b}."""
    p = sp.Poly(sp.expand(poly), z, zb)
    total = sp.Integer(0)
    for (a, b), coeff in p.terms():
        if a == b:
            total += coeff * sp.factorial(a)
    return sp.simplify(total)


def run_symbolic_checks():
    print("=" * 72)
    print("PART 1: SYMBOLIC VERIFICATION (SymPy)")
    print("=" * 72)

    z, zb, s, sb, r = sp.symbols("z zb s sb r")

    # 1. Verify Mehler kernel expansion up to r^8 (i.e. rho^4)
    # K_rho(z, s) = (1/(1-r^2)) * exp((r*(z*sb + zb*s) - r^2*(z*zb + s*sb)) / (1 - r^2))
    K_expr = (1 / (1 - r**2)) * sp.exp((r * (z * sb + zb * s) - r**2 * (z * zb + s * sb)) / (1 - r**2))
    K_series = sp.series(K_expr, r, 0, 9).removeO()

    mehler_partial = sp.Integer(0)
    for n in range(9):
        term_n = sp.Integer(0)
        for p in range(n + 1):
            q = n - p
            term_n += complex_hermite(p, q, z, zb) * complex_hermite(q, p, s, sb) / (sp.factorial(p) * sp.factorial(q))
        mehler_partial += (r ** n) * term_n

    diff_mehler = sp.expand(K_series - mehler_partial)
    assert diff_mehler == 0, f"Mehler mismatch: {diff_mehler}"
    print("[PASS] Mehler kernel Taylor expansion matches complex Hermite series identically through r^8 (rho^4).")

    # 2. Verify L^2(CN(0,1)) orthogonality E[H_{p,q}(Z,Z*) H_{q',p'}(Z,Z*)] = p! q! delta_{p,p'} delta_{q,q'}
    # Note: conjugate of H_{p',q'}(z, zb) is H_{q',p'}(z, zb)
    for p1 in range(7):
        for q1 in range(7 - p1):
            H1 = complex_hermite(p1, q1, z, zb)
            for p2 in range(7):
                for q2 in range(7 - p2):
                    H2_conj = complex_hermite(q2, p2, z, zb)
                    val = cn01_expectation(H1 * H2_conj, z, zb)
                    expected = sp.factorial(p1) * sp.factorial(q1) if (p1 == p2 and q1 == q2) else 0
                    assert val == expected, f"Orthogonality failed at ({p1},{q1}),({p2},{q2}): got {val}, expected {expected}"
    print("[PASS] Complex Hermite L^2(CN(0,1)) orthogonality verified for all p+q <= 6.")

    # 3. Compute g_2(z) and g_3(z) under E[|S|^2] = 1 and 4-fold symmetry (E[S^a (S*)^b] = 0 if 4 !| (a-b))
    mu4, mu6 = sp.symbols("mu4 mu6", real=True)
    m4, m4b = sp.symbols("m4 m4b")  # E[S^4], E[(S*)^4]
    m4_2, m4b_2 = sp.symbols("m4_2 m4b_2")  # E[|S|^2 S^4], E[|S|^2 (S*)^4]

    def E_S(poly_s):
        """Expectation over S with E[|S|^2]=1 and 4-fold symmetry."""
        p = sp.Poly(sp.expand(poly_s), s, sb)
        total = sp.Integer(0)
        for (a, b), coeff in p.terms():
            if (a - b) % 4 != 0:
                continue
            if (a, b) == (0, 0):
                total += coeff
            elif (a, b) == (1, 1):
                total += coeff * 1
            elif (a, b) == (2, 2):
                total += coeff * mu4
            elif (a, b) == (4, 0):
                total += coeff * m4
            elif (a, b) == (0, 4):
                total += coeff * m4b
            elif (a, b) == (3, 3):
                total += coeff * mu6
            elif (a, b) == (5, 1):
                total += coeff * m4_2
            elif (a, b) == (1, 5):
                total += coeff * m4b_2
            else:
                raise ValueError(f"Unexpected moment ({a}, {b})")
        return sp.expand(total)

    coeffs_r = {}
    for n in range(7):
        coeff_n = sp.Integer(0)
        for p in range(n + 1):
            q = n - p
            coeff_n += complex_hermite(p, q, z, zb) * E_S(complex_hermite(q, p, s, sb)) / (sp.factorial(p) * sp.factorial(q))
        coeffs_r[n] = sp.expand(coeff_n)

    assert coeffs_r[0] == 1
    assert coeffs_r[1] == 0
    assert coeffs_r[2] == 0
    assert coeffs_r[3] == 0
    assert coeffs_r[5] == 0
    print("[PASS] Under E[|S|^2]=1 and 4-fold symmetry: coeff(r^0)=1, coeff(r^1)=coeff(r^2)=coeff(r^3)=coeff(r^5)=0.")

    g2 = coeffs_r[4]
    g3 = coeffs_r[6]
    print(f"       g2(z) = {sp.factor(g2)}")

    # Check E[g2] = 0, E[g3] = 0, E[g2 * g3] = 0, and (1/2) E[g2^2]
    Eg2 = cn01_expectation(g2, z, zb)
    Eg3 = cn01_expectation(g3, z, zb)
    Eg2g3 = cn01_expectation(g2 * g3, z, zb)
    half_Eg2_sq = sp.simplify(sp.Rational(1, 2) * cn01_expectation(g2 * g2, z, zb))
    target = (2 - mu4) ** 2 / 8 + m4 * m4b / 24

    assert Eg2 == 0, f"E[g2] != 0: {Eg2}"
    assert Eg3 == 0, f"E[g3] != 0: {Eg3}"
    assert Eg2g3 == 0, f"E[g2*g3] != 0: {Eg2g3}"
    assert sp.simplify(half_Eg2_sq - target) == 0, f"Mismatch: {half_Eg2_sq} vs {target}"

    print("[PASS] E[g2(Z)] = 0, E[g3(Z)] = 0, E[g2(Z)*g3(Z)] = 0 identically.")
    print(f"[PASS] (1/2) E[g2(Z)^2] = {half_Eg2_sq} == (2 - mu4)^2/8 + |E[S^4]|^2/24.")

    # 4. Verify elementary Taylor bound for psi(u) = (1+u)*log(1+u) - u on |u| <= 1/2
    # psi'''(t) = -1 / (1+t)^2, so on [-1/2, 1/2], |psi'''(t)| <= 4, hence |psi(u) - u^2/2| <= (4/6)|u|^3 = (2/3)|u|^3.
    u = sp.Symbol("u", real=True)
    psi = (1 + u) * sp.log(1 + u) - u
    d1 = sp.diff(psi, u)
    d2 = sp.diff(d1, u)
    d3 = sp.diff(d2, u)
    assert d1.subs(u, 0) == 0 and d2.subs(u, 0) == 1 and sp.simplify(d3 + 1 / (1 + u) ** 2) == 0
    print("[PASS] psi'(0)=0, psi''(0)=1, psi'''(u) = -1/(1+u)^2 => |psi(u) - u^2/2| <= (2/3)|u|^3 for |u| <= 1/2.")


def compute_kl_discrete(points: np.ndarray, probs: np.ndarray, gamma: float, n_gh: int = 40) -> float:
    """
    Compute D(P_Z || CN(0,1)) = E_{Z~CN(0,1)}[psi(L_rho(Z) - 1)]
    using 2D Gauss-Hermite quadrature on Z = (X + jY)/sqrt(2), X,Y ~ N(0,1).
    """
    rho = gamma / (1.0 + gamma)
    # 1D Gauss-Hermite for integral exp(-t^2) f(t) dt = sum w_i f(t_i)
    # For Z ~ CN(0,1), Re(Z) = t_x, Im(Z) = t_y with density (1/pi) exp(-(t_x^2 + t_y^2))!
    # So E[f(Z)] = (1/pi) sum_{i,k} w_i w_k f(t_i + j t_k).
    t, w = hermgauss(n_gh)
    zx = t[:, None]
    zy = t[None, :]
    z_grid = zx + 1j * zy  # shape (n_gh, n_gh)
    z_sq = zx**2 + zy**2

    # Compute L_rho(z) = (1/(1-rho)) * sum_m p_m exp((2*sqrt(rho)*Re(z* s_m) - rho*(|z|^2 + |s_m|^2))/(1-rho))
    inv_1mr = 1.0 / (1.0 - rho)
    sr = math.sqrt(rho)
    L = np.zeros_like(z_sq)
    for s_m, p_m in zip(points, probs):
        re_zs = zx * s_m.real + zy * s_m.imag
        s_sq = (s_m.real ** 2) + (s_m.imag ** 2)
        expo = (2.0 * sr * re_zs - rho * (z_sq + s_sq)) * inv_1mr
        L += p_m * np.exp(expo)
    L *= inv_1mr

    # Compute psi(L - 1) = L*log(L) - (L - 1) in a numerically stable way for L near 1:
    # u = L - 1; for |u| < 1e-4 use Taylor series u^2/2 - u^3/6 + u^4/12 - u^5/20 + u^6/30 - u^7/42
    u = L - 1.0
    psi_val = np.where(
        np.abs(u) < 1e-4,
        u**2 * (0.5 - u * (1.0 / 6.0 - u * (1.0 / 12.0 - u * (1.0 / 20.0 - u * (1.0 / 30.0 - u / 42.0))))),
        L * np.log(np.maximum(L, 1e-300)) - u,
    )
    W2D = np.outer(w, w) / math.pi
    return float(np.sum(W2D * psi_val))


def compute_kl_uniform_disk(gamma: float, n_r: int = 80, n_gh: int = 44) -> float:
    """
    Continuous 4-fold distribution: S uniform on disk |S| <= sqrt(2) (so E[|S|^2] = 1, mu_4 = 4/3, E[S^4] = 0).
    By circular symmetry of S, L_rho(z) depends only on |z|^2 = r^2:
      L_rho(r) = (1/(1-rho)) * exp(-rho*r^2/(1-rho)) * E_{|S|}[exp(-rho*|S|^2/(1-rho)) I_0(2*sqrt(rho)*r*|S|/(1-rho))]
    where |S|^2 ~ Uniform[0, 2].
    """
    from scipy.special import i0
    from numpy.polynomial.legendre import leggauss

    rho = gamma / (1.0 + gamma)
    inv_1mr = 1.0 / (1.0 - rho)
    sr = math.sqrt(rho)

    # Integrate |S|^2 = u in [0, 2] with Gauss-Legendre
    xg, wg = leggauss(n_r)
    u_nodes = xg + 1.0  # maps [-1, 1] -> [0, 2]
    u_weights = 0.5 * wg  # density 1/2 on [0, 2]
    s_abs = np.sqrt(u_nodes)

    # Integrate |Z|^2 = v ~ Exp(1) using Gauss-Laguerre
    from numpy.polynomial.laguerre import laggauss
    v_nodes, v_weights = laggauss(n_gh)
    r_z = np.sqrt(v_nodes)

    # L_rho(r_z)
    arg = 2.0 * sr * r_z[:, None] * s_abs[None, :] * inv_1mr
    expo = -rho * (v_nodes[:, None] + u_nodes[None, :]) * inv_1mr
    L = inv_1mr * np.sum(u_weights[None, :] * np.exp(expo) * i0(arg), axis=1)

    u = L - 1.0
    psi_val = np.where(
        np.abs(u) < 1e-4,
        u**2 * (0.5 - u * (1.0 / 6.0 - u * (1.0 / 12.0 - u * (1.0 / 20.0 - u * (1.0 / 30.0 - u / 42.0))))),
        L * np.log(np.maximum(L, 1e-300)) - u,
    )
    return float(np.sum(v_weights * psi_val))


def run_numerical_checks():
    print("\n" + "=" * 72)
    print("PART 2: HIGH-PRECISION NUMERICAL VERIFICATION (Gauss-Hermite)")
    print("=" * 72)

    constellations = []

    # 1. QPSK
    qpsk_pts = np.array([1, 1j, -1, -1j], dtype=np.complex128)
    constellations.append(("QPSK", qpsk_pts, np.full(4, 0.25)))

    # 2. 8-PSK
    psk8_pts = np.exp(1j * 2 * np.pi * np.arange(8) / 8)
    constellations.append(("8-PSK", psk8_pts, np.full(8, 1.0 / 8)))

    # 3. 16-QAM
    qam16_pts = np.array([a + 1j * b for a in (-3, -1, 1, 3) for b in (-3, -1, 1, 3)], dtype=np.complex128) / math.sqrt(10.0)
    constellations.append(("16-QAM", qam16_pts, np.full(16, 1.0 / 16)))

    # 4. Asymmetric 2-ring 4-fold constellation with complex E[S^4] (Im(E[S^4]) != 0)
    r1, r2 = 0.6, math.sqrt((2.0 - 0.36))  # average r^2 = (0.36 + 1.64)/2 = 1.0
    theta1, theta2 = 0.23, 0.71
    asym_pts = []
    for k in range(4):
        rot = (1j) ** k
        asym_pts.append(r1 * np.exp(1j * theta1) * rot)
        asym_pts.append(r2 * np.exp(1j * theta2) * rot)
    asym_pts = np.array(asym_pts, dtype=np.complex128)
    constellations.append(("Asym-4fold (complex E[S^4])", asym_pts, np.full(8, 1.0 / 8)))

    gammas = [0.005, 0.01, 0.02, 0.05]

    for name, pts, probs in constellations:
        # Verify assumptions
        p_norm = np.sum(probs * np.abs(pts) ** 2)
        m1 = np.sum(probs * pts)
        m2 = np.sum(probs * pts**2)
        mu4 = float(np.sum(probs * np.abs(pts) ** 4))
        m4 = complex(np.sum(probs * pts**4))
        assert abs(p_norm - 1.0) < 1e-12
        assert abs(m1) < 1e-12 and abs(m2) < 1e-12
        c4 = (2.0 - mu4) ** 2 / 8.0 + (abs(m4) ** 2) / 24.0

        print(f"\nConstellation: {name}")
        print(f"  mu4 = {mu4:.6f}, E[S^4] = {m4.real:+.6f}{m4.imag:+.6f}j, c4 = {c4:.8f}")
        rhos = []
        errs = []
        for g in gammas:
            rho = g / (1.0 + g)
            kl = compute_kl_discrete(pts, probs, g, n_gh=40)
            pred = c4 * (rho ** 4)
            err = abs(kl - pred)
            ratio = kl / pred
            rhos.append(rho)
            errs.append(err)
            print(f"  gamma={g:6.3f}, rho={rho:.6f}: KL={kl:.10e}, c4*rho^4={pred:.10e}, ratio={ratio:.8f}, |err|/rho^6={err/(rho**6):.4f}")
        # Fit log-log slope of error vs rho
        slope = np.polyfit(np.log(rhos), np.log(errs), 1)[0]
        print(f"  Empirical error slope d(log|err|)/d(log rho) = {slope:.3f} (expected ~6.0)")
        assert 5.8 < slope < 6.2, f"Unexpected slope {slope} for {name}"

    # 5. Continuous uniform disk |S| <= sqrt(2)
    mu4_disk = 4.0 / 3.0
    c4_disk = (2.0 - mu4_disk) ** 2 / 8.0  # = 1/18
    print(f"\nConstellation: Continuous Uniform Disk |S| <= sqrt(2)")
    print(f"  mu4 = {mu4_disk:.6f}, E[S^4] = 0, c4 = {c4_disk:.8f} (1/18)")
    rhos, errs = [], []
    for g in gammas:
        rho = g / (1.0 + g)
        kl = compute_kl_uniform_disk(g)
        pred = c4_disk * (rho ** 4)
        err = abs(kl - pred)
        rhos.append(rho)
        errs.append(err)
        print(f"  gamma={g:6.3f}, rho={rho:.6f}: KL={kl:.10e}, c4*rho^4={pred:.10e}, ratio={kl/pred:.8f}, |err|/rho^6={err/(rho**6):.4f}")
    slope = np.polyfit(np.log(rhos), np.log(errs), 1)[0]
    print(f"  Empirical error slope d(log|err|)/d(log rho) = {slope:.3f} (expected ~6.0)")
    assert 5.8 < slope < 6.2, f"Unexpected slope {slope} for uniform disk"

    print("\nALL SYMBOLIC AND NUMERICAL CHECKS PASSED.")


if __name__ == "__main__":
    run_symbolic_checks()
    run_numerical_checks()
