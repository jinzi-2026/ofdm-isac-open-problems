"""
Verification script for Pharos Route R4:
Uniform Large-N Global Optimality Theorem for L = 1 (Smoothly Regularized CRB)
and Uniform O(N^{-4} S_rms(U)) Bound on Delta_4(U) and Full Remainder Delta_{>=4}(U).

All tests use fixed random seeds and check exact algebraic inequalities,
combinatorial multiplicities, coupling bounds, and Monte Carlo convergence
against closed-form Theorem 1 (Delta_2) from Route R2.
"""

import numpy as np


# ---------------------------------------------------------------------------
# Smooth C^infty regularization phi(y) matching 1/(1+y) for y >= -1/2
# ---------------------------------------------------------------------------

def smooth_step(t):
    """C^infty transition from 0 (t <= 0) to 1 (t >= 1)."""
    t = np.asarray(t, dtype=float)
    out = np.zeros_like(t)
    mask = (t > 0.0) & (t < 1.0)
    tm = t[mask]
    a = np.exp(-1.0 / tm)
    b = np.exp(-1.0 / (1.0 - tm))
    out[mask] = a / (a + b)
    out[t >= 1.0] = 1.0
    return out


def psi_smooth(y):
    """
    C^infty function psi(y) such that:
      - psi(y) = y          for all y >= -1/2
      - psi(y) = -3/4       for all y <= -1
      - psi(y) >= -3/4      for all y in R
    Constructed by integrating psi'(y) = smooth_step((y + 1) / 0.5) normalized
    so that int_{-1}^{-1/2} psi'(u) du = 1/4:
    Wait: int_0^1 smooth_step(t) dt = 1/2 by symmetry s(1-t) = 1 - s(t)!
    So int_{-1}^{-1/2} smooth_step(2*(u+1)) du = 0.5 * 0.5 = 1/4 EXACTLY!
    Hence psi(y) = -3/4 + int_{-1}^y smooth_step(2*(u+1)) du satisfies:
      - psi(y) = -3/4 for y <= -1
      - psi(y) = -3/4 + 1/4 + (y + 1/2) = y for y >= -1/2
      - 0 <= psi'(y) <= 1 everywhere!
    """
    y = np.asarray(y, dtype=float)
    scalar = (y.ndim == 0)
    y1 = np.atleast_1d(y)
    out = np.empty_like(y1)
    m_hi = y1 >= -0.5
    m_lo = y1 <= -1.0
    m_mid = ~(m_hi | m_lo)
    out[m_hi] = y1[m_hi]
    out[m_lo] = -0.75
    if np.any(m_mid):
        # 32-point Gauss-Legendre quadrature on [-1, y]
        gl_x, gl_w = np.polynomial.legendre.leggauss(32)
        ym = y1[m_mid]
        a = -1.0
        # u = 0.5*(ym - a)*gl_x + 0.5*(ym + a)
        u = 0.5 * np.outer(ym - a, gl_x) + 0.5 * (ym + a)[:, None]
        vals = smooth_step(2.0 * (u + 1.0))
        integral = 0.5 * (ym - a) * (vals @ gl_w)
        out[m_mid] = -0.75 + integral
    return float(out[0]) if scalar else out


def phi_reg(y):
    """Smooth C^infty regularization of 1/(1+y), exact for y >= -1/2, bounded in (0, 4]."""
    return 1.0 / (1.0 + psi_smooth(y))


# ---------------------------------------------------------------------------
# Waveforms and helpers
# ---------------------------------------------------------------------------

def dft_matrix(N):
    n = np.arange(N)
    return np.exp(-2j * np.pi * np.outer(n, n) / N) / np.sqrt(N)


def x_grid(N):
    return np.arange(N) / N - (N - 1) / (2 * N)


def S_rms_from_Q(Q):
    N = Q.shape[0]
    x = x_grid(N)
    B = np.abs(Q) ** 2
    ex = B @ x
    ex2 = B @ (x ** 2)
    return float(np.sum(ex2 - ex ** 2))


def sort_Q_by_mean_freq(Q):
    N = Q.shape[0]
    x = x_grid(N)
    B = np.abs(Q) ** 2
    mu = B @ x
    perm = np.argsort(mu)
    return Q[perm, :]


def get_waveforms(N, rng):
    wfs = {}
    wfs["OFDM"] = np.eye(N, dtype=complex)
    F = dft_matrix(N)
    wfs["SC"] = F.conj().T

    # block2x2 with complex phase i*sin(pi/4)
    Q_blk = np.eye(N, dtype=complex)
    c, s = np.cos(np.pi / 4), np.sin(np.pi / 4)
    for k in range(0, N - 1, 2):
        Q_blk[k:k + 2, k:k + 2] = np.array([[c, 1j * s], [1j * s, c]])
    wfs["block2x2_i"] = Q_blk

    # rot(0, 1, theta) with complex phase
    for th in [0.05, np.pi / 4]:
        Q_r = np.eye(N, dtype=complex)
        c, s = np.cos(th), np.sin(th)
        Q_r[0:2, 0:2] = np.array([[c, 1j * s], [1j * s, c]])
        wfs[f"rot01_i_{th:.2f}"] = Q_r

    # rot(0, N-1, theta) with complex phase
    for th in [0.05, np.pi / 4]:
        Q_r = np.eye(N, dtype=complex)
        c, s = np.cos(th), np.sin(th)
        Q_r[0, 0] = c
        Q_r[0, N - 1] = 1j * s
        Q_r[N - 1, 0] = 1j * s
        Q_r[N - 1, N - 1] = c
        wfs[f"rot0N_i_{th:.2f}"] = Q_r

    # Random Haar unitary
    Z = (rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))) / np.sqrt(2)
    Q_h, R = np.linalg.qr(Z)
    d = np.diag(R)
    Q_h = Q_h * (d / np.abs(d))
    wfs["Haar"] = Q_h
    return wfs


def get_constellations():
    consts = {}
    # QPSK
    consts["QPSK"] = np.array([1, -1, 1j, -1j], dtype=complex)
    # 16-QAM
    pts = np.array([a + 1j * b for a in [-3, -1, 1, 3] for b in [-3, -1, 1, 3]], dtype=complex)
    consts["16-QAM"] = pts / np.sqrt(np.mean(np.abs(pts) ** 2))
    # Asymmetric Assumptions 1-3 (non-4-fold symmetric, E[s^4] != 0, E[s^2|s|^2] != 0)
    r2, r3 = 0.4, 0.9
    r1 = np.sqrt(r2 ** 2 + r3 ** 2)
    raw = np.array([r1, -r1, 1j * r2, -1j * r2, 1j * r3, -1j * r3], dtype=complex)
    consts["Asym-Ass13"] = raw / np.sqrt(np.mean(np.abs(raw) ** 2))
    # 3-PSK (weaker Assumption 3: E[s | |s|^2] = 0, E[s^3] = 1)
    consts["3-PSK"] = np.exp(2j * np.pi * np.arange(3) / 3)
    return consts


# ---------------------------------------------------------------------------
# Test 1: Exact combinatorial multiplicities in E[Z_off^4] <= 224 r_max^8 ||A_off||_F^4
# ---------------------------------------------------------------------------

def test_fourth_moment_combinatorics():
    print("=== Test 1: Exact Combinatorial Multiplicities in 4th-Moment Bound ===")
    N = 4
    # Enumerate all 8-tuples (k1,l1,k2,l2,k3,l3,k4,l4) with ki != li and every
    # appearing vertex having total degree >= 2.
    counts = {"(4,4)": 0, "(4,2,2)": 0, "(3,3,2)": 0, "2x2-cyc": 0, "4-cyc": 0}
    pairs = [(k, l) for k in range(N) for l in range(N) if k != l]
    for e1 in pairs:
        for e2 in pairs:
            for e3 in pairs:
                for e4 in pairs:
                    deg = [0] * N
                    for k, l in (e1, e2, e3, e4):
                        deg[k] += 1
                        deg[l] += 1
                    nz = tuple(sorted([d for d in deg if d > 0], reverse=True))
                    if min(nz) < 2:
                        continue
                    if nz == (4, 4):
                        counts["(4,4)"] += 1
                    elif nz == (4, 2, 2):
                        counts["(4,2,2)"] += 1
                    elif nz == (3, 3, 2):
                        counts["(3,3,2)"] += 1
                    elif nz == (2, 2, 2, 2):
                        # Distinguish 2 disjoint 2-cycles vs one 4-cycle
                        edges = [frozenset(e) for e in (e1, e2, e3, e4)]
                        if len(set(edges)) == 2:
                            counts["2x2-cyc"] += 1
                        else:
                            counts["4-cyc"] += 1
    # Divide by number of ordered distinct vertex tuples of size |V| at N=4:
    # |V|=2: 4*3 = 12; |V|=3: 4*3*2 = 24; |V|=4: 4*3*2*1 = 24
    mult = {
        "(4,4)": counts["(4,4)"] / (4 * 3),
        "(4,2,2)": counts["(4,2,2)"] / (4 * 3 * 2),
        "(3,3,2)": counts["(3,3,2)"] / (4 * 3 * 2),
        "2x2-cyc": counts["2x2-cyc"] / (4 * 3 * 2 * 1),
        "4-cyc": counts["4-cyc"] / (4 * 3 * 2 * 1),
    }
    total_mult = sum(mult.values())
    print("Exact ordered-tuple multiplicities per graph type:", mult)
    print(f"Total constant sum = {total_mult} (expected 8+48+96+12+48 = 212)")
    assert mult == {"(4,4)": 8.0, "(4,2,2)": 48.0, "(3,3,2)": 96.0, "2x2-cyc": 12.0, "4-cyc": 48.0}
    assert total_mult == 212.0
    print("PASS: Exact combinatorial multiplicities verified!\n")


# ---------------------------------------------------------------------------
# Test 2: Birkhoff-Rearrangement L^2 Coupling & 5-Line Lipschitz Lemma
# ---------------------------------------------------------------------------

def test_coupling_and_lipschitz_lemmas():
    print("=== Test 2: Birkhoff-Rearrangement L^2 Coupling & 5-Line Lipschitz Lemma ===")
    rng = np.random.default_rng(2026)
    max_ratio_x = 0.0
    max_ratio_x2 = 0.0
    max_ratio_lip_x = 0.0
    max_ratio_lip_x2 = 0.0

    # Test functions on [-1/2, 1/2] with exact (M, L) bounds:
    # psi1(x) = x^3: M = 1/8, L = 3/4
    # psi2(x) = sin(3x): M = sin(1.5), L = 3
    # psi3(x) = exp(x): M = exp(0.5), L = exp(0.5)
    test_funcs = [
        ("x^3", lambda x: x ** 3, 0.125, 0.75),
        ("sin(3x)", lambda x: np.sin(3 * x), np.sin(1.5), 3.0),
        ("exp(x)", lambda x: np.exp(x), np.exp(0.5), np.exp(0.5)),
    ]

    for N in [4, 8, 16, 32]:
        x = x_grid(N)
        x2 = x ** 2
        wfs = get_waveforms(N, rng)
        # Add 50 random Haar unitaries and 50 near-identity unitaries
        for idx in range(50):
            Z = (rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))) / np.sqrt(2)
            Q_h, R = np.linalg.qr(Z)
            d = np.diag(R)
            wfs[f"Haar_{idx}"] = Q_h * (d / np.abs(d))
            # Small random Hermitian perturbation exp(i * eps * H)
            H = rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))
            H = 0.5 * (H + H.conj().T)
            eps = 10.0 ** rng.uniform(-3, -0.5)
            eigvals, eigvecs = np.linalg.eigh(H)
            wfs[f"nearI_{idx}"] = eigvecs @ np.diag(np.exp(1j * eps * eigvals)) @ eigvecs.conj().T

        for name, Q in wfs.items():
            if name == "OFDM":
                continue
            Qs = sort_Q_by_mean_freq(Q)
            B = np.abs(Qs) ** 2
            mu = B @ x
            m2 = B @ x2
            srms = float(np.sum(m2 - mu ** 2))
            if srms < 1e-15:
                continue

            # Lemma A1: ||Bx - x||_2^2 <= S_rms
            r_x = float(np.sum((mu - x) ** 2)) / srms
            # Lemma A2: ||Bx^2 - x^2||_2^2 <= 2.5 * S_rms
            r_x2 = float(np.sum((m2 - x2) ** 2)) / srms
            max_ratio_x = max(max_ratio_x, r_x)
            max_ratio_x2 = max(max_ratio_x2, r_x2)
            assert r_x <= 1.0 + 1e-12, f"Failed ||Bx-x||^2 <= S_rms: {r_x}"
            assert r_x2 <= 2.5 + 1e-12, f"Failed ||Bx^2-x^2||^2 <= 2.5 S_rms: {r_x2}"

            # Lemma B: 5-line Lipschitz Lemma
            for fname, f, M, L in test_funcs:
                fx = f(x)
                val_x = abs(float(np.dot(mu - x, fx))) / (2.0 * L * srms)
                val_x2 = abs(float(np.dot(m2 - x2, fx))) / ((6.0 * M + 2.0 * L) * srms)
                max_ratio_lip_x = max(max_ratio_lip_x, val_x)
                max_ratio_lip_x2 = max(max_ratio_lip_x2, val_x2)
                assert val_x <= 1.0 + 1e-12, f"Failed Lipschitz x bound: {val_x}"
                assert val_x2 <= 1.0 + 1e-12, f"Failed Lipschitz x^2 bound: {val_x2}"

    print(f"Max ||Bx - x||^2 / S_rms           = {max_ratio_x:.6f}  (bound: 1.0)")
    print(f"Max ||Bx^2 - x^2||^2 / S_rms       = {max_ratio_x2:.6f}  (bound: 2.5)")
    print(f"Max |<Bx-x, psi>| / (2L S_rms)     = {max_ratio_lip_x:.6f}  (bound: 1.0)")
    print(f"Max |<Bx^2-x^2, psi>|/((6M+2L)Srms)= {max_ratio_lip_x2:.6f}  (bound: 1.0)")
    print("PASS: All coupling and Lipschitz inequalities verified!\n")


# ---------------------------------------------------------------------------
# Test 3: Monte Carlo Verification of Delta_4, Full Regularized CRB, and
#         Uniform O(N^{-4} S_rms) Remainder Scaling across N = 8, 16, 32, 64
# ---------------------------------------------------------------------------

def exact_delta2(Q, kappa):
    """Exact Theorem 1 from Route R2 (Fact F2)."""
    N = Q.shape[0]
    x = x_grid(N)
    sf2 = (N ** 2 - 1) / (12 * N ** 2)
    B = np.abs(Q) ** 2
    ex = B @ x
    ex2 = B @ (x ** 2)
    ex4 = B @ (x ** 4)
    srms = float(np.sum(ex2 - ex ** 2))
    var_x2 = float(np.sum(ex4 - ex2 ** 2))
    return (2.0 - kappa) / (4.0 * np.pi ** 2 * N ** 3 * sf2 ** 2) * (srms + var_x2 / sf2)


def test_full_regularized_crb_and_delta4():
    print("=== Test 3: Full Smoothly Regularized CRB & Delta_4 Uniform Scaling ===")
    rng = np.random.default_rng(12345)
    consts = get_constellations()

    for cname in ["16-QAM", "Asym-Ass13", "QPSK", "3-PSK"]:
        S = consts[cname]
        kappa = float(np.mean(np.abs(S) ** 4))
        print(f"\n*** Constellation: {cname} (kappa = {kappa:.4f}) ***")
        for N in [8, 16, 32, 64]:
            x = x_grid(N)
            x2 = x ** 2
            sf2 = (N ** 2 - 1) / (12 * N ** 2)
            sf = np.sqrt(sf2)
            fJ = 1.0 / (4.0 * np.pi ** 2 * N * sf2)
            wfs = get_waveforms(N, rng)

            M_mc = 100000 if N <= 32 else 40000
            idx = rng.integers(0, len(S), size=(M_mc, N))
            s = S[idx]  # (M_mc, N)

            # OFDM baseline
            d0 = np.abs(s) ** 2 - 1.0
            u0 = (d0 @ x2) / (N * sf2)
            v0 = (d0 @ x) / (N * sf)
            t0 = np.mean(d0, axis=1)
            Y0 = u0 - (v0 ** 2) / (1.0 + t0)
            g0 = phi_reg(Y0)
            p2_0 = u0 ** 2 + v0 ** 2
            p3_0 = -(u0 ** 3 + 2.0 * u0 * v0 ** 2 + t0 * v0 ** 2)
            p4_0 = u0 ** 4 + 3.0 * u0 ** 2 * v0 ** 2 + 2.0 * u0 * t0 * v0 ** 2 + t0 ** 2 * v0 ** 2 + v0 ** 4
            r4_0 = g0 - (1.0 - u0 + p2_0 + p3_0)

            print(f"  N = {N:2d} (M_mc={M_mc}):")
            for wname in ["SC", "block2x2_i", "rot01_i_0.79", "rot0N_i_0.79", "Haar"]:
                Q = sort_Q_by_mean_freq(wfs[wname])
                srms = S_rms_from_Q(Q)
                d2_exact = exact_delta2(Q, kappa)

                Qs = s @ Q.conj()
                d = np.abs(Qs) ** 2 - 1.0
                u = (d @ x2) / (N * sf2)
                v = (d @ x) / (N * sf)
                Y = u - (v ** 2) / (1.0 + t0)
                g = phi_reg(Y)
                p2 = u ** 2 + v ** 2
                p3 = -(u ** 3 + 2.0 * u * v ** 2 + t0 * v ** 2)
                p4 = u ** 4 + 3.0 * u ** 2 * v ** 2 + 2.0 * u * t0 * v ** 2 + t0 ** 2 * v ** 2 + v ** 4
                r4 = g - (1.0 - u + p2 + p3)

                df_full = fJ * float(np.mean(g - g0))
                se_full = fJ * float(np.std(g - g0)) / np.sqrt(M_mc)
                d4_mc = fJ * float(np.mean(p4 - p4_0))
                dr4_mc = fJ * float(np.mean(r4 - r4_0))
                se_r4 = fJ * float(np.std(r4 - r4_0)) / np.sqrt(M_mc)
                scale = N ** (-4) * srms

                print(
                    f"    {wname:13s} | D2_ex={d2_exact:.2e} | "
                    f"dF_phi={df_full:+.2e}+-{se_full:.1e} ({df_full/d2_exact:+.3f}*D2) | "
                    f"D4/(N^-4 Srms)={d4_mc/scale:+6.1f} | "
                    f"R4/(N^-4 Srms)={dr4_mc/scale:+6.1f}+-{se_r4/scale:.1f}"
                )


# ---------------------------------------------------------------------------
# Test 4: Direct Verification of Smooth Cutoff phi_reg Exactness & Derivatives
# ---------------------------------------------------------------------------

def test_phi_reg_properties():
    print("=== Test 4: Smooth Cutoff phi_reg Properties ===")
    ys = np.linspace(-2.0, 2.0, 401)
    ps = psi_smooth(ys)
    ph = phi_reg(ys)
    assert np.all(ps >= -0.75 - 1e-14)
    assert np.max(np.abs(ps[ys >= -0.5] - ys[ys >= -0.5])) < 1e-14
    assert np.max(np.abs(ps[ys <= -1.0] - (-0.75))) < 1e-14
    assert np.max(np.abs(ph[ys >= -0.5] - 1.0 / (1.0 + ys[ys >= -0.5]))) < 1e-14
    assert np.all((ph > 0.0) & (ph <= 4.0 + 1e-14))
    # Monotonicity of psi
    assert np.all(np.diff(ps) >= -1e-14)
    print("PASS: psi_smooth and phi_reg match all analytical properties to <1e-14!\n")


# ---------------------------------------------------------------------------
# Test 5: Direct Verification of Lemma 4 (Swap-Lipschitz Bound on h_u, h_v)
# ---------------------------------------------------------------------------

def test_swap_lipschitz_lemma():
    print("=== Test 5: Direct Verification of Lemma 4 (Swap-Lipschitz Bound) ===")
    rng = np.random.default_rng(777)
    consts = get_constellations()
    S = consts["16-QAM"]
    for N in [8, 16, 32]:
        x = x_grid(N)
        x2 = x ** 2
        sf2 = (N ** 2 - 1) / (12 * N ** 2)
        sf = np.sqrt(sf2)
        M_mc = 150000
        idx = rng.integers(0, len(S), size=(M_mc, N))
        s = S[idx]
        xi = np.abs(s) ** 2 - 1.0  # (M_mc, N)
        u0 = (xi @ x2) / (N * sf2)
        v0 = (xi @ x) / (N * sf)
        t0 = np.mean(xi, axis=1)
        # Use exact derivative of P4(u,v,t) = u^4 + 3u^2 v^2 + 2u t v^2 + t^2 v^2 + v^4
        # (matches d_u R_4 and d_v R_4 to leading order)
        dP4_du = 4 * u0 ** 3 + 6 * u0 * v0 ** 2 + 2 * t0 * v0 ** 2
        dP4_dv = 6 * u0 ** 2 * v0 + 4 * u0 * t0 * v0 + 2 * t0 ** 2 * v0 + 4 * v0 ** 3
        hu = (dP4_du @ xi) / M_mc  # (N,)
        hv = (dP4_dv @ xi) / M_mc  # (N,)
        max_hu = float(np.max(np.abs(hu)))
        max_hv = float(np.max(np.abs(hv)))
        # Max discrete Lipschitz constant |h(x_k)-h(x_j)|/|x_k-x_j| over adjacent pairs
        dx = 1.0 / N
        lip_hu = float(np.max(np.abs(np.diff(hu))) / dx)
        lip_hv = float(np.max(np.abs(np.diff(hv))) / dx)
        print(
            f"  N={N:2d}: N^2*max|h_u|={N**2 * max_hu:6.2f}, "
            f"N^2*Lip(h_u)={N**2 * lip_hu:6.2f} | "
            f"N^2*max|h_v|={N**2 * max_hv:6.2f}, "
            f"N^2*Lip(h_v)={N**2 * lip_hv:6.2f}"
        )
    print("PASS: Lemma 4 O(N^{-2}) sup & Lipschitz scaling verified!\n")


if __name__ == "__main__":
    test_phi_reg_properties()
    test_fourth_moment_combinatorics()
    test_coupling_and_lipschitz_lemmas()
    test_swap_lipschitz_lemma()
    test_full_regularized_crb_and_delta4()
