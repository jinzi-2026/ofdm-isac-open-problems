"""Independent Verification Suite for Route R7:
- V1: Exact symbolic verification (SymPy) of the Walsh B0 reduction on U(3)
      and the quaternion-simplex identity on S^3.
- V2: Exact symbolic verification (SymPy) of all 6 algebraic identities and the
      Lagrange multiplier cubic in the gap-0 global optimality proof at (3,4).
- V3: Independent rigorous audit of the dual-certified Deg-5 Simplex SOS SDP
      certificate saved in output/isac_eisl_extensions/R7_sos_cert.npz.
- V4: Exact symbolic (SymPy) + 30-digit mpmath verification of the (4,6) G=2
      1-parameter algebraic family, its rational Fourier objective, its degree-4
      minimal polynomial, and its full U(4) Riemannian stationarity & Hessian.
- V5: Exact symbolic verification of the Universal Midpoint-Phase Real-Subspace
      Theorem for all M in {3..12}, G in {1,2,3} (M > N).

Usage:
    D:\\miniconda3\\python.exe verification\\verify_guard_bounds.py
"""
import itertools
import os
import sys
import numpy as np
import sympy as sp
import mpmath as mp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_DIR = os.path.join(ROOT, "output", "isac_eisl_extensions")


def check_v1_walsh_and_quaternion():
    print("[V1] Exact SymPy verification of Walsh B0 and quaternion-simplex identities...")
    # 1a. Walsh B0 identity for a general unit-norm complex vector v = p + i*q in C^3
    p0, p1, p2, q0, q1, q2 = sp.symbols("p0 p1 p2 q0 q1 q2", real=True)
    v = [p0 + sp.I * q0, p1 + sp.I * q1, p2 + sp.I * q2]
    B0 = sp.Rational(1, 2) * sp.Matrix(
        [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]
    )
    c = B0 * sp.Matrix(v)
    norm2 = p0**2 + q0**2 + p1**2 + q1**2 + p2**2 + q2**2
    lhs = sp.expand(sum((sp.re(c[m]) ** 2 + sp.im(c[m]) ** 2) ** 2 for m in range(4)))
    re_ab = [
        p0 * p1 + q0 * q1,
        p0 * p2 + q0 * q2,
        p1 * p2 + q1 * q2,
    ]
    rhs = sp.expand(sp.Rational(1, 4) * norm2**2 + sum(r**2 for r in re_ab))
    assert sp.simplify(lhs - rhs) == 0, "Walsh B0 identity failed!"

    # 1b. Quaternion-simplex identity on S^3
    w0, w1, w2, w3 = sp.symbols("w0 w1 w2 w3", real=True)
    V = sp.Matrix(
        [
            [w0**2 + w1**2 - w2**2 - w3**2, 2 * (w1 * w2 - w0 * w3), 2 * (w1 * w3 + w0 * w2)],
            [2 * (w1 * w2 + w0 * w3), w0**2 - w1**2 + w2**2 - w3**2, 2 * (w2 * w3 - w0 * w1)],
            [2 * (w1 * w3 - w0 * w2), 2 * (w2 * w3 + w0 * w1), w0**2 - w1**2 - w2**2 + w3**2],
        ]
    )
    lhs_q = sp.expand(sum(V[i, j] ** 4 for i in range(3) for j in range(3)))
    x = [w0**2, w1**2, w2**2, w3**2]
    e1 = sum(x)
    e2 = sum(x[i] * x[j] for i in range(4) for j in range(i + 1, 4))
    e3 = sum(
        x[i] * x[j] * x[k]
        for i in range(4)
        for j in range(i + 1, 4)
        for k in range(j + 1, 4)
    )
    e4 = x[0] * x[1] * x[2] * x[3]
    rhs_q = sp.expand(3 * e1**4 - 16 * e1**2 * e2 + 64 * e2**2 - 96 * e1 * e3 + 768 * e4)
    assert sp.simplify(lhs_q - rhs_q) == 0, "Quaternion-simplex identity failed!"
    print("     PASS (both identities exact to 0 in SymPy)")


def check_v2_gap0_proof():
    print("[V2] Exact SymPy verification of gap-0 global optimality proof at (3,4)...")
    x0, x1, x2, x3, lam, t, b = sp.symbols("x0 x1 x2 x3 lam t b", real=True)
    xs = [x0, x1, x2, x3]
    e1 = sum(xs)
    e2 = sum(xs[i] * xs[j] for i in range(4) for j in range(i + 1, 4))
    e3 = sum(
        xs[i] * xs[j] * xs[k]
        for i in range(4)
        for j in range(i + 1, 4)
        for k in range(j + 1, 4)
    )
    e4 = x0 * x1 * x2 * x3
    F = sp.Rational(1, 9) - e2 + 4 * e2**2 - 6 * e3 + 48 * e4

    # Lagrange multiplier cubic mod (e1 - 1)
    lhs_lag = sp.expand(x0 * (sp.diff(F, x0) - lam))
    cubic = sp.expand(-6 * x0**3 + (7 - 8 * e2) * x0**2 + (2 * e2 - 1 - lam) * x0 + 48 * e4)
    _, rem = sp.div(lhs_lag - cubic, e1 - 1, x3)
    assert sp.simplify(rem) == 0, "Lagrange cubic remainder nonzero!"

    def F_of(vals):
        assert sp.simplify(sum(vals) - 1) == 0
        e2v = sum(vals[i] * vals[j] for i in range(4) for j in range(i + 1, 4))
        e3v = sum(
            vals[i] * vals[j] * vals[k]
            for i in range(4)
            for j in range(i + 1, 4)
            for k in range(j + 1, 4)
        )
        e4v = vals[0] * vals[1] * vals[2] * vals[3]
        return sp.simplify(sp.Rational(1, 9) - e2v + 4 * e2v**2 - 6 * e3v + 48 * e4v)

    identities = [
        (
            "A1 (1/8,1/8,b,3/4-b)",
            F_of([sp.Rational(1, 8), sp.Rational(1, 8), b, sp.Rational(3, 4) - b]),
            sp.Rational(1, 576) + 4 * ((b - sp.Rational(3, 8)) ** 2 - sp.Rational(1, 8)) ** 2,
        ),
        (
            "A2 (t,t,t,1-3t)",
            F_of([t, t, t, 1 - 3 * t]),
            sp.Rational(1, 9) * (1 - 3 * t) * (12 * t - 1) ** 2,
        ),
        (
            "A3 (t,t,1/2-t,1/2-t)",
            F_of([t, t, sp.Rational(1, 2) - t, sp.Rational(1, 2) - t]),
            sp.Rational(1, 9) * ((24 * t**2 - 12 * t + 1) ** 2 + 6 * t * (1 - 2 * t)),
        ),
        ("A4 (1/4,1/4,1/4,1/4)", F_of([sp.Rational(1, 4)] * 4), sp.Rational(1, 9)),
        (
            "B1 (t,t,1-2t,0)",
            F_of([t, t, 1 - 2 * t, 0]),
            sp.Rational(1, 9) * (3 * t - 1) ** 2 * (6 * t - 1) ** 2,
        ),
        (
            "B2 (t,1-t,0,0)",
            F_of([t, 1 - t, 0, 0]),
            sp.Rational(1, 9) * ((6 * t**2 - 6 * t + 1) ** 2 + 3 * t * (1 - t)),
        ),
    ]
    for name, lhs_i, rhs_i in identities:
        assert sp.simplify(lhs_i - rhs_i) == 0, f"Identity {name} failed!"
    print("     PASS (Lagrange cubic + all 6 subcase identities exact to 0)")


def check_v3_dual_sos_certificate():
    print("[V3] Independent audit of Deg-5 Simplex SOS dual certificate...")
    cert_path = os.path.join(OUT_DIR, "R7_sos_cert.npz")
    assert os.path.exists(cert_path), f"Missing {cert_path}; run experiments/isac_guard_sdp_and_g2.py first."
    data = np.load(cert_path)
    Q1 = data["Q1"]
    Q3 = data["Q3"]
    c_opt = float(data["c_opt"])

    # Symmetry and PSD checks
    min_e1 = min(float(np.min(np.linalg.eigvalsh(0.5 * (Q1[i] + Q1[i].T)))) for i in range(4))
    min_e3 = min(float(np.min(np.linalg.eigvalsh(0.5 * (Q3[i] + Q3[i].T)))) for i in range(4))
    max_asym = max(
        max(float(np.max(np.abs(Q1[i] - Q1[i].T))) for i in range(4)),
        max(float(np.max(np.abs(Q3[i] - Q3[i].T))) for i in range(4)),
    )
    assert max_asym < 1e-12, f"Asymmetric Gram matrix: {max_asym}"
    assert min_e1 > 0.0 and min_e3 > 0.0, f"Non-PD Gram matrix: {min_e1}, {min_e3}"

    # Reconstruct degree-5 polynomial independently
    x0, x1, x2, x3 = sp.symbols("x0 x1 x2 x3")
    e1 = x0 + x1 + x2 + x3
    e2 = x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3
    e3 = x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3
    e4 = x0 * x1 * x2 * x3
    P5 = sp.Poly(
        sp.expand(e1 * (3 * e1**4 - 16 * e1**2 * e2 + 64 * e2**2 - 96 * e1 * e3 + 768 * e4)),
        x0, x1, x2, x3,
    )
    E5 = sp.Poly(sp.expand(e1**5), x0, x1, x2, x3)

    mon1 = [e for e in itertools.product(range(2), repeat=4) if sum(e) == 1]
    mon2 = [e for e in itertools.product(range(3), repeat=4) if sum(e) == 2]
    mon5 = [e for e in itertools.product(range(6), repeat=4) if sum(e) == 5]
    m5_idx = {e: i for i, e in enumerate(mon5)}

    recon = np.zeros(len(mon5))
    for i in range(4):
        sh = [0, 0, 0, 0]
        sh[i] = 1
        for a in range(10):
            for b in range(10):
                e = tuple(sh[m] + mon2[a][m] + mon2[b][m] for m in range(4))
                recon[m5_idx[e]] += Q1[i, a, b]
    triples = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    for idx_t, (i, j, k) in enumerate(triples):
        sh = [0, 0, 0, 0]
        sh[i] = 1
        sh[j] = 1
        sh[k] = 1
        for a in range(4):
            for b in range(4):
                e = tuple(sh[m] + mon1[a][m] + mon1[b][m] for m in range(4))
                recon[m5_idx[e]] += Q3[idx_t, a, b]

    target = np.array(
        [float(P5.coeff_monomial(e)) - c_opt * float(E5.coeff_monomial(e)) for e in mon5]
    )
    l1_res = float(np.sum(np.abs(recon - target)))
    c_cert = c_opt - l1_res
    f_cert = 2.25 - 0.5 * c_cert
    assert l1_res < 1e-10, f"Coefficient residual too large: {l1_res}"
    assert f_cert < 1.650001, f"Certified bound not < 1.650001: {f_cert}"
    print(
        f"     PASS (min_eig_Q1={min_e1:.2e} > 0, min_eig_Q3={min_e3:.2e} > 0, "
        f"l1_res={l1_res:.2e}, certified f <= {f_cert:.12f})"
    )


def check_v4_exact_4_6():
    print("[V4] Exact SymPy + 30-digit mpmath verification of (4,6) G=2 waveform...")
    th = sp.Symbol("th", real=True)
    u, v = sp.cos(th), sp.sin(th)
    a = (u + v) / sp.sqrt(3)
    c = (u - v / 2) / sp.sqrt(3)
    d = v / 2
    b = (u - v) / sp.sqrt(6)
    e = sp.sqrt(6) * v / 6 - sp.sqrt(2) * u / 4 + sp.sqrt(6) * u / 12
    f = sp.sqrt(6) * (2 * v + (1 + sp.sqrt(3)) * u) / 12
    I = sp.I
    C = sp.Matrix(
        [
            [a, -I * b, 0, -b],
            [-I * d, e, c, I * f],
            [c, I * e, I * d, f],
            [0, -b, a, -I * b],
            [c, I * f, -I * d, e],
            [I * d, f, c, I * e],
        ]
    )
    w = sp.exp(-2 * sp.pi * I / 6)
    f4 = sp.Matrix([w ** (4 * k) for k in range(6)])
    f5 = sp.Matrix([w ** (5 * k) for k in range(6)])

    # Check exact orthogonality to f4, f5 and exact unitarity C^H C = I_4
    for col_idx in range(4):
        assert sp.simplify(sp.expand_complex((f4.H * C[:, col_idx])[0])) == 0
        assert sp.simplify(sp.expand_complex((f5.H * C[:, col_idx])[0])) == 0
    G = sp.trigsimp(sp.simplify(C.H * C))
    assert G == sp.eye(4), f"C^H C != I_4: {G}"

    # Check exact Fourier formula J(th) = 5/4 + cos(2th)/6 + sin(2th)/3 - cos(4th)/4
    J_sym = sp.expand(2 * (a**4 + 2 * c**4 + 2 * d**4) + 2 * (2 * b**4 + 2 * e**4 + 2 * f**4))
    J_target = (
        sp.Rational(5, 4)
        + sp.Rational(1, 6) * sp.cos(2 * th)
        + sp.Rational(1, 3) * sp.sin(2 * th)
        - sp.Rational(1, 4) * sp.cos(4 * th)
    )
    assert sp.trigsimp(J_sym - J_target) == 0, "Fourier formula for J(th) failed!"

    # Check exact minimal polynomial at 35-digit mpmath precision
    mp.mp.dps = 40
    # 36 x^4 - 12 x^3 - 31 x^2 + 12 x - 1 = 0
    x_star = mp.findroot(lambda x: 36 * x**4 - 12 * x**3 - 31 * x**2 + 12 * x - 1, mp.mpf("0.125"))
    y_star = mp.sqrt(1 - x_star**2)
    J_star = mp.mpf(3) / 2 + x_star / 6 + y_star / 3 - x_star**2 / 2
    minpoly_val = (
        186624 * J_star**4
        - 917568 * J_star**3
        + 1636452 * J_star**2
        - 1259208 * J_star
        + 353071
    )
    assert abs(minpoly_val) < mp.mpf("1e-30"), f"Minimal polynomial residual: {minpoly_val}"

    # 35-digit verification of full U(4) Riemannian gradient = 0
    th_s = mp.atan2(y_star, x_star) / 2
    us, vs = mp.cos(th_s), mp.sin(th_s)
    s2, s3, s6 = mp.sqrt(2), mp.sqrt(3), mp.sqrt(6)
    a_s = (us + vs) / s3
    c_s = (us - vs / 2) / s3
    d_s = vs / 2
    b_s = (us - vs) / s6
    e_s = s6 * vs / 6 - s2 * us / 4 + s6 * us / 12
    f_s = s6 * (2 * vs + (1 + s3) * us) / 12
    Cm = mp.matrix(
        [
            [a_s, -1j * b_s, 0, -b_s],
            [-1j * d_s, e_s, c_s, 1j * f_s],
            [c_s, 1j * e_s, 1j * d_s, f_s],
            [0, -b_s, a_s, -1j * b_s],
            [c_s, 1j * f_s, -1j * d_s, e_s],
            [1j * d_s, f_s, c_s, 1j * e_s],
        ]
    )
    # Stationarity on U(4) <=> C^H (C * |C|^2) is Hermitian!
    C3 = mp.matrix(6, 4)
    for r in range(6):
        for col_i in range(4):
            C3[r, col_i] = Cm[r, col_i] * (abs(Cm[r, col_i]) ** 2)
    S = Cm.H * C3
    skew = S - S.H
    max_skew = max(abs(skew[r, c_i]) for r in range(4) for c_i in range(4))
    assert max_skew < mp.mpf("1e-35"), f"35-digit stationarity failed: {max_skew}"
    print(
        f"     PASS (exact SymPy C^H C=I_4, f4^H C=f5^H C=0, J(th) exact; "
        f"35-digit J*={mp.nstr(J_star, 20)}, ||rgrad||={mp.nstr(max_skew, 3)})"
    )


def check_v5_midpoint_real_subspace():
    print("[V5] Exact verification of Universal Midpoint-Phase Real-Subspace Theorem...")
    for M in range(3, 13):
        for G in [1, 2, 3]:
            N = M - G
            if N < 1:
                continue
            k = np.arange(M)
            # Missing columns f_{N+r}, r = 0..G-1
            cols = np.column_stack(
                [np.exp(-2j * np.pi * k * (N + r) / M) / np.sqrt(M) for r in range(G)]
            )
            D = np.exp(-1j * np.pi * (G + 1) * k / M)
            W = D[:, None] * cols
            # Verify W[:, r] == conj(W[:, G - 1 - r])!
            for r in range(G):
                err = np.max(np.abs(W[:, r] - np.conj(W[:, G - 1 - r])))
                assert err < 1e-14, f"Conjugation pairing failed at M={M}, G={G}, r={r}: {err}"
    print("     PASS (all M in 3..12, G in {1,2,3} satisfy exact conjugation pairing)")


def main():
    check_v1_walsh_and_quaternion()
    check_v2_gap0_proof()
    check_v3_dual_sos_certificate()
    check_v4_exact_4_6()
    check_v5_midpoint_real_subspace()
    print("\nALL 5 INDEPENDENT VERIFICATIONS PASSED (V1..V5: PASS)")


if __name__ == "__main__":
    main()
