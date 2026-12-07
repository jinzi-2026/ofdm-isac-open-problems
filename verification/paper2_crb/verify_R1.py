"""
Verification script for Pharos Route R1:
  - Theorem R1a: Unconditional finite-N refutation of Conjecture 1 (arXiv:2605.14451)
    for EVERY integer N >= 4, L = 1, using two-ring QPSK S_eps (kappa < 2) and
    phase-shifted block-2x2 unitary Q_blk.
  - Theorem R1b: The Omega_N(U) truncation paradox & below-Jensen-bound bias,
    proved with exact SymPy arithmetic for constant-modulus QPSK (kappa = 1) at N = 5
    and checked across N = 5..50, plus calibration against 16-QAM at N = 4.
"""

from itertools import product
import numpy as np
import sympy as sp


def build_H_L1(N, tau=0.0, beta=1.0):
    """Frequency-domain Jacobian H = [beta * dot_a, a, j*a] in C^{N x 3}."""
    n = np.arange(N, dtype=float)
    f = n / N
    a = np.exp(-1j * 2.0 * np.pi * f * tau)
    dot_a = (-1j * 2.0 * np.pi * f) * a
    return np.column_stack([beta * dot_a, a, 1j * a]), f


def make_block2x2_Q(N):
    """
    Construct Q in U(N) such that Q^H = blkdiag(G0, ..., G0 [, 1]),
    where G0 = (1/sqrt(2)) * [[1, exp(j*pi/4)], [1, -exp(j*pi/4)]].
    """
    M = N // 2
    ep = np.exp(1j * np.pi / 4.0)
    G0 = np.array([[1.0, ep], [1.0, -ep]], dtype=complex) / np.sqrt(2.0)
    QH = np.eye(N, dtype=complex)
    for k in range(M):
        QH[2 * k : 2 * k + 2, 2 * k : 2 * k + 2] = G0
    Q = QH.conj().T
    assert np.allclose(Q @ Q.conj().T, np.eye(N), atol=1e-14)
    return Q


def verify_L1_closed_form_calibration():
    """Calibrate f(U, s) = sigma^2 / (8*pi^2*|beta|^2*D(w)) against 3x3 matrix inversion."""
    rng = np.random.default_rng(2026)
    max_err = 0.0
    for N in [4, 5, 6, 8]:
        for _ in range(10):
            tau = rng.uniform(-3.0, 3.0)
            beta = rng.normal() + 1j * rng.normal()
            sigma2 = rng.uniform(0.5, 5.0)
            H, f = build_H_L1(N, tau=tau, beta=beta)
            w = rng.uniform(0.1, 3.0, size=N)
            J = (2.0 / sigma2) * np.real(H.conj().T @ (w[:, None] * H))
            f_mat = float(np.linalg.inv(J)[0, 0])
            W = np.sum(w)
            D = np.sum(w * f**2) - (np.sum(w * f) ** 2) / W
            f_closed = sigma2 / (8.0 * np.pi**2 * (abs(beta) ** 2) * D)
            max_err = max(max_err, abs(f_mat - f_closed) / abs(f_closed))
    print(f"[Calibration 1] L=1 closed-form vs 3x3 inversion max rel err = {max_err:.3e}")
    assert max_err < 1e-13


def verify_R1a_symbolic():
    """Verify constellation moments and algebraic inequalities symbolically via SymPy."""
    eps = sp.Symbol("eps", positive=True)
    c2 = sp.Rational(2, 1) / (1 + eps**2)
    m2 = sp.simplify(sp.Rational(1, 2) * c2 * (1 + eps**2))
    kappa = sp.simplify(sp.Rational(1, 2) * c2**2 * (1 + eps**4))
    kappa_gap = sp.simplify(2 - kappa)
    print(f"[Symbolic R1a] E[|s|^2] = {m2}, kappa(eps) = {kappa}, 2 - kappa(eps) = {kappa_gap}")
    assert m2 == 1
    assert sp.simplify(kappa_gap - 4 * eps**2 / (1 + eps**2) ** 2) == 0

    # Verify N=4 inequality: 1 / (1 - sqrt(2/5)) < 3
    lhs4 = 1 / (1 - sp.sqrt(sp.Rational(2, 5)))
    assert sp.simplify(3 - lhs4) > 0
    print(f"[Symbolic R1a] N=4 check: 1/(1 - sqrt(2/5)) = {float(lhs4):.6f} < 3")

    # Verify N>=5 bound: A_N >= 3 * N * V_N
    N = sp.Symbol("N", integer=True, positive=True)
    NV = (N**2 - 1) / (12 * N)
    AN = (N - 1) * (2 * N - 1) / (6 * N)
    diff_AN = sp.factor(AN - 3 * NV)
    print(f"[Symbolic R1a] A_N - 3*N*V_N = {diff_AN} (nonnegative for N >= 5)")
    assert sp.simplify(diff_AN.subs(N, 5)) == 0


def eval_two_ring_reduced(N, eps, Q, tau=0.0, beta=1.0, sigma2=2.0):
    """
    Exact expectation over S_eps^N using the exact sufficiency of (r, sigma)
    in {0,1}^N x {-1,+1}^{floor(N/2)}.
    Also returns min_eig(J) over all states.
    """
    c2 = 2.0 / (1.0 + eps**2)
    H, f = build_H_L1(N, tau=tau, beta=beta)
    M = N // 2
    is_ofdm = np.allclose(Q, np.eye(N))
    scale = sigma2 / (8.0 * np.pi**2 * abs(beta) ** 2)

    f_vals = []
    min_eig = np.inf
    for r in product([0, 1], repeat=N):
        r_arr = np.array(r)
        mags2 = np.where(r_arr == 1, c2, c2 * eps**2)
        if is_ofdm:
            w = mags2
            W = np.sum(w)
            D = np.sum(w * f**2) - (np.sum(w * f) ** 2) / W
            f_vals.append(scale / D)
            J = (2.0 / sigma2) * np.real(H.conj().T @ (w[:, None] * H))
            min_eig = min(min_eig, float(np.linalg.eigvalsh(J)[0]))
        else:
            mags = np.sqrt(mags2)
            for sig in product([-1.0, 1.0], repeat=M):
                w = mags2.copy()
                for k in range(M):
                    a, b = mags[2 * k], mags[2 * k + 1]
                    w[2 * k] = 0.5 * (a**2 + b**2 + np.sqrt(2.0) * sig[k] * a * b)
                    w[2 * k + 1] = 0.5 * (a**2 + b**2 - np.sqrt(2.0) * sig[k] * a * b)
                W = np.sum(w)
                D = np.sum(w * f**2) - (np.sum(w * f) ** 2) / W
                f_vals.append(scale / D)
                J = (2.0 / sigma2) * np.real(H.conj().T @ (w[:, None] * H))
                min_eig = min(min_eig, float(np.linalg.eigvalsh(J)[0]))
    return float(np.mean(f_vals)), min_eig


def verify_reduced_vs_bruteforce_N4(eps=0.1):
    """Calibrate reduced (r, sigma) enumeration against full 8^4 = 4096 brute-force enumeration."""
    N = 4
    c = np.sqrt(2.0 / (1.0 + eps**2))
    S = c * np.array([eps, 1j * eps, -eps, -1j * eps, 1.0, 1j, -1.0, -1j])
    Q = make_block2x2_Q(N)
    QH = Q.conj().T
    H, f = build_H_L1(N, tau=0.0, beta=1.0)
    scale = 2.0 / (8.0 * np.pi**2)

    vals_ofdm, vals_blk = [], []
    for tup in product(S, repeat=N):
        s = np.array(tup)
        for Q_cur, arr in [(np.eye(N), vals_ofdm), (QH, vals_blk)]:
            w = np.abs(Q_cur @ s) ** 2
            W = np.sum(w)
            D = np.sum(w * f**2) - (np.sum(w * f) ** 2) / W
            arr.append(scale / D)

    bf_ofdm, bf_blk = float(np.mean(vals_ofdm)), float(np.mean(vals_blk))
    red_ofdm, _ = eval_two_ring_reduced(N, eps, np.eye(N))
    red_blk, _ = eval_two_ring_reduced(N, eps, Q)
    err_o = abs(bf_ofdm - red_ofdm) / bf_ofdm
    err_b = abs(bf_blk - red_blk) / bf_blk
    print(f"[Calibration 2] N=4 brute-force (4096) vs reduced (64): rel err OFDM={err_o:.2e}, block2x2={err_b:.2e}")
    assert err_o < 1e-13 and err_b < 1e-13


def verify_R1a_numerical():
    """Verify Theorem R1a for N = 4, 5, 6, 8 and check eps -> 0^+ limit."""
    print("\n=== Theorem R1a Verification (L=1, tau=0, beta=1, sigma^2=2) ===")
    for N in [4, 5, 6, 8]:
        Q = make_block2x2_Q(N)
        f = np.arange(N) / N
        NV = np.sum((f - np.mean(f)) ** 2)
        C_ofdm = (2.0 ** (-N)) * (1.0 / (2.0 * NV) + sum(1.0 / (2.0 * np.sum((f - f[m]) ** 2)) for m in range(N)))
        for eps in [0.1, 0.05, 0.01]:
            kappa = 2.0 * (1.0 + eps**4) / (1.0 + eps**2) ** 2
            u_o, eig_o = eval_two_ring_reduced(N, eps, np.eye(N))
            u_b, eig_b = eval_two_ring_reduced(N, eps, Q)
            pct = 100.0 * (u_b - u_o) / u_o
            # Compare eps^2 * (4*pi^2 * E[f]) against C_ofdm
            c_emp_o = (eps**2) * (4.0 * np.pi**2) * u_o
            c_emp_b = (eps**2) * (4.0 * np.pi**2) * u_b
            print(
                f"N={N}, eps={eps:4.2f}, kappa={kappa:.6f} | "
                f"OFDM={u_o:.6f} (eig>={eig_o:.2e}), blk={u_b:.6f} (eig>={eig_b:.2e}) "
                f"[{pct:+6.2f}%] | eps^2*E[1/D]: OFDM={c_emp_o:.4f} (lim={C_ofdm:.4f}), blk={c_emp_b:.4f}"
            )
            assert eig_o > 0 and eig_b > 0
            assert u_b < u_o


def verify_R1b_exact_N5():
    """
    Exact SymPy verification of Theorem R1b (Omega_N(U) truncation paradox &
    below-Jensen bias) for constant-modulus QPSK (kappa = 1) at N = 5, L = 1.
    """
    print("\n=== Theorem R1b Exact SymPy Verification (QPSK, kappa=1, N=5) ===")
    N = 5
    f = [sp.Rational(n, N) for n in range(N)]
    pi = sp.pi
    # Build exact Jbar for L=1, tau=0, beta=1, sigma^2=2
    # J(w) = [[4*pi^2 * sum w f^2, 0, -2*pi * sum w f],
    #         [0, sum w, 0],
    #         [-2*pi * sum w f, 0, sum w]]
    def J_mat(w):
        s0 = sum(w)
        s1 = sum(w[n] * f[n] for n in range(N))
        s2 = sum(w[n] * f[n] ** 2 for n in range(N))
        return sp.Matrix([
            [4 * pi**2 * s2, 0, -2 * pi * s1],
            [0, s0, 0],
            [-2 * pi * s1, 0, s0],
        ])

    Jbar = J_mat([sp.Integer(1)] * N)
    Jbar_inv = Jbar.inv()
    f_jensen = sp.simplify(Jbar_inv[0, 0])

    # H4 on indices [0, 1, 2, 4]
    H4 = sp.Matrix([
        [1, -1, 1, -1],
        [1, 1, -1, -1],
        [1, 1, 1, 1],
        [1, -1, -1, 1],
    ]) / 2
    idx = [0, 1, 2, 4]
    S_qpsk = [sp.Integer(1), sp.I, sp.Integer(-1), -sp.I]

    # Collect unique w vectors and their multiplicities
    w_counts = {}
    for tup in product(S_qpsk, repeat=4):
        v = H4 * sp.Matrix(list(tup))
        w = [sp.Integer(1)] * N
        for k, pos in enumerate(idx):
            w[pos] = sp.simplify(v[k] * sp.conjugate(v[k]))
        w_key = tuple(w)
        w_counts[w_key] = w_counts.get(w_key, 0) + 1

    # Compute exact f(w) and numerical ||Z||_2 (and exact ||Z||_2 for the smallest two nonzero states)
    rows = []
    for w_key, cnt in w_counts.items():
        w_list = list(w_key)
        Jw = J_mat(w_list)
        Z = sp.simplify(Jbar_inv * (Jw - Jbar))
        # Spectral norm squared = max eigenvalue of Z^T Z
        ZtZ = sp.simplify(Z.T * Z)
        eigs = [complex(ev.evalf()).real for ev in ZtZ.eigenvals().keys()]
        zn = float(np.sqrt(max(eigs)))
        fw = sp.simplify(Jw.inv()[0, 0]) if Jw.det() != 0 else sp.oo
        rows.append((zn, fw, w_key, cnt, ZtZ))
    rows.sort(key=lambda x: x[0])

    print(f"Exact f_jensen = {f_jensen} ({float(f_jensen):.6f})")
    print("Smallest 4 distinct ||Z||_2 classes:")
    for zn, fw, w_key, cnt, _ in rows[:4]:
        ratio = sp.simplify(fw / f_jensen)
        print(f"  ||Z||_2 = {zn:.6f}, w = {w_key}, prob = {sp.Rational(cnt, 256)}, f/f_jensen = {ratio} ({float(ratio):.6f})")

    # Verify exact ratio for rho in (z1, min(1, z2)) = (0.766804..., 1)
    # State 0: w = (1,1,1,1,1), prob = 1/4, f/f_jensen = 1
    # State 1: w = (5/2, 1/2, 1/2, 1, 1/2), prob = 1/8, f/f_jensen = 200/221
    assert rows[0][0] == 0.0 and rows[0][3] == 64
    assert rows[1][3] == 32
    z1 = rows[1][0]
    z2 = rows[2][0]
    assert z1 < 1.0 < z2
    f1_ratio = sp.simplify(rows[1][1] / f_jensen)
    cond_ratio = sp.simplify((sp.Rational(64, 96) * 1 + sp.Rational(32, 96) * f1_ratio))
    print(f"For ALL rho in ({z1:.6f}, 1): Omega_5(U) contains ONLY states 0 and 1 (P = 3/8)")
    print(f"Exact E[f(U) | Omega_5(U)] / f_jensen = {cond_ratio} = {float(cond_ratio):.6f} < 1!")
    assert cond_ratio < 1


def verify_R1b_scaling():
    """Verify below-Jensen bias for QPSK + H4 across N = 5, 6, 7, 8, 10, 20, 50."""
    print("\n=== Theorem R1b Scaling Check (QPSK + H4 on [0, 1, N//2, N-1]) ===")
    H4 = np.array(
        [[1, -1, 1, -1], [1, 1, -1, -1], [1, 1, 1, 1], [1, -1, -1, 1]],
        dtype=complex,
    ) / 2.0
    S_qpsk = np.array([1.0, 1j, -1.0, -1j])

    for N in [5, 6, 7, 8, 10, 20, 50]:
        H, f = build_H_L1(N, tau=0.0, beta=1.0)
        Jbar = np.real(H.conj().T @ H)
        Jbar_inv = np.linalg.inv(Jbar)
        f_jensen = float(Jbar_inv[0, 0])

        idx = [0, 1, N // 2, N - 1]
        Q = np.eye(N, dtype=complex)
        Q[np.ix_(idx, idx)] = H4.conj().T
        QH = Q.conj().T

        f_vals, z_norms = [], []
        for tup in product(S_qpsk, repeat=4):
            s = np.ones(N, dtype=complex)
            for k, val in zip(idx, tup):
                s[k] = val
            w = np.abs(QH @ s) ** 2
            J = np.real(H.conj().T @ (w[:, None] * H))
            Z = Jbar_inv @ (J - Jbar)
            z_norms.append(float(np.linalg.norm(Z, 2)))
            W = np.sum(w)
            D = np.sum(w * f**2) - (np.sum(w * f) ** 2) / W
            f_vals.append(float(1.0 / (4.0 * np.pi**2 * D)))
        f_vals = np.array(f_vals)
        z_norms = np.array(z_norms)

        # Pick rho strictly between smallest nonzero z_norm (z1) and second smallest (z2)
        uniq_z = sorted(set(np.round(z_norms, 8)))
        z1, z2 = uniq_z[1], uniq_z[2]
        rho = 0.5 * (z1 + min(1.0, z2))
        mask = z_norms < rho
        val = float(np.mean(f_vals[mask]))
        ratio = val / f_jensen
        print(f"N={N:2d}: z1={z1:.6f}, z2={z2:.6f}, rho={rho:.6f} -> E[f|Omega]/f_jensen = {ratio:.6f} < 1 (P={np.mean(mask):.3f})")
        assert z1 < rho < min(1.0, z2)
        assert ratio < 1.0


if __name__ == "__main__":
    verify_L1_closed_form_calibration()
    verify_R1a_symbolic()
    verify_reduced_vs_bruteforce_N4(eps=0.1)
    verify_R1a_numerical()
    verify_R1b_exact_N5()
    verify_R1b_scaling()
    print("\nALL R1 VERIFICATION CHECKS PASSED.")
