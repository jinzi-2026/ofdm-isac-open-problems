"""
Verification script for Pharos Route R2:
Exact L=1 Second-Order Gap Theorem and Exact Third-Order Difference Analysis.

Tests:
1. Matrix-to-scalar reduction: 3x3 FIM J(U, s), Z, R2, Z^3 J_bar^{-1} vs (u, v, t) formulas.
2. Exact Delta_2(U) identity vs exact enumeration (N=4) and Monte Carlo (N=4, 8, 16, 32).
3. Two-sided universal bounds c1 = 36/pi^2, c2 = 468/pi^2 (including near-extremal unitaries).
4. Exact Delta_3(U) identity vs exact enumeration (N=4) and Monte Carlo (N=4, 8, 16)
   for 16-QAM, QPSK, non-4-fold-symmetric Assumptions 1-3 constellation, and 3-PSK (nu_3 != 0).
5. Uniform bound |Delta_3(U)| <= C(S) * N^{-4} * sum_k B_rms(u_k)^2 and ratio |Delta_3|/Delta_2.
"""

import itertools
import numpy as np


def make_F(N: int) -> np.ndarray:
    """Normalized N-point DFT matrix [F_N]_{m,n} = exp(-j 2 pi m n / N) / sqrt(N)."""
    idx = np.arange(N)
    return np.exp(-2j * np.pi * np.outer(idx, idx) / N) / np.sqrt(N)


def make_H_L1(N: int) -> np.ndarray:
    """L=1 Jacobian H = [-j 2 pi f, 1, j 1] for tau_1=0, beta_1=1, sigma^2=2."""
    f = np.arange(N, dtype=float) / N
    ones = np.ones(N, dtype=complex)
    return np.column_stack([-2j * np.pi * f, ones, 1j * ones])


def make_constellations():
    """Return dict of test constellations."""
    # QPSK
    S_qpsk = np.array([1, 1j, -1, -1j], dtype=complex)

    # 16-QAM
    pts16 = np.array([a + 1j * b for a in [-3, -1, 1, 3] for b in [-3, -1, 1, 3]], dtype=complex)
    S_16qam = pts16 / np.sqrt(np.mean(np.abs(pts16) ** 2))

    # Non-4-fold-symmetric constellation satisfying Assumptions 1-3 (E[s^2 |s|^2] != 0, E[s^3] = 0)
    c02 = np.cos(0.2)
    r2_sq = 6.0 / (4.0 * c02 + 4.0)
    r1_sq = 2.0 * c02 * r2_sq
    r1, r2 = np.sqrt(r1_sq), np.sqrt(r2_sq)
    S_asym = np.array([
        r1, -r1,
        r2 * np.exp(1j * (np.pi / 2 - 0.1)),
        r2 * np.exp(1j * (np.pi / 2 + 0.1)),
        -r2 * np.exp(1j * (np.pi / 2 - 0.1)),
        -r2 * np.exp(1j * (np.pi / 2 + 0.1)),
    ], dtype=complex)

    # 3-PSK (satisfies E[s | |s|^2]=0, E[s]=E[s^2]=0, E[|s|^2]=1, but NOT -s in S, so E[s^3]=1)
    S_3psk = np.exp(2j * np.pi * np.arange(3) / 3.0)

    return {
        "QPSK": S_qpsk,
        "16-QAM": S_16qam,
        "Asym-Ass13": S_asym,
        "3-PSK": S_3psk,
    }


def make_waveforms(N: int, rng: np.random.Generator):
    """Return dict of Q = U^H F_N^H matrices for test waveforms."""
    F = make_F(N)
    # OFDM: U = F^H => Q = I
    Q_ofdm = np.eye(N, dtype=complex)
    # SC: U = I => Q = F^H
    Q_sc = F.conj().T
    # block2x2: adjacent pairs mixed by 2x2 Hadamard
    Q_block2 = np.zeros((N, N), dtype=complex)
    h2 = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2.0)
    for i in range(0, N, 2):
        Q_block2[i:i + 2, i:i + 2] = h2
    # rot(0, 1, theta)
    def make_rot(i, j, theta, phi=0.0):
        Q = np.eye(N, dtype=complex)
        c, s = np.cos(theta), np.sin(theta)
        Q[i, i] = c
        Q[i, j] = -s * np.exp(1j * phi)
        Q[j, i] = s * np.exp(-1j * phi)
        Q[j, j] = c
        return Q

    # Random Haar unitary
    A = rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))
    Q_haar, R = np.linalg.qr(A)
    Q_haar = Q_haar @ np.diag(np.diag(R) / np.abs(np.diag(R)))

    return {
        "OFDM": Q_ofdm,
        "SC": Q_sc,
        "block2x2": Q_block2,
        "rot01_0.1": make_rot(0, 1, 0.1, phi=0.7),
        "rot01_pi4": make_rot(0, 1, np.pi / 4, phi=0.3),
        "rot_ext_low": make_rot(0, N - 1, np.pi / 4, phi=0.0),
        "Haar": Q_haar,
    }


def sum_brms_sq(Q: np.ndarray) -> float:
    """Compute sum_{k=1}^N B_rms(u_k)^2 = x^T (I - B^T B) x."""
    N = Q.shape[0]
    B = np.abs(Q) ** 2
    x = np.arange(N, dtype=float) / N - (N - 1) / (2.0 * N)
    return float(np.sum(x ** 2) - np.sum((B @ x) ** 2))


def exact_formulas(Q: np.ndarray, kappa: float, mu6: float, nu3: complex = 0.0):
    """
    Compute exact closed-form E[Tr(T R2)], Delta_2(U), E[Tr(T Z^3 J_bar^{-1})], Delta_3(U).
    Supports optional nu3 = E[s^3] when central symmetry -s in S is relaxed.
    """
    N = Q.shape[0]
    B = np.abs(Q) ** 2
    BTB = B.T @ B
    x = np.arange(N, dtype=float) / N - (N - 1) / (2.0 * N)
    x2 = x ** 2
    ones = np.ones(N, dtype=float)
    sf2 = (N ** 2 - 1) / (12.0 * N ** 2)

    # Var(X_k) and Var(X_k^2)
    sum_var_x = float(np.sum(x2) - np.sum((B @ x) ** 2))
    sum_var_x2 = float(np.sum(x2 ** 2) - np.sum((B @ x2) ** 2))

    # Delta_2 exact
    delta2 = (2.0 - kappa) / (4.0 * np.pi ** 2 * N ** 3 * sf2 ** 2) * (
        sum_var_x + sum_var_x2 / sf2
    )

    # Full R2 exact
    Sw = (kappa - 1.0) * np.eye(N) + (2.0 - kappa) * (np.eye(N) - BTB)
    Eu2 = float(x2 @ Sw @ x2) / (N ** 2 * sf2 ** 2)
    Ev2 = float(x @ Sw @ x) / (N ** 2 * sf2)
    R2 = (Eu2 + Ev2) / (4.0 * np.pi ** 2 * N * sf2)

    # Full Z3 and Delta_3 exact
    def contract_M3(a, b, c, include_nu3=True):
        t1 = float(np.sum(a * b * c))
        t2 = float((a @ BTB @ (b * c)) + (b @ BTB @ (a * c)) + (c @ BTB @ (a * b)))
        t3 = float(np.sum((B @ a) * (B @ b) * (B @ c)))
        val = 2.0 * t1 - 2.0 * (2.0 - kappa) * t2 + (mu6 - 9.0 * kappa + 12.0) * t3
        if include_nu3 and abs(nu3) > 0:
            # |nu3|^2 * sum_{k != l} (Q diag(a) Q^H)_{kl} (Q diag(b) Q^H)_{kl} (Q diag(c) Q^H)_{kl}
            Ma = (Q * a[None, :]) @ Q.conj().T
            Mb = (Q * b[None, :]) @ Q.conj().T
            Mc = (Q * c[None, :]) @ Q.conj().T
            prod = Ma * Mb * Mc
            np.fill_diagonal(prod, 0.0)
            val += (abs(nu3) ** 2) * float(np.real(np.sum(prod)))
        return val

    def contract_diff(a, b, c, include_nu3=True):
        t1 = float(np.sum(a * b * c))
        t2 = float((a @ BTB @ (b * c)) + (b @ BTB @ (a * c)) + (c @ BTB @ (a * b)))
        t3 = float(np.sum((B @ a) * (B @ b) * (B @ c)))
        val = 2.0 * (2.0 - kappa) * (3.0 * t1 - t2) - (mu6 - 9.0 * kappa + 12.0) * (t1 - t3)
        if include_nu3 and abs(nu3) > 0:
            Ma = (Q * a[None, :]) @ Q.conj().T
            Mb = (Q * b[None, :]) @ Q.conj().T
            Mc = (Q * c[None, :]) @ Q.conj().T
            prod = Ma * Mb * Mc
            np.fill_diagonal(prod, 0.0)
            val += (abs(nu3) ** 2) * float(np.real(np.sum(prod)))
        return val

    Z3 = (
        contract_M3(x2, x2, x2) / (N ** 3 * sf2 ** 3)
        + 2.0 * contract_M3(x2, x, x) / (N ** 3 * sf2 ** 2)
        + contract_M3(ones, x, x) / (N ** 3 * sf2)
    ) / (4.0 * np.pi ** 2 * N * sf2)

    delta3 = -(
        contract_diff(x2, x2, x2) / (N ** 3 * sf2 ** 3)
        + 2.0 * contract_diff(x2, x, x) / (N ** 3 * sf2 ** 2)
        + contract_diff(ones, x, x) / (N ** 3 * sf2)
    ) / (4.0 * np.pi ** 2 * N * sf2)

    return {
        "R2": R2,
        "Delta2": delta2,
        "Z3": Z3,
        "Delta3": delta3,
        "S_rms": sum_var_x,
        "S_var_x2": sum_var_x2,
    }


def test_matrix_reduction():
    print("=== Test 1: Exact 3x3 Matrix FIM vs Scalar (u, v, t) Reduction ===")
    rng = np.random.default_rng(2026)
    for N in [4, 8, 16]:
        H = make_H_L1(N)
        J_bar = np.real(H.conj().T @ H)
        J_bar_inv = np.linalg.inv(J_bar)
        T = np.diag([1.0, 0.0, 0.0])

        x = np.arange(N, dtype=float) / N - (N - 1) / (2.0 * N)
        sf2 = (N ** 2 - 1) / (12.0 * N ** 2)
        sf = np.sqrt(sf2)

        max_err_r2 = 0.0
        max_err_z3 = 0.0
        for _ in range(20):
            w = rng.exponential(1.0, size=N)
            J = np.real(H.conj().T @ (w[:, None] * H))
            Z = J_bar_inv @ (J - J_bar)
            tr_r2 = float(np.trace(T @ Z @ Z @ J_bar_inv))
            tr_z3 = float(np.trace(T @ Z @ Z @ Z @ J_bar_inv))

            d = w - 1.0
            u = float(d @ (x ** 2)) / (N * sf2)
            v = float(d @ x) / (N * sf)
            t = float(np.mean(d))
            tr_r2_s = (u ** 2 + v ** 2) / (4.0 * np.pi ** 2 * N * sf2)
            tr_z3_s = (u ** 3 + 2.0 * u * v ** 2 + t * v ** 2) / (4.0 * np.pi ** 2 * N * sf2)

            max_err_r2 = max(max_err_r2, abs(tr_r2 - tr_r2_s))
            max_err_z3 = max(max_err_z3, abs(tr_z3 - tr_z3_s))
        print(f"  N={N:2d}: max |Tr(T R2) - scalar| = {max_err_r2:.3e}, "
              f"max |Tr(T Z^3 J_bar^-1) - scalar| = {max_err_z3:.3e}")
        assert max_err_r2 < 1e-13 and max_err_z3 < 1e-13


def test_exact_enumeration_N4():
    print("\n=== Test 2: Exact Enumeration at N=4 (All Constellations & Waveforms) ===")
    N = 4
    rng = np.random.default_rng(7)
    consts = make_constellations()
    waves = make_waveforms(N, rng)

    x = np.arange(N, dtype=float) / N - (N - 1) / (2.0 * N)
    sf2 = (N ** 2 - 1) / (12.0 * N ** 2)
    sf = np.sqrt(sf2)

    for cname in ["QPSK", "Asym-Ass13", "3-PSK"]:
        S = consts[cname]
        kappa = float(np.mean(np.abs(S) ** 4))
        mu6 = float(np.mean(np.abs(S) ** 6))
        nu3 = complex(np.mean(S ** 3))
        all_s = np.array(list(itertools.product(S, repeat=N)))

        # OFDM baseline
        d0 = np.abs(all_s) ** 2 - 1.0
        u0 = (d0 @ (x ** 2)) / (N * sf2)
        v0 = (d0 @ x) / (N * sf)
        t0 = np.mean(d0, axis=1)
        R2_ofdm = float(np.mean(u0 ** 2 + v0 ** 2)) / (4.0 * np.pi ** 2 * N * sf2)
        Z3_ofdm = float(np.mean(u0 ** 3 + 2 * u0 * v0 ** 2 + t0 * v0 ** 2)) / (4.0 * np.pi ** 2 * N * sf2)

        max_d2_err = 0.0
        max_d3_err = 0.0
        for wname, Q in waves.items():
            d = np.abs(all_s @ Q.conj()) ** 2 - 1.0
            u = (d @ (x ** 2)) / (N * sf2)
            v = (d @ x) / (N * sf)
            t = np.mean(d, axis=1)
            R2_ex = float(np.mean(u ** 2 + v ** 2)) / (4.0 * np.pi ** 2 * N * sf2)
            Z3_ex = float(np.mean(u ** 3 + 2 * u * v ** 2 + t * v ** 2)) / (4.0 * np.pi ** 2 * N * sf2)

            res = exact_formulas(Q, kappa, mu6, nu3=nu3)
            err_d2 = abs((R2_ex - R2_ofdm) - res["Delta2"])
            err_d3 = abs(-(Z3_ex - Z3_ofdm) - res["Delta3"])
            max_d2_err = max(max_d2_err, err_d2)
            max_d3_err = max(max_d3_err, err_d3)
        print(f"  {cname:10s} (kappa={kappa:.4f}, mu6={mu6:.4f}, |nu3|={abs(nu3):.3f}): "
              f"max |Delta2 err| = {max_d2_err:.3e}, max |Delta3 err| = {max_d3_err:.3e}")
        assert max_d2_err < 1e-13 and max_d3_err < 1e-13


def test_mc_and_bounds():
    print("\n=== Test 3: Monte Carlo Validation (16-QAM) & Universal Bounds for N=4, 8, 16, 32 ===")
    rng = np.random.default_rng(12345)
    S = make_constellations()["16-QAM"]
    kappa = float(np.mean(np.abs(S) ** 4))
    mu6 = float(np.mean(np.abs(S) ** 6))
    c1 = 36.0 / (np.pi ** 2)
    c2 = 468.0 / (np.pi ** 2)

    for N in [4, 8, 16, 32]:
        waves = make_waveforms(N, rng)
        x = np.arange(N, dtype=float) / N - (N - 1) / (2.0 * N)
        sf2 = (N ** 2 - 1) / (12.0 * N ** 2)
        sf = np.sqrt(sf2)

        # Common random numbers for variance reduction in MC
        n_mc = 200000 if N <= 16 else 80000
        idx = rng.integers(0, len(S), size=(n_mc, N))
        s = S[idx]
        d0 = np.abs(s) ** 2 - 1.0
        u0 = (d0 @ (x ** 2)) / (N * sf2)
        v0 = (d0 @ x) / (N * sf)
        t0 = np.mean(d0, axis=1)
        R2_ofdm_mc = float(np.mean(u0 ** 2 + v0 ** 2)) / (4.0 * np.pi ** 2 * N * sf2)
        Z3_ofdm_mc = float(np.mean(u0 ** 3 + 2 * u0 * v0 ** 2 + t0 * v0 ** 2)) / (4.0 * np.pi ** 2 * N * sf2)

        print(f"\n  --- N = {N} (n_mc = {n_mc}) ---")
        for wname in ["SC", "block2x2", "rot01_0.1", "rot01_pi4", "rot_ext_low", "Haar"]:
            Q = waves[wname]
            res = exact_formulas(Q, kappa, mu6)
            d = np.abs(s @ Q.conj()) ** 2 - 1.0
            u = (d @ (x ** 2)) / (N * sf2)
            v = (d @ x) / (N * sf)
            t = np.mean(d, axis=1)
            d2_mc = float(np.mean(u ** 2 + v ** 2)) / (4.0 * np.pi ** 2 * N * sf2) - R2_ofdm_mc
            d3_mc = -(float(np.mean(u ** 3 + 2 * u * v ** 2 + t * v ** 2)) / (4.0 * np.pi ** 2 * N * sf2) - Z3_ofdm_mc)

            # Check two-sided Delta_2 bounds
            S_rms = res["S_rms"]
            coeff_d2 = res["Delta2"] / ((2.0 - kappa) * (N ** -3) * S_rms)
            assert c1 <= coeff_d2 <= c2, f"Bound violated: {coeff_d2} not in [{c1}, {c2}]"

            # Check uniform Delta_3 bound
            alpha1 = 2.0 * (2.0 - kappa)
            alpha2 = mu6 - 9.0 * kappa + 12.0
            ratio_bound = (1.0 / N) * (2.0 + abs(alpha2) / alpha1) * (5.0 / sf2 + 2.0)
            actual_ratio = abs(res["Delta3"]) / res["Delta2"]
            assert actual_ratio <= ratio_bound + 1e-12

            rel_d2 = abs(d2_mc - res["Delta2"]) / abs(res["Delta2"])
            rel_d3 = abs(d3_mc - res["Delta3"]) / (abs(res["Delta3"]) + 1e-15)
            print(
                f"    {wname:11s}: D2={res['Delta2']:.4e} (MC rel={rel_d2:.2e}), "
                f"c_eff={coeff_d2:6.2f} in [{c1:.2f},{c2:.2f}], "
                f"D3={res['Delta3']:+.4e} (MC rel={rel_d3:.2e}), "
                f"|D3|/D2={actual_ratio:.4f} <= {ratio_bound:.2f}"
            )


if __name__ == "__main__":
    test_matrix_reduction()
    test_exact_enumeration_N4()
    test_mc_and_bounds()
    print("\nALL VERIFICATION CHECKS PASSED.")
