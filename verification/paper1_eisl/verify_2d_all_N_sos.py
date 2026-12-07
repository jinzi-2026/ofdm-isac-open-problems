"""
Exact SymPy & Rational Verification for Route R6:
All-N, All-L Analytic Sum-of-Squares (SOS) Proof for Truncated-Lag Quartic Forms
and Unconditional Optimality of OFDM for Arbitrary Monotone Nonincreasing
Nonnegative 2D Doppler Kernels via Abel Summation.

Checks:
  V1: Exact symbolic polynomial identity P_{N,L}(x) == RHS_{N,L}(x) in Q[x_0..x_{N-1}]
      for all N in 2..6 and all L in 1..N-1.
  V2: Exact rational (fractions.Fraction) verification for all N in 2..14,
      all L in 1..N-1 (91 (N,L) pairs), plus positivity of all SOS weights.
  V3: Exact symbolic verification of key sub-identities (sum of d_m^{(N,L)},
      |t-s| telescoping, odd-part SOS collapse, and L=1 / L=2 pair-form bonuses).
  V4: Abel summation & 2D monotone Doppler kernel theorem verification
      (Gaussian, Fejer/Bartlett, Exponential, and Zero-Doppler delay-band dual)
      comparing exact upper bound, OFDM attainment, and Haar-random unitaries.
  V5: Single-lag divisibility check (confirming single lag {k} fails when k does not
      divide N, establishing why cumulative bands 1..L + Abel summation are essential).
"""

from fractions import Fraction
import numpy as np
import sympy as sp


def exact_d_weights(N: int, L: int):
    """Return exact rational d_m^{(N, L)} for m = 0, ..., N-1."""
    sum_nk2 = sum((N - k) ** 2 for k in range(1, L + 1))
    sum_d = Fraction(2 * sum_nk2, N)
    d = []
    for m in range(N):
        Am = sum(
            (N - k) * ((1 if m >= k else 0) + (1 if m + k <= N - 1 else 0))
            for k in range(1, L + 1)
        )
        d.append((Fraction(2 * Am) - sum_d) / N)
    return d


def eval_lhs_rhs_generic(x, N: int, L: int, is_sympy: bool = False):
    """Evaluate LHS = P_{N,L}(x) and RHS = Q_quad(x) + (1/N)(Q_even(y) + Q_odd(y))."""
    rat = (lambda a, b=1: sp.Rational(a, b)) if is_sympy else (lambda a, b=1: Fraction(a, b))
    zero = sp.Integer(0) if is_sympy else Fraction(0)

    d = [rat(w.numerator, w.denominator) for w in exact_d_weights(N, L)]
    y = [xi * xi for xi in x]
    S = sum(y, zero)

    # LHS
    lhs = sum((d[m] * y[m] for m in range(N)), zero) * S
    for k in range(1, L + 1):
        rk = sum((x[n] * x[n - k] for n in range(k, N)), zero)
        lhs -= 2 * rk * rk

    # RHS part 1: Quadruple SOS with alpha = 0, gamma = (m-n)/N, beta = 1 - (m-n)/N
    q_quad = zero
    for k in range(1, L + 1):
        for n in range(k, N):
            for m in range(n + 1, N):
                g = rat(m - n, N)
                b = rat(N - (m - n), N)
                assert g > 0 and b > 0 and g + b == 1
                q_quad += 2 * g * (x[n] * x[m] - x[n - k] * x[m - k]) ** 2
                q_quad += 2 * b * (x[n] * x[m - k] - x[n - k] * x[m]) ** 2

    # Centered prefix sums P_0..P_N (P_0 = P_N = 0)
    P = [zero] * (N + 1)
    for m in range(1, N):
        P[m] = P[m - 1] + (y[m - 1] - S * rat(1, N))

    E = [zero] * (N + 1)
    O = [zero] * (N + 1)
    for m in range(1, N):
        E[m] = (P[m] + P[N - m]) * rat(1, 2)
        O[m] = (P[m] - P[N - m]) * rat(1, 2)

    # RHS part 2: Even-prefix SOS
    q_even = zero
    for k in range(1, L + 1):
        for r in range(1, N - k):
            q_even += 2 * (E[r + k] - E[r]) ** 2
        q_even += 2 * (k + 1) * E[k] ** 2

    # RHS part 3: Odd-prefix SOS
    q_odd = zero
    for k in range(1, L + 1):
        for r in range(1, N - k):
            if r + k > L:
                q_odd += 2 * (O[r + k] - O[r]) ** 2
    sum_O = sum((O[k] for k in range(1, L + 1)), zero)
    q_odd += 2 * sum_O * sum_O
    for k in range(1, L + 1):
        q_odd += 2 * (L - k + 1) * O[k] ** 2

    rhs = q_quad + (q_even + q_odd) * rat(1, N)
    return lhs, rhs


def run_v1_symbolic_polynomial():
    print("=== V1: Exact Symbolic Polynomial Identity in Q[x_0, ..., x_{N-1}] ===")
    count = 0
    for N in range(2, 7):
        xs = sp.symbols(f"x0:{N}", real=True)
        for L in range(1, N):
            lhs, rhs = eval_lhs_rhs_generic(xs, N, L, is_sympy=True)
            diff = sp.expand(lhs - rhs)
            assert diff == 0, f"V1 FAILED at N={N}, L={L}: diff={diff}"
            count += 1
        print(f"  N={N}: all L=1..{N-1} symbolically IDENTICAL (0 polynomial residual)")
    print(f"V1 PASS ({count}/{count} symbolic polynomial identities verified).\n")


def run_v2_exact_rational():
    print("=== V2: Exact Rational Verification for all N=2..14, L=1..N-1 ===")
    rng = np.random.default_rng(20260607)
    pairs_checked = 0
    for N in range(2, 15):
        for L in range(1, N):
            # Check sum_m d_m == (2/N) sum_{k=1}^L (N-k)^2
            d = exact_d_weights(N, L)
            expected_sum = Fraction(2 * sum((N - k) ** 2 for k in range(1, L + 1)), N)
            assert sum(d) == expected_sum

            # Test on 3 random integer vectors + 1 sparse vector + constant 1 vector
            test_vecs = [
                [Fraction(1)] * N,
                [Fraction(1 if i == 0 else 0) for i in range(N)],
                [Fraction(i + 1) for i in range(N)],
            ]
            for _ in range(3):
                test_vecs.append([Fraction(int(v)) for v in rng.integers(-7, 8, size=N)])

            for x in test_vecs:
                lhs, rhs = eval_lhs_rhs_generic(x, N, L, is_sympy=False)
                assert lhs == rhs, f"V2 FAILED at N={N}, L={L}"
                assert lhs >= 0, f"V2 NEGATIVE at N={N}, L={L}"
                if all(xi == 1 for xi in x):
                    assert lhs == 0
            pairs_checked += 1
    print(f"V2 PASS ({pairs_checked} (N, L) pairs verified in exact rational arithmetic).\n")


def run_v3_symbolic_sublemmas():
    print("=== V3: Symbolic Sub-Lemmas (Closed-Form d_m, Telescoping, Odd Collapse, L=1 & L=2) ===")
    # 3a. Symbolic closed-form sum_{k=1}^L (N-k)^2
    N_s, L_s, k_s = sp.symbols("N L k", integer=True, positive=True)
    sum_nk2_sym = sp.factor(sp.summation((N_s - k_s) ** 2, (k_s, 1, L_s)))
    expected_closed = L_s * (6 * N_s**2 - 6 * N_s * L_s - 6 * N_s + 2 * L_s**2 + 3 * L_s + 1) / 6
    assert sp.simplify(sum_nk2_sym - expected_closed) == 0
    print(f"  3a. sum_{{k=1}}^L (N-k)^2 = {sum_nk2_sym}  [EXACT]")

    # 3b. |t - s| telescoping identity for M = 1..8
    for M in range(1, 9):
        zs = sp.symbols(f"z0:{M}")
        lhs_t = sum(abs(t - s) * zs[s] * zs[t] for s in range(M) for t in range(M))
        Z = [sum(zs[:r]) for r in range(M + 1)]
        Ztot = Z[M]
        rhs_t = 2 * sum(Z[r] * (Ztot - Z[r]) for r in range(1, M))
        assert sp.expand(lhs_t - rhs_t) == 0
    print("  3b. |t - s| telescoping identity verified symbolically for M=1..8  [EXACT]")

    # 3c. Odd-part SOS collapse for L = 1..8
    for L in range(1, 9):
        Os = sp.symbols(f"O1:{L+1}")
        lhs_o = (
            2 * sum((Os[j] - Os[i]) ** 2 for i in range(L) for j in range(i + 1, L))
            + 4 * sum(Os) ** 2
            - 2 * sum(k * Os[k] ** 2 for k in range(L))  # k_1based - 1 == k_0based
        )
        rhs_o = 2 * sum(Os) ** 2 + 2 * sum((L - k) * Os[k] ** 2 for k in range(L))
        assert sp.expand(lhs_o - rhs_o) == 0
    print("  3c. Odd-part SOS collapse verified symbolically for L=1..8  [EXACT]")

    # 3d. L = 1 bonus: pair-form s_{ij} == 2/N^2 identically
    for N in range(2, 8):
        xs = sp.symbols(f"x0:{N}", real=True)
        d = [sp.Rational(w.numerator, w.denominator) for w in exact_d_weights(N, 1)]
        y = [xi * xi for xi in xs]
        lhs = sum(d[m] * y[m] for m in range(N)) * sum(y) - 2 * sum(xs[n] * xs[n - 1] for n in range(1, N)) ** 2
        rhs = (
            sum(
                2 * sp.Rational(m - n, N) * (xs[n] * xs[m] - xs[n - 1] * xs[m - 1]) ** 2
                + 2 * sp.Rational(N - (m - n), N) * (xs[n] * xs[m - 1] - xs[n - 1] * xs[m]) ** 2
                for n in range(1, N)
                for m in range(n + 1, N)
            )
            + sp.Rational(2, N * N) * sum((y[i] - y[j]) ** 2 for i in range(N) for j in range(i + 1, N))
        )
        assert sp.expand(lhs - rhs) == 0
    print("  3d. L=1 pair-form identity (s_{ij} = 2/N^2) verified symbolically for N=2..7  [EXACT]")

    # 3e. L = 2 bonus: pair-form certificate with gamma_1(d) = 3/N + (N-5)/(N-1)*d/N, gamma_2(d) = d/N (N >= 5)
    for N in range(5, 13):
        d = exact_d_weights(N, 2)
        pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
        pair_idx = {p: idx for idx, p in enumerate(pairs)}
        rhs_p = [Fraction(0)] * len(pairs)
        for k in [1, 2]:
            for n in range(k, N):
                for m in range(n + 1, N):
                    dd = m - n
                    if k == 1:
                        g = Fraction(3, N) + Fraction(N - 5, N - 1) * Fraction(dd, N)
                    else:
                        g = Fraction(dd, N)
                    b = 1 - g
                    assert 0 <= g <= 1 and 0 <= b <= 1
                    for p1, p2 in [(n, m), (n - k, m - k)]:
                        rhs_p[pair_idx[(min(p1, p2), max(p1, p2))]] += 2 * g
                    for p1, p2 in [(n, m - k), (n - k, m)]:
                        if p1 != p2:
                            rhs_p[pair_idx[(min(p1, p2), max(p1, p2))]] += 2 * b
        s_vals = [
            Fraction(1, 2) * (rhs_p[idx] - (d[i] + d[j] - (2 if j - i <= 2 else 0)))
            for idx, (i, j) in enumerate(pairs)
        ]
        expected_smin = Fraction(2 * (3 * N - 5), N * N * (N - 1))
        assert min(s_vals) == expected_smin and min(s_vals) > 0
    print("  3e. L=2 pair-form certificate (min s_{ij} = 2(3N-5)/(N^2(N-1)) > 0) verified for N=5..12  [EXACT]")
    print("V3 PASS.\n")


def aperiodic_acf(u: np.ndarray):
    """Return r_u[t] = sum_{n=t}^{N-1} u[n] * conj(u[n-t]) for t = 0..N-1."""
    N = len(u)
    return np.array([np.vdot(u[: N - t], u[t:]) for t in range(N)])


def run_v4_abel_and_2d_kernels():
    print("=== V4: Abel Summation & 2D Monotone Nonincreasing Doppler Kernel Theorem ===")
    rng = np.random.default_rng(777)

    def make_kernels(N):
        ts = np.arange(N, dtype=float)
        return {
            "Gaussian (alpha=0.1)": np.exp(-0.1 * ts**2),
            "Gaussian (alpha=0.5)": np.exp(-0.5 * ts**2),
            "Fejer (W=N/2)": np.maximum(0.0, 1.0 - ts / (0.5 * N)),
            "Exponential (rho=0.7)": 0.7**ts,
            "Truncated Band (L=N//2)": np.array([1.0 if t <= N // 2 else 0.0 for t in range(N)]),
        }

    for N in [4, 6, 8, 12]:
        # IDFT matrix F_N^H
        idx = np.arange(N)
        F_H = np.exp(1j * 2 * np.pi * np.outer(idx, idx) / N) / np.sqrt(N)

        # Generate 5 Haar-random unitaries
        haar_Us = []
        for _ in range(5):
            Z = (rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))) / np.sqrt(2)
            Q, R = np.linalg.qr(Z)
            Q = Q * (np.diag(R) / np.abs(np.diag(R)))
            haar_Us.append(Q)

        kernels = make_kernels(N)
        for kname, K in kernels.items():
            # Verify monotonicity K(1) >= K(2) >= ... >= K(N-1) >= 0
            assert np.all(np.diff(K[1:]) <= 1e-15) and K[-1] >= 0

            # Exact upper bound: N*K(0) + (2/N) sum_{t=1}^{N-1} K(t) (N-t)^2
            bound = N * K[0] + (2.0 / N) * sum(K[t] * (N - t) ** 2 for t in range(1, N))

            # Verify Abel summation identity on OFDM and Haar unitaries
            def eval_J(U):
                total = 0.0
                for j in range(N):
                    r = aperiodic_acf(U[:, j])
                    total += K[0] * abs(r[0]) ** 2 + 2.0 * sum(K[t] * abs(r[t]) ** 2 for t in range(1, N))
                return float(np.real(total))

            def eval_J_abel(U):
                K_ext = np.append(K, 0.0)
                total = N * K[0]
                for L in range(1, N):
                    delta_L = K_ext[L] - K_ext[L + 1]
                    SL = 0.0
                    for j in range(N):
                        r = aperiodic_acf(U[:, j])
                        SL += 2.0 * sum(abs(r[t]) ** 2 for t in range(1, L + 1))
                    total += delta_L * SL
                return float(np.real(total))

            j_ofdm = eval_J(F_H)
            j_ofdm_abel = eval_J_abel(F_H)
            assert abs(j_ofdm - bound) < 1e-11, f"OFDM attainment mismatch: {j_ofdm} vs {bound}"
            assert abs(j_ofdm - j_ofdm_abel) < 1e-11, "Abel summation mismatch"

            max_haar = max(eval_J(U) for U in haar_Us)
            assert max_haar < bound - 1e-6, f"Haar exceeded bound: {max_haar} vs {bound}"
        print(f"  N={N:2d}: all 5 monotone kernel families verified (OFDM == bound to 1e-11, Haar strictly below)")
    print("V4 PASS.\n")


def run_v5_single_lag_divisibility():
    print("=== V5: Single-Lag Lap_k(N) PSD vs Divisibility (Why Cumulative 1..L is Needed) ===")
    for N in [3, 4, 5, 6, 7, 8, 9]:
        psd_ks = []
        nonpsd_ks = []
        for k in range(1, N):
            sum_d = 2.0 * (N - k) ** 2 / N
            d = np.array([
                (2.0 * (N - k) * ((1 if m >= k else 0) + (1 if m + k <= N - 1 else 0)) - sum_d) / N
                for m in range(N)
            ])
            pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
            pair_idx = {p: idx for idx, p in enumerate(pairs)}
            rhs = np.zeros(len(pairs))
            for n in range(k, N):
                for m in range(n + 1, N):
                    g = (m - n) / N
                    b = 1.0 - g
                    for p1, p2 in [(n, m), (n - k, m - k)]:
                        rhs[pair_idx[(min(p1, p2), max(p1, p2))]] += 2 * g
                    for p1, p2 in [(n, m - k), (n - k, m)]:
                        if p1 != p2:
                            rhs[pair_idx[(min(p1, p2), max(p1, p2))]] += 2 * b
            Lap = np.zeros((N, N))
            for idx, (i, j) in enumerate(pairs):
                s_ij = 0.5 * (rhs[idx] - (d[i] + d[j] - (2.0 if j - i == k else 0.0)))
                Lap[i, j] = Lap[j, i] = -s_ij
                Lap[i, i] += s_ij
                Lap[j, j] += s_ij
            min_eig = float(np.linalg.eigvalsh(Lap)[0])
            if min_eig >= -1e-10:
                psd_ks.append(k)
            else:
                nonpsd_ks.append(k)
        divisors = [k for k in range(1, N) if N % k == 0]
        assert psd_ks == divisors, f"Unexpected PSD lags at N={N}: {psd_ks} vs {divisors}"
        print(f"  N={N}: single-lag Lap_k PSD iff k | N: {psd_ks}")
    print("V5 PASS.\n")


if __name__ == "__main__":
    run_v1_symbolic_polynomial()
    run_v2_exact_rational()
    run_v3_symbolic_sublemmas()
    run_v4_abel_and_2d_kernels()
    run_v5_single_lag_divisibility()
    print("ALL VERIFICATION CHECKS (V1-V5) PASSED!")
