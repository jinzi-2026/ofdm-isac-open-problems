#!/usr/bin/env python3
"""
Verification script for Pharos Worker P3:
3-PSK P-ACF VISML Uniqueness Resolution for all N >= 2.

Verifies:
1. N = 2: Exact symbolic proof that Var(||V s||_4^4) = (1/2) sin^4(2*theta)
   (and VISML_P = 2 sin^4(2*theta)), so uniqueness HOLDS at N = 2.
2. N = 3: Exact symbolic proof that V_3 = F_3 diag(1, zeta, zeta^2) (zeta = exp(i*2*pi/9))
   is unitary, non-permutation (|V_{nk}|^2 = 1/3), and satisfies ||V_3 s||_4^4 = 5
   identically for all 27 tuples s in S_3^3 (Var = 0), refuting uniqueness for all N >= 3.
3. Exact symbolic verification of the stronger profile-invariance theorem:
   the multiset {| (V_3 s)_n |^2 : n=0,1,2} is identically {lambda_1, lambda_2, lambda_4}
   with lambda_k = (1/3)(1 + 2 cos(2*pi*k/9))^2, and sum lambda_k = 3, sum lambda_k^2 = 5,
   sum lambda_k^3 = 10.
4. Exact Fourier coefficient verification on Z_3^3 for F_3 diag(e^{i phi_0}, e^{i phi_1}, e^{i phi_2}).
5. Exact enumeration for N = 3, 4, 5, 6 of V_*^(N) = diag(V_3, I_{N-3}) (and k copies of V_3).
6. Multi-start BFGS over U(N) for N = 2, 3, 4 (fixed seeds).
"""

import itertools
import numpy as np
import sympy as sp
from scipy.linalg import expm
from scipy.optimize import minimize


def verify_n2_symbolic():
    print("=" * 72)
    print("1. EXACT SYMBOLIC VERIFICATION FOR N = 2 (3-PSK)")
    print("=" * 72)
    theta, phi = sp.symbols("theta phi", real=True)
    omega = sp.exp(sp.I * 2 * sp.pi / 3)
    S3 = [sp.Integer(1), omega, omega**2]

    V = sp.Matrix([
        [sp.cos(theta), sp.sin(theta) * sp.exp(sp.I * phi)],
        [-sp.sin(theta), sp.cos(theta) * sp.exp(sp.I * phi)],
    ])
    # Verify unitarity
    unitary_err = sp.simplify(V.H * V - sp.eye(2))
    assert unitary_err == sp.zeros(2), f"N=2 V not unitary: {unitary_err}"

    W_vals = []
    for s0 in S3:
        for s1 in S3:
            v = V * sp.Matrix([s0, s1])
            w = sp.expand_complex(v[0] * sp.conjugate(v[0]))**2 + sp.expand_complex(v[1] * sp.conjugate(v[1]))**2
            W_vals.append(sp.trigsimp(sp.expand(w)))

    mean_W = sp.trigsimp(sum(W_vals) / sp.Integer(9))
    var_W = sp.trigsimp(sum((w - mean_W)**2 for w in W_vals) / sp.Integer(9))
    target_var = sp.Rational(1, 2) * sp.sin(2 * theta)**4
    diff = sp.trigsimp(var_W - target_var)
    print(f"E[||V s||_4^4]   = {mean_W}")
    print(f"Var(||V s||_4^4) = {var_W}")
    print(f"Difference from (1/2)*sin^4(2*theta): {diff}")
    assert diff == 0, f"N=2 variance mismatch: {diff}"
    print("PASS: N = 2 exact closed-form Var(||V s||_4^4) = (1/2) sin^4(2*theta) verified.")
    print("      (Hence VISML_P(V) = N^2 Var(||V s||_4^4) = 2 sin^4(2*theta) = 0 iff V is complex perm.)")


def verify_n3_symbolic():
    print("\n" + "=" * 72)
    print("2. EXACT SYMBOLIC VERIFICATION FOR N = 3 COUNTEREXAMPLE V_3")
    print("=" * 72)
    # Work in the cyclotomic field Q(zeta) where zeta = exp(i*2*pi/9),
    # minimal polynomial Phi_9(x) = x^6 + x^3 + 1.
    z = sp.Symbol("z")
    Phi9 = z**6 + z**3 + 1
    # Helper to reduce Laurent polynomial in z (z^9 = 1, z^{-1} = z^8) mod Phi_9(z)
    def red(expr):
        # Replace negative powers or powers >= 9 via Poly mod (z^9 - 1), then mod Phi_9
        expr = sp.expand(expr)
        # Convert to polynomial in z using z^9 = 1
        p = sp.Poly(expr, z)
        # Reduce mod Phi9
        _, rem = sp.div(p, sp.Poly(Phi9, z), domain="QQ")
        return rem.as_expr()

    # For z = exp(i*2*pi/9), conjugate(z^k) = z^(9 - k mod 9), omega = z^3
    def conj_z(expr):
        # Substitute z -> z^8 (since z^9 = 1)
        return red(sp.expand(expr.subs(z, z**8)))

    # Construct sqrt(3) * V_3 with entries z^(3*n*k + k) for n, k in {0, 1, 2}
    # Entry (n, k) is (1/sqrt(3)) * omega^(n*k) * zeta^k = (1/sqrt(3)) * z^((3*n*k + k) % 9)
    M = [[z**((3 * n * k + k) % 9) for k in range(3)] for n in range(3)]

    # 2a. Verify unitarity: (1/3) M^H M = I_3
    for a in range(3):
        for b in range(3):
            ip = sum(conj_z(M[n][a]) * M[n][b] for n in range(3))
            ip_red = red(ip)
            expected = 3 if a == b else 0
            assert ip_red == expected, f"Unitarity failed at ({a},{b}): {ip_red}"
    print("PASS: V_3^H V_3 = I_3 verified exactly in Q(zeta_9).")

    # 2b. Verify all |V_{nk}|^2 = 1/3
    for n in range(3):
        for k in range(3):
            mod2 = red(M[n][k] * conj_z(M[n][k]))
            assert mod2 == 1, f"|sqrt(3) V_{n}{k}|^2 != 1: {mod2}"
    print("PASS: |V_{n,k}|^2 = 1/3 for all n, k in {0,1,2} (non-permutation).")

    # 2c. Verify ||V_3 s||_4^4 = 5 identically over all 27 tuples s in S_3^3
    W_all = []
    for m0, m1, m2 in itertools.product(range(3), repeat=3):
        s_vec = [z**(3 * m0), z**(3 * m1), z**(3 * m2)]
        # sqrt(3) * (V_3 s)_n
        y_scaled = [sum(M[n][k] * s_vec[k] for k in range(3)) for n in range(3)]
        # 3 * |(V_3 s)_n|^2
        mod2_scaled = [red(y_scaled[n] * conj_z(y_scaled[n])) for n in range(3)]
        # 9 * ||V_3 s||_4^4 = sum_n (3 |(V_3 s)_n|^2)^2
        W9 = red(sum(m2**2 for m2 in mod2_scaled))
        assert W9 == 45, f"Failed at {(m0, m1, m2)}: 9*W = {W9} != 45"
        # Also check 3 * ||V_3 s||_2^2 = 9 and 27 * ||V_3 s||_6^6 = 270
        W3_l2 = red(sum(mod2_scaled))
        W27_l6 = red(sum(m2**3 for m2 in mod2_scaled))
        assert W3_l2 == 9, f"L2 norm failed at {(m0, m1, m2)}: {W3_l2}"
        assert W27_l6 == 270, f"L6 norm failed at {(m0, m1, m2)}: {W27_l6}"
        W_all.append(W9 / sp.Integer(9))

    print("PASS: ||V_3 s||_4^4 = 5 EXACTLY for all 27 tuples s in S_3^3 (Var = 0).")
    print("PASS: ||V_3 s||_6^6 = 10 EXACTLY for all 27 tuples s in S_3^3 (Var = 0).")

    # 2d. Verify exact profile-invariance identity g_c(n) = g_{(c+2)%3}((n+c)%3)
    def g(c, n):
        expr = 1 + z**((3 * n + 1) % 9) + z**((6 * n + 3 * c + 2) % 9)
        return red(expr * conj_z(expr))

    for c in range(3):
        for n in range(3):
            lhs = g(c, n)
            rhs = g((c + 2) % 3, (n + c) % 3)
            assert lhs == rhs, f"Identity failed at c={c}, n={n}: {lhs} != {rhs}"
    print("PASS: Exact cyclic identity g_c(n) = g_{c+2 mod 3}(n+c mod 3) verified for all n, c in Z_3.")

    # 2e. Verify closed-form eigenvalues lambda_k = (1/3)(1 + 2 cos(2*pi*k/9))^2 for k in {1, 2, 4}
    # In Q(zeta_9), 2 cos(2*pi*k/9) = z^k + z^(9-k)
    lams_scaled = [red((1 + z**k + z**(9 - k))**2) for k in (1, 2, 4)]
    # Check they match {g(0, 0), g(0, 1), g(0, 2)} as a set
    g0_set = {g(0, n) for n in range(3)}
    assert set(lams_scaled) == g0_set, "Profile set mismatch!"
    s1 = red(sum(lams_scaled))
    s2 = red(sum(x**2 for x in lams_scaled))
    s3 = red(sum(x**3 for x in lams_scaled))
    assert s1 == 9 and s2 == 45 and s3 == 270
    print("PASS: Squared-modulus profile {lambda_1, lambda_2, lambda_4} verified:")
    print(f"      sum lambda_k = {s1}/3 = 3, sum lambda_k^2 = {s2}/9 = 5, sum lambda_k^3 = {s3}/27 = 10.")

    # 2f. Verify exact Fourier coefficient on Z_3^3 for F_3 diag(e^{i phi_0}, e^{i phi_1}, e^{i phi_2})
    p0, p1, p2 = sp.symbols("phi_0 phi_1 phi_2", real=True)
    phis = [p0, p1, p2]
    w_sym = sp.exp(sp.I * 2 * sp.pi / 3)
    # Build V_gen
    V_gen = sp.Matrix([[w_sym**(n * k) * sp.exp(sp.I * phis[k]) / sp.sqrt(3) for k in range(3)] for n in range(3)])
    # Compute Fourier coefficient of s_0 s_1 s_2: (1/27) sum_s W(s) conj(s_0 s_1 s_2)
    # Using our formula: (2/3) * (e^{i(p1+p2-2p0)} + e^{i(p0+p2-2p1)} + e^{i(p0+p1-2p2)})
    coeff_formula = sp.Rational(2, 3) * (
        sp.exp(sp.I * (p1 + p2 - 2 * p0))
        + sp.exp(sp.I * (p0 + p2 - 2 * p1))
        + sp.exp(sp.I * (p0 + p1 - 2 * p2))
    )
    # Compute direct formula from subcase 2b
    coeff_direct = 2 * sum(
        sp.conjugate(V_gen[n, 0])**2 * V_gen[n, 1] * V_gen[n, 2]
        + sp.conjugate(V_gen[n, 1])**2 * V_gen[n, 0] * V_gen[n, 2]
        + sp.conjugate(V_gen[n, 2])**2 * V_gen[n, 0] * V_gen[n, 1]
        for n in range(3)
    )
    diff_f = sp.simplify(coeff_direct - coeff_formula)
    assert diff_f == 0, f"Fourier coeff mismatch: {diff_f}"
    print("PASS: Exact 3-variable Fourier coefficient W_hat(s_0 s_1 s_2) formula verified.")


def verify_higher_N_enumeration():
    print("\n" + "=" * 72)
    print("3. EXACT ENUMERATION FOR N = 3, 4, 5, 6 (BLOCK-DIAGONAL EXTENSIONS)")
    print("=" * 72)
    omega = np.exp(2j * np.pi / 3)
    zeta = np.exp(2j * np.pi / 9)
    S3 = np.array([1.0 + 0j, omega, omega**2])

    F3 = np.array([
        [1, 1, 1],
        [1, omega, omega**2],
        [1, omega**2, omega],
    ], dtype=complex) / np.sqrt(3)
    V3 = F3 @ np.diag([1.0, zeta, zeta**2])

    for N in (3, 4, 5, 6):
        V = np.eye(N, dtype=complex)
        V[:3, :3] = V3
        assert np.allclose(V.conj().T @ V, np.eye(N), atol=1e-14)
        S = np.array(list(itertools.product(S3, repeat=N)))  # (3^N, N)
        Vs = S @ V.T
        W = np.sum(np.abs(Vs)**4, axis=1)
        expected = N + 2.0
        max_err = np.max(np.abs(W - expected))
        var_W = np.var(W)
        print(f"N={N} (3^N={len(S):3d}): V_3 (+) I_{N-3}  =>  max|W - {int(expected)}| = {max_err:.3e}, Var(W) = {var_W:.3e}")
        assert max_err < 1e-13 and var_W < 1e-26

    # Also test two blocks V_3 (+) V_3 at N = 6
    V6_2 = np.zeros((6, 6), dtype=complex)
    V6_2[:3, :3] = V3
    V6_2[3:, 3:] = V3
    S6 = np.array(list(itertools.product(S3, repeat=6)))
    W6_2 = np.sum(np.abs(S6 @ V6_2.T)**4, axis=1)
    max_err_2 = np.max(np.abs(W6_2 - 10.0))
    var_2 = np.var(W6_2)
    print(f"N=6 (3^6=729): V_3 (+) V_3  =>  max|W - 10| = {max_err_2:.3e}, Var(W) = {var_2:.3e}")
    assert max_err_2 < 1e-13 and var_2 < 1e-26
    print("PASS: All block-diagonal extensions verified by exact enumeration.")


def verify_numerical_search():
    print("\n" + "=" * 72)
    print("4. MULTI-START RIEMANNIAN/LIE-ALGEBRA BFGS CHECK (N = 2, 3, 4)")
    print("=" * 72)
    omega = np.exp(2j * np.pi / 3)
    S3 = np.array([1.0 + 0j, omega, omega**2])

    def skew_to_unitary(x, N):
        A = np.zeros((N, N), dtype=complex)
        idx = 0
        for i in range(N):
            A[i, i] = 1j * x[idx]
            idx += 1
            for j in range(i + 1, N):
                val = x[idx] + 1j * x[idx + 1]
                idx += 2
                A[i, j] = val
                A[j, i] = -np.conj(val)
        return expm(A)

    for N, n_starts, seed in [(2, 20, 1), (3, 40, 2), (4, 30, 3)]:
        rng = np.random.default_rng(seed)
        S = np.array(list(itertools.product(S3, repeat=N)))

        def obj(x):
            V = skew_to_unitary(x, N)
            W = np.sum(np.abs(S @ V.T)**4, axis=1)
            return float(np.var(W))

        perm_hits = 0
        nonperm_zeros = 0
        best_nonperm_var = np.inf
        for _ in range(n_starts):
            x0 = rng.normal(0.0, 1.0, size=N * N)
            res = minimize(obj, x0, method="BFGS", options={"gtol": 1e-10, "maxiter": 400})
            V = skew_to_unitary(res.x, N)
            dist = N - np.sum(np.max(np.abs(V)**2, axis=1))
            if dist < 1e-4:
                perm_hits += 1
            else:
                if res.fun < best_nonperm_var:
                    best_nonperm_var = res.fun
                if res.fun < 1e-10:
                    nonperm_zeros += 1
        print(
            f"N={N} (seed={seed}, starts={n_starts}): "
            f"perm_hits={perm_hits}, nonperm_zero_hits={nonperm_zeros}, "
            f"best_nonperm_var={best_nonperm_var:.3e}"
        )
        if N == 2:
            assert nonperm_zeros == 0
        else:
            assert nonperm_zeros >= 1
    print("PASS: Numerical search matches theoretical dichotomy (unique for N=2, non-unique for N>=3).")


if __name__ == "__main__":
    verify_n2_symbolic()
    verify_n3_symbolic()
    verify_higher_N_enumeration()
    verify_numerical_search()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")
