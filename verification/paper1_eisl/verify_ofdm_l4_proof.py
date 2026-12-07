"""
Exact symbolic verification of the all-N Sum-of-Squares proof of Conjecture 1
(arXiv:2407.06691: global optimality of CP-free OFDM for aperiodic ranging sidelobes).

Verifies:
1. Symbolic identity alpha + gamma + beta == 1.
2. Exact symbolic summation over all quadruples for arbitrary symbolic N, i, j (i + j <= N - 1),
   proving usage(i, j) - (d_i + d_j - 4) == (4(j-i)(N-1-j) + 4ij + 2j + N) / N^2 > 0.
3. Exact partial derivative dP_N/dx_m|_{x=1} == 0 for arbitrary symbolic N, m (proving diagonal match).
4. Exact rational polynomial identity P_N(x) - SOS_N(x) == 0 in Q[x_0, ..., x_{N-1}] for N = 2..7.
"""

import sympy as sp


def alpha_expr(K, D, S):
    T = 1 - K - D - S
    return K**2 + (K + D) * (1 - K - D) + sp.Rational(1, 4) * T**2


def gamma_expr(K, D, S):
    return alpha_expr(D, K, S)


def beta_expr(K, D, S):
    T = 1 - K - D - S
    return 2 * K * D + S**2 + 2 * S * T + sp.Rational(1, 2) * T**2


def verify_all_N_symbolic():
    K_s, D_s, S_s = sp.symbols("K D S")
    assert sp.simplify(alpha_expr(K_s, D_s, S_s) + gamma_expr(K_s, D_s, S_s) + beta_expr(K_s, D_s, S_s) - 1) == 0
    print("[PASS] 1. Symbolic weight identity alpha + gamma + beta == 1")

    i, j, N, k, n, m = sp.symbols("i j N k n m", integer=True, positive=True)
    s_sum = lambda expr, var, lo, hi: sp.summation(expr, (var, lo, hi))

    # All 9 exact quadruple-to-pair summation branches for 0 <= i < j <= N-1, i + j <= N - 1:
    t1a_1 = s_sum(2 * alpha_expr((j - i) / N, (m - j) / N, (N - 1 - i - m) / N), m, j + 1, N - 1 - i)
    t1a_2 = s_sum(2 * alpha_expr((j - i) / N, (m - j) / N, (i + m - (N - 1)) / N), m, N - i, N - 1)
    t1b   = s_sum(2 * alpha_expr((j - i) / N, (j - n) / N, (N - 1 - i - n) / N), n, j - i, j - 1)

    t2a   = s_sum(2 * gamma_expr(k / N, (j - i) / N, (N - 1 - (i + j - k)) / N), k, 1, i)
    t2b_1 = s_sum(2 * gamma_expr(k / N, (j - i) / N, (N - 1 - (i + j + k)) / N), k, 1, N - 1 - i - j)
    t2b_2 = s_sum(2 * gamma_expr(k / N, (j - i) / N, (i + j + k - (N - 1)) / N), k, N - i - j, N - 1 - j)

    S_h = (N - 1 - i - j) / N
    t3a = s_sum(2 * beta_expr(k / N, (j - i - k) / N, S_h), k, 1, j - i - 1)
    t3b = s_sum(2 * beta_expr(k / N, (j - i + k) / N, S_h), k, 1, i)
    t3c = s_sum(2 * beta_expr(k / N, (i + k - j) / N, S_h), k, j - i + 1, j)

    usage = sp.simplify(t1a_1 + t1a_2 + t1b + t2a + t2b_1 + t2b_2 + t3a + t3b + t3c)
    d_i = (N**2 + 3 * N - 1 + 6 * i * (N - 1 - i)) / (3 * N)
    d_j = (N**2 + 3 * N - 1 + 6 * j * (N - 1 - j)) / (3 * N)
    target = (4 * (j - i) * (N - 1 - j) + 4 * i * j + 2 * j + N) / N**2

    assert sp.simplify(usage - (d_i + d_j - 4) - target) == 0
    print("[PASS] 2. Exact all-N symbolic formula: usage(i,j) - (d_i + d_j - 4) == (4(j-i)(N-1-j) + 4ij + 2j + N) / N^2 > 0")

    # Verify sum_{m=0}^{N-1} d_m == (2N^2 + 1) / 3
    sum_d = sp.simplify(sp.summation((N**2 + 3 * N - 1 + 6 * m * (N - 1 - m)) / (3 * N), (m, 0, N - 1)))
    assert sp.simplify(sum_d - (2 * N**2 + 1) / 3) == 0
    print("[PASS] 3. Exact sum identity: sum_{m=0}^{N-1} d_m == (2N^2 + 1)/3")

    # Verify gradient condition dP_N/dx_m|_{x=1} == 0 for arbitrary symbolic N, m:
    # d/dx_m [(sum d_r x_r^2)(sum x_n^2)]|_{x=1} = 2*N*d_m + 2*sum_d
    # d/dx_m [(sum x_n^2)^2 + 2 sum_{k=1}^{N-1} (sum_{n=k}^{N-1} x_n x_{n-k})^2]|_{x=1}
    #   = 4*N + 4 * (sum_{k=1}^{m} (N-k) + sum_{k=1}^{N-1-m} (N-k))
    grad_rhs = 2 * N * ((N**2 + 3 * N - 1 + 6 * m * (N - 1 - m)) / (3 * N)) + 2 * sum_d
    grad_lhs = 4 * N + 4 * (sp.summation(N - k, (k, 1, m)) + sp.summation(N - k, (k, 1, N - 1 - m)))
    assert sp.simplify(grad_rhs - grad_lhs) == 0
    print("[PASS] 4. Exact all-N gradient identity: dP_N/dx_m|_{x=1} == 0 (implies diagonal match)")


def verify_polynomial_identities():
    for N in range(2, 8):
        xs = sp.symbols(f"x0:{N}")
        d = [sp.Rational(N * N + 3 * N - 1 + 6 * m * (N - 1 - m), 3 * N) for m in range(N)]
        norm2 = sum(x**2 for x in xs)
        rhs_poly = sum(d[m] * xs[m]**2 for m in range(N)) * norm2
        lhs_poly = norm2**2
        for k in range(1, N):
            rk = sum(xs[n] * xs[n - k] for n in range(k, N))
            lhs_poly += 2 * rk**2
        P_N = sp.expand(rhs_poly - lhs_poly)

        SOS = sp.Integer(0)
        for k in range(1, N):
            for n in range(k, N):
                for m in range(n + 1, N):
                    K = sp.Rational(k, N)
                    D = sp.Rational(m - n, N)
                    S = sp.Rational(abs(n + m - k - (N - 1)), N)
                    T = 1 - K - D - S
                    assert T >= 0
                    a = alpha_expr(K, D, S)
                    g = gamma_expr(K, D, S)
                    b = beta_expr(K, D, S)
                    assert a >= 0 and g >= 0 and b >= 0 and a + g + b == 1
                    SOS += 2 * a * (xs[n] * xs[n - k] - xs[m] * xs[m - k])**2
                    SOS += 2 * g * (xs[n] * xs[m] - xs[n - k] * xs[m - k])**2
                    SOS += 2 * b * (xs[n] * xs[m - k] - xs[n - k] * xs[m])**2

        for i in range(N):
            for j in range(i + 1, N):
                ii, jj = (i, j) if i + j <= N - 1 else (N - 1 - j, N - 1 - i)
                s_ij = sp.Rational(4 * (jj - ii) * (N - 1 - jj) + 4 * ii * jj + 2 * jj + N, 2 * N * N)
                assert s_ij > 0
                SOS += s_ij * (xs[i]**2 - xs[j]**2)**2

        assert sp.expand(P_N - SOS) == 0
    print("[PASS] 5. Exact rational polynomial identity P_N(x) == SOS_N(x) in Q[x] verified for N=2..7")


if __name__ == "__main__":
    verify_all_N_symbolic()
    verify_polynomial_identities()
    print("\nALL VERIFICATIONS PASSED!")
