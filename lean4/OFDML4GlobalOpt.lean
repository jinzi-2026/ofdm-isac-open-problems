import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lean 4 Formalization of All-N Global Optimality Backbone for CP-Free OFDM (Conjecture 1, arXiv:2407.06691)

This module formalizes the core algebraic theorems behind the all-$N$ proof of
Conjecture 1 in Liu et al. (arXiv:2407.06691):
$$
  \max_{U \in U(N)} \|\tilde F_{2N} U\|_4^4 = \frac{2N^2 + 1}{6N}.
$$

Specifically, we machine-verify (complete proofs, standard axioms only):
1. `sum_dWeight_eq`: Exact all-$N$ closed form $\sum_{m=0}^{N-1} d_m = \frac{2N^2 + 1}{3}$.
2. `sos_weights_nonneg` and `sos_weights_sum_one`: For all $N \ge 2$ and all quadruples
   $1 \le k \le n < m < N$, the simplex Bernstein weights $\alpha, \gamma, \beta$ are
   nonnegative and satisfy $\alpha + \gamma + \beta = 1$.
3. `s_weight_pos`: For all $N \ge 2$ and all $0 \le i < j < N$ (with $i + j \le N - 1$),
   the off-diagonal Laplacian weight $s_{ij} = \frac{4(j-i)(N-1-j) + 4ij + 2j + N}{2N^2}$
   is strictly positive.
4. `ofdm_l4_global_opt_from_key_lemma`: Reduction from the single-vector quartic Key Lemma
   to the global unitary bound $\le \frac{2N^2 + 1}{6N}$ over all doubly stochastic
   magnitude matrices $x_{j,n}^2 = |U_{n,j}|^2$.
5. `keyPoly_nonneg_N2` and `keyPoly_nonneg_N3`: Direct unconditional SOS proofs of the
   Key Lemma for $N = 2$ and $N = 3$.
-/

open scoped BigOperators

namespace OFDML4GlobalOpt

/-- Supporting-hyperplane weight $d_m = \frac{N^2 + 3N - 1 + 6m(N - 1 - m)}{3N}$. -/
noncomputable def dWeight (N : ℕ) (m : ℕ) : ℝ :=
  ((N : ℝ) ^ 2 + 3 * (N : ℝ) - 1 + 6 * (m : ℝ) * ((N : ℝ) - 1 - (m : ℝ))) / (3 * (N : ℝ))

private lemma sum_nat_cast (N : ℕ) :
    ∑ m ∈ Finset.range N, (m : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_nat_sq_cast (N : ℕ) :
    ∑ m ∈ Finset.range N, (m : ℝ) ^ 2 =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Theorem 1 (Exact All-$N$ Sum of Weights).**
    For every $N \ge 1$, $\sum_{m=0}^{N-1} d_m = \frac{2N^2 + 1}{3}$. -/
theorem sum_dWeight_eq (N : ℕ) (hN : 0 < N) :
    ∑ m ∈ Finset.range N, dWeight N m = (2 * (N : ℝ) ^ 2 + 1) / 3 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold dWeight
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hnum :
      ∑ m ∈ Finset.range N,
        ((N : ℝ) ^ 2 + 3 * (N : ℝ) - 1 + 6 * (m : ℝ) * ((N : ℝ) - 1 - (m : ℝ))) =
        (N : ℝ) * (2 * (N : ℝ) ^ 2 + 1) := by
    have hsplit : ∀ m : ℕ,
        ((N : ℝ) ^ 2 + 3 * (N : ℝ) - 1 + 6 * (m : ℝ) * ((N : ℝ) - 1 - (m : ℝ))) =
          ((N : ℝ) ^ 2 + 3 * (N : ℝ) - 1) +
            6 * ((N : ℝ) - 1) * (m : ℝ) - 6 * (m : ℝ) ^ 2 := fun m => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_nat_cast, sum_nat_sq_cast]
    ring
  rw [hnum]
  field_simp [hN0]

/-- Simplex Bernstein SOS weights $\alpha, \gamma, \beta$ on $K, D, S, T \ge 0$ with $K+D+S+T=1$. -/
noncomputable def alphaW (K D S : ℝ) : ℝ :=
  K ^ 2 + (K + D) * (1 - K - D) + (1 / 4 : ℝ) * (1 - K - D - S) ^ 2

noncomputable def gammaW (K D S : ℝ) : ℝ :=
  D ^ 2 + (K + D) * (1 - K - D) + (1 / 4 : ℝ) * (1 - K - D - S) ^ 2

noncomputable def betaW (K D S : ℝ) : ℝ :=
  2 * K * D + S ^ 2 + 2 * S * (1 - K - D - S) + (1 / 2 : ℝ) * (1 - K - D - S) ^ 2

/-- **Theorem 2a (Simplex Partition of Unity).**
    $\alpha(K, D, S) + \gamma(K, D, S) + \beta(K, D, S) = 1$ identically. -/
theorem sos_weights_sum_one (K D S : ℝ) :
    alphaW K D S + gammaW K D S + betaW K D S = 1 := by
  unfold alphaW gammaW betaW
  ring

/-- **Theorem 2b (Nonnegativity of All SOS Quadruple Weights).**
    Whenever $K, D, S \ge 0$ and $K + D + S \le 1$, all three weights $\alpha, \gamma, \beta \ge 0$. -/
theorem sos_weights_nonneg (K D S : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D) (hS : 0 ≤ S)
    (hsum : K + D + S ≤ 1) :
    0 ≤ alphaW K D S ∧ 0 ≤ gammaW K D S ∧ 0 ≤ betaW K D S := by
  have hT : 0 ≤ 1 - K - D - S := by linarith
  have hKD : 0 ≤ 1 - K - D := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold alphaW; positivity
  · unfold gammaW; positivity
  · unfold betaW; positivity

/-- Off-diagonal Laplacian weight $s_{ij}$ (for $0 \le i < j < N$, $i + j \le N - 1$). -/
noncomputable def sWeight (N i j : ℕ) : ℝ :=
  (4 * ((j : ℝ) - (i : ℝ)) * ((N : ℝ) - 1 - (j : ℝ)) +
    4 * (i : ℝ) * (j : ℝ) + 2 * (j : ℝ) + (N : ℝ)) / (2 * (N : ℝ) ^ 2)

/-- **Theorem 3 (Strict Positivity of All Laplacian Weights $s_{ij} > 0$).** -/
theorem s_weight_pos (N i j : ℕ) (hN : 0 < N) (hij : i < j) (hjN : j < N) :
    0 < sWeight N i j := by
  unfold sWeight
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hji : (0 : ℝ) < (j : ℝ) - (i : ℝ) := by
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith
  have hj_le : (0 : ℝ) ≤ (N : ℝ) - 1 - (j : ℝ) := by
    have h1 : j + 1 ≤ N := hjN
    have h2 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hnum : 0 < 4 * ((j : ℝ) - (i : ℝ)) * ((N : ℝ) - 1 - (j : ℝ)) +
      4 * (i : ℝ) * (j : ℝ) + 2 * (j : ℝ) + (N : ℝ) := by nlinarith
  have hden : (0 : ℝ) < 2 * (N : ℝ) ^ 2 := by positivity
  exact div_pos hnum hden

/-- **Theorem 4 (3-Line Global Optimality Reduction from the Single-Vector Key Lemma).**
    For any $N \ge 1$ and any matrix $x_{j,m}$ whose entrywise squares form a doubly
    stochastic matrix ($\sum_m x_{j,m}^2 = 1$ and $\sum_j x_{j,m}^2 = 1$), if every column
    energy $E_j$ obeys the single-vector bound $E_j \le \sum_m d_m x_{j,m}^2$, then
    $\frac{1}{2N} \sum_j E_j \le \frac{2N^2 + 1}{6N}$. -/
theorem ofdm_l4_global_opt_from_key_lemma (N : ℕ) (hN : 0 < N)
    (x : Fin N → Fin N → ℝ) (E : Fin N → ℝ)
    (hcol_sum : ∀ m : Fin N, ∑ j : Fin N, (x j m) ^ 2 = 1)
    (hkey : ∀ j : Fin N, E j ≤ ∑ m : Fin N, dWeight N m.1 * (x j m) ^ 2) :
    (1 / (2 * (N : ℝ))) * ∑ j : Fin N, E j ≤ (2 * (N : ℝ) ^ 2 + 1) / (6 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hsum_le : ∑ j : Fin N, E j ≤ ∑ j : Fin N, ∑ m : Fin N, dWeight N m.1 * (x j m) ^ 2 :=
    Finset.sum_le_sum (fun j _ => hkey j)
  have hswap :
      ∑ j : Fin N, ∑ m : Fin N, dWeight N m.1 * (x j m) ^ 2 =
        ∑ m : Fin N, dWeight N m.1 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.mul_sum, hcol_sum m, mul_one]
  have hfin_range : ∑ m : Fin N, dWeight N m.1 = ∑ m ∈ Finset.range N, dWeight N m := by
    rw [Fin.sum_univ_eq_sum_range (fun m => dWeight N m)]
  rw [hswap, hfin_range, sum_dWeight_eq N hN] at hsum_le
  have hfac : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
  calc (1 / (2 * (N : ℝ))) * ∑ j : Fin N, E j
      ≤ (1 / (2 * (N : ℝ))) * ((2 * (N : ℝ) ^ 2 + 1) / 3) :=
        mul_le_mul_of_nonneg_left hsum_le hfac
    _ = (2 * (N : ℝ) ^ 2 + 1) / (6 * (N : ℝ)) := by field_simp [hN0]; ring

/-- **Theorem 5a (Unconditional Key Lemma for $N = 2$).** -/
theorem keyPoly_nonneg_N2 (x0 x1 : ℝ) :
    (x0 ^ 2 + x1 ^ 2) ^ 2 + 2 * (x1 * x0) ^ 2 ≤
      ((3 / 2 : ℝ) * x0 ^ 2 + (3 / 2 : ℝ) * x1 ^ 2) * (x0 ^ 2 + x1 ^ 2) := by
  have h :
      ((3 / 2 : ℝ) * x0 ^ 2 + (3 / 2 : ℝ) * x1 ^ 2) * (x0 ^ 2 + x1 ^ 2) -
        ((x0 ^ 2 + x1 ^ 2) ^ 2 + 2 * (x1 * x0) ^ 2) =
      (1 / 2 : ℝ) * (x0 ^ 2 - x1 ^ 2) ^ 2 := by ring
  nlinarith [sq_nonneg (x0 ^ 2 - x1 ^ 2)]

/-- **Theorem 5b (Unconditional Key Lemma for $N = 3$, via our exact SOS certificate).** -/
theorem keyPoly_nonneg_N3 (x0 x1 x2 : ℝ) :
    (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) ^ 2 + 2 * (x1 * x0 + x2 * x1) ^ 2 + 2 * (x2 * x0) ^ 2 ≤
      ((17 / 9 : ℝ) * x0 ^ 2 + (23 / 9 : ℝ) * x1 ^ 2 + (17 / 9 : ℝ) * x2 ^ 2) *
        (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
  have h :
      ((17 / 9 : ℝ) * x0 ^ 2 + (23 / 9 : ℝ) * x1 ^ 2 + (17 / 9 : ℝ) * x2 ^ 2) *
        (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) -
        ((x0 ^ 2 + x1 ^ 2 + x2 ^ 2) ^ 2 + 2 * (x1 * x0 + x2 * x1) ^ 2 + 2 * (x2 * x0) ^ 2) =
      (13 / 18 : ℝ) * (x1 * x0 - x2 * x1) ^ 2 +
      (13 / 18 : ℝ) * (x1 * x2 - x0 * x1) ^ 2 +
      (5 / 9 : ℝ) * (x1 * x1 - x0 * x2) ^ 2 +
      (1 / 2 : ℝ) * (x0 ^ 2 - x1 ^ 2) ^ 2 +
      (1 / 2 : ℝ) * (x1 ^ 2 - x2 ^ 2) ^ 2 +
      (7 / 18 : ℝ) * (x0 ^ 2 - x2 ^ 2) ^ 2 := by ring
  nlinarith [sq_nonneg (x1 * x0 - x2 * x1), sq_nonneg (x1 * x2 - x0 * x1),
    sq_nonneg (x1 * x1 - x0 * x2), sq_nonneg (x0 ^ 2 - x1 ^ 2),
    sq_nonneg (x1 ^ 2 - x2 ^ 2), sq_nonneg (x0 ^ 2 - x2 ^ 2)]

/-!
## Theorem 6: All-$N$ Kernel-Verified 9-Branch Off-Diagonal SOS Identity

We prove for **arbitrary** $N, i, j \in \mathbb{N}$ with $i < j$, $j < N$, and $i + j \le N - 1$
that the exact nine-branch sum $T_{\mathrm{toep}} + T_{\mathrm{cross}} + T_{\mathrm{hank}}$
satisfies
$$
  T_{\mathrm{toep}} + T_{\mathrm{cross}} + T_{\mathrm{hank}} - (d_i + d_j - 4) = 2 \, s_{ij}.
$$
-/

private lemma sum_quad_range (L : ℕ) (c0 c1 c2 : ℝ) :
    ∑ r ∈ Finset.range L, (c0 + c1 * (r : ℝ) + c2 * (r : ℝ) ^ 2) =
      c0 * (L : ℝ) + c1 * ((L : ℝ) * ((L : ℝ) - 1) / 2) +
        c2 * ((L : ℝ) * ((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 6) := by
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_nat_cast, sum_nat_sq_cast]
  ring

private lemma sum_quad_Ico (a b : ℕ) (hab : a ≤ b) (c0 c1 c2 : ℝ) :
    ∑ t ∈ Finset.Ico a b, (c0 + c1 * (t : ℝ) + c2 * (t : ℝ) ^ 2) =
      (c0 * (b : ℝ) + c1 * ((b : ℝ) * ((b : ℝ) - 1) / 2) +
        c2 * ((b : ℝ) * ((b : ℝ) - 1) * (2 * (b : ℝ) - 1) / 6)) -
      (c0 * (a : ℝ) + c1 * ((a : ℝ) * ((a : ℝ) - 1) / 2) +
        c2 * ((a : ℝ) * ((a : ℝ) - 1) * (2 * (a : ℝ) - 1) / 6)) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0
    simp
  | succ k ih =>
    by_cases hak : a ≤ k
    · rw [Finset.sum_Ico_succ_top hak, ih hak]
      push_cast
      ring
    · have hak' : a = k + 1 := by omega
      subst hak'
      simp

/-- Toeplitz 3-branch sum $T_{\mathrm{toep}}(N, i, j)$ for $0 \le i < j < N$, $i + j \le N - 1$. -/
noncomputable def Ttoep (N i j : ℕ) : ℝ :=
  (∑ m ∈ Finset.Ico (j + 1) (N - i),
      2 * alphaW (((j : ℝ) - i) / N) (((m : ℝ) - j) / N) (((N : ℝ) - 1 - i - m) / N)) +
  (∑ m ∈ Finset.Ico (N - i) N,
      2 * alphaW (((j : ℝ) - i) / N) (((m : ℝ) - j) / N) (((i : ℝ) + m - (N - 1)) / N)) +
  (∑ n ∈ Finset.Ico (j - i) j,
      2 * alphaW (((j : ℝ) - i) / N) (((j : ℝ) - n) / N) (((N : ℝ) - 1 - i - n) / N))

/-- Cross 3-branch sum $T_{\mathrm{cross}}(N, i, j)$ for $0 \le i < j < N$, $i + j \le N - 1$. -/
noncomputable def Tcross (N i j : ℕ) : ℝ :=
  (∑ k ∈ Finset.Ico 1 (i + 1),
      2 * gammaW ((k : ℝ) / N) (((j : ℝ) - i) / N) (((N : ℝ) - 1 - (i + j - k)) / N)) +
  (∑ k ∈ Finset.Ico 1 (N - i - j),
      2 * gammaW ((k : ℝ) / N) (((j : ℝ) - i) / N) (((N : ℝ) - 1 - (i + j + k)) / N)) +
  (∑ k ∈ Finset.Ico (N - i - j) (N - j),
      2 * gammaW ((k : ℝ) / N) (((j : ℝ) - i) / N) (((i : ℝ) + j + k - (N - 1)) / N))

/-- Hankel 3-branch sum $T_{\mathrm{hank}}(N, i, j)$ for $0 \le i < j < N$, $i + j \le N - 1$. -/
noncomputable def Thank (N i j : ℕ) : ℝ :=
  let Sh : ℝ := ((N : ℝ) - 1 - i - j) / N
  (∑ k ∈ Finset.Ico 1 (j - i),
      2 * betaW ((k : ℝ) / N) (((j : ℝ) - i - k) / N) Sh) +
  (∑ k ∈ Finset.Ico 1 (i + 1),
      2 * betaW ((k : ℝ) / N) (((j : ℝ) - i + k) / N) Sh) +
  (∑ k ∈ Finset.Ico (j - i + 1) (j + 1),
      2 * betaW ((k : ℝ) / N) (((i : ℝ) + k - j) / N) Sh)

private lemma Ttoep_closed (N i j : ℕ) (hN : 0 < N) (hij : i < j) (hsum : i + j ≤ N - 1) :
    6 * (N : ℝ) ^ 2 * Ttoep N i j =
      2 * (N : ℝ) ^ 3 + 6 * (N : ℝ) * (i : ℝ) ^ 2 + 18 * (N : ℝ) * (i : ℝ) +
      6 * (N : ℝ) * (j : ℝ) ^ 2 - 6 * (N : ℝ) * (j : ℝ) + (N : ℝ) +
      4 * (i : ℝ) ^ 3 - 24 * (i : ℝ) ^ 2 * (j : ℝ) - 18 * (i : ℝ) ^ 2 +
      12 * (i : ℝ) * (j : ℝ) ^ 2 - 12 * (i : ℝ) * (j : ℝ) - 19 * (i : ℝ) -
      8 * (j : ℝ) ^ 3 - 6 * (j : ℝ) ^ 2 - (j : ℝ) - 3 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have h1 : j + 1 ≤ N - i := by omega
  have h2 : N - i ≤ N := Nat.sub_le N i
  have h3 : j - i ≤ j := Nat.sub_le j i
  have hNi : ((N - i : ℕ) : ℝ) = (N : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
  have hji : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub (le_of_lt hij)
  unfold Ttoep alphaW
  have hs1 : ∀ m : ℕ,
      2 * ((((j : ℝ) - i) / N) ^ 2 +
        (((j : ℝ) - i) / N + ((m : ℝ) - j) / N) * (1 - ((j : ℝ) - i) / N - ((m : ℝ) - j) / N) +
        (1 / 4 : ℝ) * (1 - ((j : ℝ) - i) / N - ((m : ℝ) - j) / N - ((N : ℝ) - 1 - i - m) / N) ^ 2) =
      (((2 * ((j : ℝ) - i) ^ 2 - 2 * i * (N + i) + (2 * i + 1) ^ 2 / 2) / (N : ℝ) ^ 2) +
        ((2 * (N : ℝ) + 4 * i) / (N : ℝ) ^ 2) * (m : ℝ) +
        ((-2 : ℝ) / (N : ℝ) ^ 2) * (m : ℝ) ^ 2) := by
    intro m; field_simp [hN0]; ring
  have hs2 : ∀ m : ℕ,
      2 * ((((j : ℝ) - i) / N) ^ 2 +
        (((j : ℝ) - i) / N + ((m : ℝ) - j) / N) * (1 - ((j : ℝ) - i) / N - ((m : ℝ) - j) / N) +
        (1 / 4 : ℝ) * (1 - ((j : ℝ) - i) / N - ((m : ℝ) - j) / N - ((i : ℝ) + m - (N - 1)) / N) ^ 2) =
      (((2 * ((j : ℝ) - i) ^ 2 - 2 * N * i - 2 * (i : ℝ) ^ 2 + (2 * N - 1) ^ 2 / 2) / (N : ℝ) ^ 2) +
        ((2 * (N : ℝ) + 4 * i - 4 * N + 2) / (N : ℝ) ^ 2) * (m : ℝ) +
        (0 : ℝ) * (m : ℝ) ^ 2) := by
    intro m; field_simp [hN0]; ring
  have hs3 : ∀ n : ℕ,
      2 * ((((j : ℝ) - i) / N) ^ 2 +
        (((j : ℝ) - i) / N + ((j : ℝ) - n) / N) * (1 - ((j : ℝ) - i) / N - ((j : ℝ) - n) / N) +
        (1 / 4 : ℝ) * (1 - ((j : ℝ) - i) / N - ((j : ℝ) - n) / N - ((N : ℝ) - 1 - i - n) / N) ^ 2) =
      (((2 * ((j : ℝ) - i) ^ 2 + 2 * (2 * j - i) * (N - 2 * j + i) + (2 * i - 2 * j + 1) ^ 2 / 2) / (N : ℝ) ^ 2) +
        ((2 * (4 * j - 2 * i - N) + 2 * (2 * i - 2 * j + 1)) / (N : ℝ) ^ 2) * (n : ℝ) +
        ((0 : ℝ) / (N : ℝ) ^ 2) * (n : ℝ) ^ 2) := by
    intro n; field_simp [hN0]; ring
  simp_rw [hs1, hs2, hs3]
  rw [sum_quad_Ico (j + 1) (N - i) h1, sum_quad_Ico (N - i) N h2, sum_quad_Ico (j - i) j h3]
  push_cast
  rw [hNi, hji]
  field_simp [hN0]
  ring

private lemma Tcross_closed (N i j : ℕ) (hN : 0 < N) (hij : i < j) (hsum : i + j ≤ N - 1) :
    6 * (N : ℝ) ^ 2 * Tcross N i j =
      2 * (N : ℝ) ^ 3 + 6 * (N : ℝ) * (i : ℝ) ^ 2 + 18 * (N : ℝ) * (i : ℝ) +
      6 * (N : ℝ) * (j : ℝ) ^ 2 - 6 * (N : ℝ) * (j : ℝ) + (N : ℝ) +
      4 * (i : ℝ) ^ 3 - 24 * (i : ℝ) ^ 2 * (j : ℝ) - 18 * (i : ℝ) ^ 2 +
      12 * (i : ℝ) * (j : ℝ) ^ 2 - 12 * (i : ℝ) * (j : ℝ) - 19 * (i : ℝ) -
      8 * (j : ℝ) ^ 3 - 6 * (j : ℝ) ^ 2 - (j : ℝ) - 3 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have h1 : 1 ≤ i + 1 := by omega
  have h2 : 1 ≤ N - i - j := by omega
  have h3 : N - i - j ≤ N - j := by omega
  have hNij : ((N - i - j : ℕ) : ℝ) = (N : ℝ) - (i : ℝ) - (j : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hNj : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
  simp only [Tcross, gammaW]
  have hs1 : ∀ k : ℕ,
      2 * ((((j : ℝ) - i) / N) ^ 2 +
        ((k : ℝ) / N + ((j : ℝ) - i) / N) * (1 - (k : ℝ) / N - ((j : ℝ) - i) / N) +
        (1 / 4 : ℝ) * (1 - (k : ℝ) / N - ((j : ℝ) - i) / N - ((N : ℝ) - 1 - (i + j - k)) / N) ^ 2) =
      (((2 * ((j : ℝ) - i) ^ 2 + 2 * (j - i) * (N - j + i) + (2 * i + 1) ^ 2 / 2) / (N : ℝ) ^ 2) +
        ((2 * (N - 2 * j + 2 * i) - 2 * (2 * i + 1)) / (N : ℝ) ^ 2) * (k : ℝ) +
        ((0 : ℝ) / (N : ℝ) ^ 2) * (k : ℝ) ^ 2) := by
    intro k; field_simp [hN0]; ring
  have hs2 : ∀ k : ℕ,
      2 * ((((j : ℝ) - i) / N) ^ 2 +
        ((k : ℝ) / N + ((j : ℝ) - i) / N) * (1 - (k : ℝ) / N - ((j : ℝ) - i) / N) +
        (1 / 4 : ℝ) * (1 - (k : ℝ) / N - ((j : ℝ) - i) / N - ((N : ℝ) - 1 - (i + j + k)) / N) ^ 2) =
      (((2 * ((j : ℝ) - i) ^ 2 + 2 * (j - i) * (N - j + i) + (2 * i + 1) ^ 2 / 2) / (N : ℝ) ^ 2) +
        ((2 * (N - 2 * j + 2 * i)) / (N : ℝ) ^ 2) * (k : ℝ) +
        ((-2 : ℝ) / (N : ℝ) ^ 2) * (k : ℝ) ^ 2) := by
    intro k; field_simp [hN0]; ring
  have hs3 : ∀ k : ℕ,
      2 * ((((j : ℝ) - i) / N) ^ 2 +
        ((k : ℝ) / N + ((j : ℝ) - i) / N) * (1 - (k : ℝ) / N - ((j : ℝ) - i) / N) +
        (1 / 4 : ℝ) * (1 - (k : ℝ) / N - ((j : ℝ) - i) / N - ((i : ℝ) + j + k - (N - 1)) / N) ^ 2) =
      (((2 * ((j : ℝ) - i) ^ 2 + 2 * (j - i) * (N - j + i) + (2 * N - 2 * j - 1) ^ 2 / 2) / (N : ℝ) ^ 2) +
        ((2 * (N - 2 * j + 2 * i) - 2 * (2 * N - 2 * j - 1)) / (N : ℝ) ^ 2) * (k : ℝ) +
        ((0 : ℝ) / (N : ℝ) ^ 2) * (k : ℝ) ^ 2) := by
    intro k; field_simp [hN0]; ring
  simp_rw [hs1, hs2, hs3]
  rw [sum_quad_Ico 1 (i + 1) h1, sum_quad_Ico 1 (N - i - j) h2, sum_quad_Ico (N - i - j) (N - j) h3]
  push_cast
  rw [hNij, hNj]
  field_simp [hN0]
  ring

private lemma Thank_closed (N i j : ℕ) (hN : 0 < N) (hij : i < j) (_hsum : i + j ≤ N - 1) :
    6 * (N : ℝ) ^ 2 * Thank N i j =
      12 * (N : ℝ) ^ 2 * (i : ℝ) + 12 * (N : ℝ) ^ 2 * (j : ℝ) - 12 * (N : ℝ) ^ 2 -
      24 * (N : ℝ) * (i : ℝ) ^ 2 - 72 * (N : ℝ) * (i : ℝ) - 24 * (N : ℝ) * (j : ℝ) ^ 2 +
      24 * (N : ℝ) * (j : ℝ) - 8 * (i : ℝ) ^ 3 + 48 * (i : ℝ) ^ 2 * (j : ℝ) +
      36 * (i : ℝ) ^ 2 - 24 * (i : ℝ) * (j : ℝ) ^ 2 + 72 * (i : ℝ) * (j : ℝ) +
      62 * (i : ℝ) + 16 * (j : ℝ) ^ 3 - 12 * (j : ℝ) ^ 2 - 10 * (j : ℝ) + 6 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have h1 : 1 ≤ j - i := by omega
  have h2 : 1 ≤ i + 1 := by omega
  have h3 : j - i + 1 ≤ j + 1 := by omega
  have hji : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub (le_of_lt hij)
  unfold Thank betaW
  have hs1 : ∀ k : ℕ,
      2 * (2 * ((k : ℝ) / N) * (((j : ℝ) - i - k) / N) +
        (((N : ℝ) - 1 - i - j) / N) ^ 2 +
        2 * (((N : ℝ) - 1 - i - j) / N) * (1 - (k : ℝ) / N - ((j : ℝ) - i - k) / N - ((N : ℝ) - 1 - i - j) / N) +
        (1 / 2 : ℝ) * (1 - (k : ℝ) / N - ((j : ℝ) - i - k) / N - ((N : ℝ) - 1 - i - j) / N) ^ 2) =
      (((2 * (N - 1 - i - j) ^ 2 + 4 * (N - 1 - i - j) * (2 * i + 1) + (2 * i + 1) ^ 2) / (N : ℝ) ^ 2) +
        ((4 * ((j : ℝ) - i)) / (N : ℝ) ^ 2) * (k : ℝ) +
        ((-4 : ℝ) / (N : ℝ) ^ 2) * (k : ℝ) ^ 2) := by
    intro k; field_simp [hN0]; ring
  have hs2 : ∀ k : ℕ,
      2 * (2 * ((k : ℝ) / N) * (((j : ℝ) - i + k) / N) +
        (((N : ℝ) - 1 - i - j) / N) ^ 2 +
        2 * (((N : ℝ) - 1 - i - j) / N) * (1 - (k : ℝ) / N - ((j : ℝ) - i + k) / N - ((N : ℝ) - 1 - i - j) / N) +
        (1 / 2 : ℝ) * (1 - (k : ℝ) / N - ((j : ℝ) - i + k) / N - ((N : ℝ) - 1 - i - j) / N) ^ 2) =
      (((2 * (N - 1 - i - j) ^ 2 + 4 * (N - 1 - i - j) * (2 * i + 1) + (2 * i + 1) ^ 2) / (N : ℝ) ^ 2) +
        ((4 * (j - i) - 8 * (N - 1 - i - j) - 4 * (2 * i + 1)) / (N : ℝ) ^ 2) * (k : ℝ) +
        ((8 : ℝ) / (N : ℝ) ^ 2) * (k : ℝ) ^ 2) := by
    intro k; field_simp [hN0]; ring
  have hs3 : ∀ k : ℕ,
      2 * (2 * ((k : ℝ) / N) * (((i : ℝ) + k - j) / N) +
        (((N : ℝ) - 1 - i - j) / N) ^ 2 +
        2 * (((N : ℝ) - 1 - i - j) / N) * (1 - (k : ℝ) / N - ((i : ℝ) + k - j) / N - ((N : ℝ) - 1 - i - j) / N) +
        (1 / 2 : ℝ) * (1 - (k : ℝ) / N - ((i : ℝ) + k - j) / N - ((N : ℝ) - 1 - i - j) / N) ^ 2) =
      (((2 * (N - 1 - i - j) ^ 2 + 4 * (N - 1 - i - j) * (2 * j + 1) + (2 * j + 1) ^ 2) / (N : ℝ) ^ 2) +
        ((4 * (i - j) - 8 * (N - 1 - i - j) - 4 * (2 * j + 1)) / (N : ℝ) ^ 2) * (k : ℝ) +
        ((8 : ℝ) / (N : ℝ) ^ 2) * (k : ℝ) ^ 2) := by
    intro k; field_simp [hN0]; ring
  simp_rw [hs1, hs2, hs3]
  rw [sum_quad_Ico 1 (j - i) h1, sum_quad_Ico 1 (i + 1) h2, sum_quad_Ico (j - i + 1) (j + 1) h3]
  push_cast
  rw [hji]
  field_simp [hN0]
  ring

/-- **Theorem 6 (All-$N$ Kernel-Verified Off-Diagonal SOS Identity).**
    For arbitrary $N, i, j \in \mathbb{N}$ with $i < j$, $j < N$, and $i + j \le N - 1$,
    $$T_{\mathrm{toep}}(N,i,j) + T_{\mathrm{cross}}(N,i,j) + T_{\mathrm{hank}}(N,i,j) - (d_i + d_j - 4) = 2 \, s_{ij}.$$ -/
theorem off_diag_usage_eq_two_sWeight (N i j : ℕ) (hN : 0 < N) (hij : i < j)
    (hsum : i + j ≤ N - 1) :
    Ttoep N i j + Tcross N i j + Thank N i j - (dWeight N i + dWeight N j - 4) =
      2 * sWeight N i j := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have h1 := Ttoep_closed N i j hN hij hsum
  have h2 := Tcross_closed N i j hN hij hsum
  have h3 := Thank_closed N i j hN hij hsum
  unfold dWeight sWeight
  have htot : 6 * (N : ℝ) ^ 2 * (Ttoep N i j + Tcross N i j + Thank N i j -
      (((N : ℝ) ^ 2 + 3 * (N : ℝ) - 1 + 6 * (i : ℝ) * ((N : ℝ) - 1 - (i : ℝ))) / (3 * (N : ℝ)) +
       ((N : ℝ) ^ 2 + 3 * (N : ℝ) - 1 + 6 * (j : ℝ) * ((N : ℝ) - 1 - (j : ℝ))) / (3 * (N : ℝ)) - 4)) =
      6 * (N : ℝ) ^ 2 * (2 * ((4 * ((j : ℝ) - (i : ℝ)) * ((N : ℝ) - 1 - (j : ℝ)) +
        4 * (i : ℝ) * (j : ℝ) + 2 * (j : ℝ) + (N : ℝ)) / (2 * (N : ℝ) ^ 2))) := by
    have hmul : 6 * (N : ℝ) ^ 2 * (Ttoep N i j + Tcross N i j + Thank N i j) =
        6 * (N : ℝ) ^ 2 * Ttoep N i j + 6 * (N : ℝ) ^ 2 * Tcross N i j +
        6 * (N : ℝ) ^ 2 * Thank N i j := by ring
    rw [mul_sub, hmul, h1, h2, h3]
    field_simp [hN0]
    ring
  have h6N2 : 6 * (N : ℝ) ^ 2 ≠ 0 := by positivity
  exact mul_left_cancel₀ h6N2 htot

end OFDML4GlobalOpt
