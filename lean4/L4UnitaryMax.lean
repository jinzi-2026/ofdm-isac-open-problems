import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Structural Theorems for Unitary $\ell_4$-Norm Maximization $\max_{Q \in U(N)} \|ZQ\|_4^4$

This module formalizes the core structural properties of the unitary $\ell_4$-norm
maximization problem
$$
  f(Q) = \|Z Q\|_4^4 = \sum_{m : \mathrm{Fin}\, M} \sum_{n : \mathrm{Fin}\, N} \|(Z Q)_{m,n}\|^4
$$
for an arbitrary complex matrix $Z \in \mathbb{C}^{M \times N}$ and unitary $Q \in U(N)$:

1. `l4NormPow4_mul_perm_phase`: Right-invariance under complex permutation matrices $Q \Pi \Phi$.
2. `row_sq_sum_eq`: Invariance of every row's $\ell_2$-norm under right unitary multiplication.
3. `l4NormPow4_le_sum_row_sq_sq`: Universal sharp upper bound $\|ZQ\|_4^4 \le \sum_m \|z_m\|_2^4$.
4. `l4NormPow4_eq_upper_iff_row_one_sparse`: Exact upper-bound equality characterization
   ($\|ZQ\|_4^4 = \sum_m \|z_m\|_2^4 \iff$ every row of $ZQ$ has at most one nonzero entry).
5. `sum_row_sq_sq_le_card_mul_l4NormPow4`: Universal sharp lower bound
   $\frac{1}{N} \sum_m \|z_m\|_2^4 \le \|ZQ\|_4^4$.
6. `l4NormPow4_sub_ge_four_re_trace`: Exact first-order convexity / gradient lower bound
   $\|Z\tilde Q\|_4^4 - \|ZQ\|_4^4 \ge 4 \operatorname{Re}\operatorname{Tr}((Z^H (ZQ)^{\odot 3})^H (\tilde Q - Q))$.
7. `global_max_polar_trace_ineq`: Polar-factor variational necessary condition for any global
   maximizer $Q^\star \in U(N)$.
8. `polar_mm_monotone`: Monotonicity of the Polar-MM (MSP) iteration.
-/

open scoped Matrix ComplexOrder BigOperators

namespace L4UnitaryMax

variable {M N : ℕ}

/-- The entrywise $\ell_4$-norm to the 4th power of $A \in \mathbb{C}^{M \times N}$. -/
noncomputable def entryL4Pow4 (A : Matrix (Fin M) (Fin N) ℂ) : ℝ :=
  ∑ m : Fin M, ∑ n : Fin N, ‖A m n‖ ^ 4

/-- Objective function $f(Q) = \|Z Q\|_4^4$. -/
noncomputable def l4NormPow4 (Z : Matrix (Fin M) (Fin N) ℂ) (Q : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  entryL4Pow4 (Z * Q)

/-- Squared $\ell_2$-norm of row $m$ of $Z$. -/
noncomputable def rowNormSq (Z : Matrix (Fin M) (Fin N) ℂ) (m : Fin M) : ℝ :=
  ∑ n : Fin N, ‖Z m n‖ ^ 2

/-- Elementwise cubic matrix $(A^{\odot 3})_{m,n} = \|A_{m,n}\|^2 \cdot A_{m,n}$. -/
noncomputable def entryCube (A : Matrix (Fin M) (Fin N) ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  fun m n => ((‖A m n‖ ^ 2 : ℝ) : ℂ) * A m n

/-- Gradient matrix $G(Q) = Z^H (Z Q)^{\odot 3} \in \mathbb{C}^{N \times N}$ (up to factor 4). -/
noncomputable def gradMat (Z : Matrix (Fin M) (Fin N) ℂ) (Q : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Zᴴ * entryCube (Z * Q)

/-- Complex permutation matrix $(\Pi \Phi)_{i,j} = \delta_{i, \sigma(j)} \phi_j$
    where $|\phi_j| = 1$. -/
def permPhaseMat (σ : Equiv.Perm (Fin N)) (φ : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if i = σ j then φ j else 0

private lemma mul_permPhaseMat_apply (A : Matrix (Fin M) (Fin N) ℂ)
    (σ : Equiv.Perm (Fin N)) (φ : Fin N → ℂ) (m : Fin M) (n : Fin N) :
    (A * permPhaseMat σ φ) m n = A m (σ n) * φ n := by
  simp [Matrix.mul_apply, permPhaseMat]

/-- **Theorem 1 (Complex Permutation Invariance).**
    Right-multiplying $Q$ by any complex permutation matrix $\Pi \Phi$ (with $\|\phi_n\| = 1$)
    leaves $\|Z Q\|_4^4$ invariant. -/
theorem l4NormPow4_mul_perm_phase (Z : Matrix (Fin M) (Fin N) ℂ)
    (Q : Matrix (Fin N) (Fin N) ℂ) (σ : Equiv.Perm (Fin N)) (φ : Fin N → ℂ)
    (hφ : ∀ n, ‖φ n‖ = 1) :
    l4NormPow4 Z (Q * permPhaseMat σ φ) = l4NormPow4 Z Q := by
  unfold l4NormPow4 entryL4Pow4
  rw [← Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro m _
  have hterm : ∀ n : Fin N, ‖(Z * Q * permPhaseMat σ φ) m n‖ ^ 4 = ‖(Z * Q) m (σ n)‖ ^ 4 := by
    intro n
    rw [mul_permPhaseMat_apply, norm_mul, hφ n, mul_one]
  simp_rw [hterm]
  exact Equiv.sum_comp σ (fun k => ‖(Z * Q) m k‖ ^ 4)

/-- **Lemma (Row $\ell_2$-Norm Invariance).**
    For any $Q \in U(N)$ (satisfying $Q Q^H = I$), every row of $Z Q$ has the same
    squared $\ell_2$-norm as the corresponding row of $Z$. -/
theorem row_sq_sum_eq (Z : Matrix (Fin M) (Fin N) ℂ)
    (Q : Matrix (Fin N) (Fin N) ℂ) (hQ : Q * Qᴴ = 1) (m : Fin M) :
    rowNormSq (Z * Q) m = rowNormSq Z m := by
  unfold rowNormSq
  have hcomplex :
      ((∑ n : Fin N, ‖(Z * Q) m n‖ ^ 2 : ℝ) : ℂ) = ((∑ k : Fin N, ‖Z m k‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      intro z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    have hnorm' : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := hnorm
    simp_rw [hnorm']
    have h1 :
        ∑ n : Fin N, (Z * Q) m n * starRingEnd ℂ ((Z * Q) m n) =
          ((Z * Q) * (Z * Q)ᴴ) m m := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro n _
      rw [Matrix.conjTranspose_apply, Complex.star_def]
    have h2 :
        ∑ k : Fin N, Z m k * starRingEnd ℂ (Z m k) = (Z * Zᴴ) m m := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.conjTranspose_apply, Complex.star_def]
    rw [h1, h2]
    have hmat : (Z * Q) * (Z * Q)ᴴ = Z * Zᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᴴ Zᴴ, hQ,
        Matrix.one_mul]
    rw [hmat]
  exact Complex.ofReal_injective hcomplex

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_sq]
    have hx0 : 0 ≤ a x := ha x (Finset.mem_cons_self x s)
    have hs0 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => ha i (Finset.mem_cons_of_mem hi))
    have hih := ih (fun i hi => ha i (Finset.mem_cons_of_mem hi))
    nlinarith

private lemma sum_sq_eq_sq_sum_iff_card_le_one {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 = (∑ i ∈ s, a i) ^ 2 ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = 0 ∨ a j = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    have hx0 : 0 ≤ a x := ha x (Finset.mem_cons_self x s)
    have hs_nonneg : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_cons_of_mem hi)
    have hs0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs_nonneg
    have hle : ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := sum_sq_le_sq_sum_nonneg s a hs_nonneg
    rw [Finset.sum_cons, Finset.sum_cons, add_sq]
    constructor
    · intro heq
      have hcross : a x * (∑ i ∈ s, a i) = 0 := by nlinarith
      have hsub : ∑ i ∈ s, a i ^ 2 = (∑ i ∈ s, a i) ^ 2 := by nlinarith
      have hsub_iff := (ih hs_nonneg).mp hsub
      intro i hi j hj hij
      rcases Finset.mem_cons.mp hi with rfl | his <;>
        rcases Finset.mem_cons.mp hj with rfl | hjs
      · exact (hij rfl).elim
      · rcases mul_eq_zero.mp hcross with hax | hsum0
        · exact Or.inl hax
        · exact Or.inr ((Finset.sum_eq_zero_iff_of_nonneg hs_nonneg).mp hsum0 j hjs)
      · rcases mul_eq_zero.mp hcross with hax | hsum0
        · exact Or.inr hax
        · exact Or.inl ((Finset.sum_eq_zero_iff_of_nonneg hs_nonneg).mp hsum0 i his)
      · exact hsub_iff i his j hjs hij
    · intro hpair
      have hsub : ∑ i ∈ s, a i ^ 2 = (∑ i ∈ s, a i) ^ 2 :=
        (ih hs_nonneg).mpr (fun i hi j hj hij =>
          hpair i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj) hij)
      have hcross : a x * (∑ i ∈ s, a i) = 0 := by
        by_cases hax : a x = 0
        · simp [hax]
        · have hall0 : ∀ i ∈ s, a i = 0 := by
            intro i hi
            have hne : x ≠ i := fun h => hx (h ▸ hi)
            rcases hpair x (Finset.mem_cons_self x s) i (Finset.mem_cons_of_mem hi) hne with
              h1 | h2
            · exact (hax h1).elim
            · exact h2
          simp [Finset.sum_eq_zero hall0]
      nlinarith

/-- **Theorem 2a (Universal Sharp Upper Bound).**
    For any $Z \in \mathbb{C}^{M \times N}$ and $Q \in U(N)$,
    $\|Z Q\|_4^4 \le \sum_{m} \|z_m\|_2^4$. -/
theorem l4NormPow4_le_sum_row_sq_sq (Z : Matrix (Fin M) (Fin N) ℂ)
    (Q : Matrix (Fin N) (Fin N) ℂ) (hQ : Q * Qᴴ = 1) :
    l4NormPow4 Z Q ≤ ∑ m : Fin M, (rowNormSq Z m) ^ 2 := by
  unfold l4NormPow4 entryL4Pow4
  apply Finset.sum_le_sum
  intro m _
  rw [← row_sq_sum_eq Z Q hQ m]
  unfold rowNormSq
  have hpow : ∀ n : Fin N, ‖(Z * Q) m n‖ ^ 4 = (‖(Z * Q) m n‖ ^ 2) ^ 2 := by
    intro n; ring
  simp_rw [hpow]
  exact sum_sq_le_sq_sum_nonneg Finset.univ (fun n => ‖(Z * Q) m n‖ ^ 2) (fun n _ => sq_nonneg _)

/-- **Theorem 2b (Exact Upper-Bound Equality Characterization).**
    $\|Z Q\|_4^4 = \sum_m \|z_m\|_2^4$ if and only if every row of $Z Q$ has at most
    one nonzero entry (row-1-sparse). -/
theorem l4NormPow4_eq_upper_iff_row_one_sparse (Z : Matrix (Fin M) (Fin N) ℂ)
    (Q : Matrix (Fin N) (Fin N) ℂ) (hQ : Q * Qᴴ = 1) :
    l4NormPow4 Z Q = ∑ m : Fin M, (rowNormSq Z m) ^ 2 ↔
      ∀ m : Fin M, ∀ n₁ n₂ : Fin N, n₁ ≠ n₂ → (Z * Q) m n₁ = 0 ∨ (Z * Q) m n₂ = 0 := by
  have hrow_le : ∀ m : Fin M, ∑ n : Fin N, ‖(Z * Q) m n‖ ^ 4 ≤ (rowNormSq Z m) ^ 2 := by
    intro m
    rw [← row_sq_sum_eq Z Q hQ m]
    unfold rowNormSq
    have hpow : ∀ n : Fin N, ‖(Z * Q) m n‖ ^ 4 = (‖(Z * Q) m n‖ ^ 2) ^ 2 := by intro n; ring
    simp_rw [hpow]
    exact sum_sq_le_sq_sum_nonneg Finset.univ (fun n => ‖(Z * Q) m n‖ ^ 2) (fun n _ => sq_nonneg _)
  unfold l4NormPow4 entryL4Pow4
  rw [Finset.sum_eq_sum_iff_of_le (fun m _ => hrow_le m)]
  constructor
  · intro hall m n₁ n₂ hne
    have hm := hall m (Finset.mem_univ m)
    rw [← row_sq_sum_eq Z Q hQ m] at hm
    unfold rowNormSq at hm
    have hpow : ∀ n : Fin N, ‖(Z * Q) m n‖ ^ 4 = (‖(Z * Q) m n‖ ^ 2) ^ 2 := by intro n; ring
    simp_rw [hpow] at hm
    have hpair :=
      (sum_sq_eq_sq_sum_iff_card_le_one Finset.univ (fun n => ‖(Z * Q) m n‖ ^ 2)
        (fun n _ => sq_nonneg _)).mp hm n₁ (Finset.mem_univ n₁) n₂ (Finset.mem_univ n₂) hne
    rcases hpair with h1 | h2
    · exact Or.inl (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
    · exact Or.inr (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))
  · intro hsparse m _
    rw [← row_sq_sum_eq Z Q hQ m]
    unfold rowNormSq
    have hpow : ∀ n : Fin N, ‖(Z * Q) m n‖ ^ 4 = (‖(Z * Q) m n‖ ^ 2) ^ 2 := by intro n; ring
    simp_rw [hpow]
    apply (sum_sq_eq_sq_sum_iff_card_le_one Finset.univ (fun n => ‖(Z * Q) m n‖ ^ 2)
      (fun n _ => sq_nonneg _)).mpr
    intro n₁ _ n₂ _ hne
    rcases hsparse m n₁ n₂ hne with h1 | h2
    · exact Or.inl (by simp [h1])
    · exact Or.inr (by simp [h2])

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i j, (f i - f j) ^ 2 = f i ^ 2 + f j ^ 2 - 2 * (f i * f j) := fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- **Theorem 2c (Universal Sharp Lower Bound).**
    For any $Z \in \mathbb{C}^{M \times N}$ and $Q \in U(N)$,
    $\sum_m \|z_m\|_2^4 \le N \cdot \|Z Q\|_4^4$. -/
theorem sum_row_sq_sq_le_card_mul_l4NormPow4 (Z : Matrix (Fin M) (Fin N) ℂ)
    (Q : Matrix (Fin N) (Fin N) ℂ) (hQ : Q * Qᴴ = 1) :
    ∑ m : Fin M, (rowNormSq Z m) ^ 2 ≤ (N : ℝ) * l4NormPow4 Z Q := by
  unfold l4NormPow4 entryL4Pow4
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [← row_sq_sum_eq Z Q hQ m]
  unfold rowNormSq
  have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset (Fin N))
    (fun n => ‖(Z * Q) m n‖ ^ 2)
  have hpow : ∀ n : Fin N, (‖(Z * Q) m n‖ ^ 2) ^ 2 = ‖(Z * Q) m n‖ ^ 4 := by intro n; ring
  simp_rw [hpow] at hcs
  simpa [Finset.card_univ, Fintype.card_fin] using hcs

private lemma complex_norm_pow4_sub_ge (a b : ℂ) :
    ‖b‖ ^ 4 - ‖a‖ ^ 4 ≥ 4 * (starRingEnd ℂ (((‖a‖ ^ 2 : ℝ) : ℂ) * a) * (b - a)).re := by
  have hre_le : (starRingEnd ℂ a * b).re ≤ ‖a‖ * ‖b‖ := by
    calc (starRingEnd ℂ a * b).re
        ≤ ‖starRingEnd ℂ a * b‖ := Complex.re_le_norm _
      _ = ‖a‖ * ‖b‖ := by rw [norm_mul, Complex.norm_conj]
  have hsimp :
      (starRingEnd ℂ (((‖a‖ ^ 2 : ℝ) : ℂ) * a) * (b - a)).re =
        ‖a‖ ^ 2 * ((starRingEnd ℂ a * b).re - ‖a‖ ^ 2) := by
    have hconj : starRingEnd ℂ (((‖a‖ ^ 2 : ℝ) : ℂ) * a) = ((‖a‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ a := by
      rw [map_mul, Complex.conj_ofReal]
    rw [hconj, mul_assoc, Complex.re_ofReal_mul, mul_sub]
    have haa : (starRingEnd ℂ a * a).re = ‖a‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [Complex.sub_re, haa]
  rw [hsimp]
  have h1 : 4 * (‖a‖ ^ 2 * ((starRingEnd ℂ a * b).re - ‖a‖ ^ 2)) ≤
      4 * (‖a‖ ^ 2 * (‖a‖ * ‖b‖ - ‖a‖ ^ 2)) := by
    have hna : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
    nlinarith
  have h2 : ‖b‖ ^ 4 - ‖a‖ ^ 4 - 4 * (‖a‖ ^ 2 * (‖a‖ * ‖b‖ - ‖a‖ ^ 2)) =
      (‖b‖ - ‖a‖) ^ 2 * (‖b‖ ^ 2 + 2 * ‖a‖ * ‖b‖ + 3 * ‖a‖ ^ 2) := by ring
  have h3 : 0 ≤ (‖b‖ - ‖a‖) ^ 2 * (‖b‖ ^ 2 + 2 * ‖a‖ * ‖b‖ + 3 * ‖a‖ ^ 2) := by
    apply mul_nonneg (sq_nonneg _)
    have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
    have hb0 : 0 ≤ ‖b‖ := norm_nonneg b
    nlinarith
  linarith

private lemma trace_gradMat_conjTranspose_mul (Z : Matrix (Fin M) (Fin N) ℂ)
    (Q R : Matrix (Fin N) (Fin N) ℂ) :
    ((gradMat Z Q)ᴴ * R).trace =
      ∑ m : Fin M, ∑ n : Fin N, starRingEnd ℂ (entryCube (Z * Q) m n) * (Z * R) m n := by
  unfold gradMat
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def]
  rw [Finset.sum_comm]

/-- **Theorem 3a (Exact First-Order Convexity / Polar-MM Lower Bound).**
    For any $Z \in \mathbb{C}^{M \times N}$ and any $Q, \tilde Q \in \mathbb{C}^{N \times N}$,
    $$\|Z \tilde Q\|_4^4 - \|Z Q\|_4^4 \ge 4 \operatorname{Re}\operatorname{Tr}\!\left(G(Q)^H (\tilde Q - Q)\right).$$ -/
theorem l4NormPow4_sub_ge_four_re_trace (Z : Matrix (Fin M) (Fin N) ℂ)
    (Q Qt : Matrix (Fin N) (Fin N) ℂ) :
    l4NormPow4 Z Qt - l4NormPow4 Z Q ≥
      4 * (((gradMat Z Q)ᴴ * (Qt - Q)).trace).re := by
  rw [trace_gradMat_conjTranspose_mul, Matrix.mul_sub]
  unfold l4NormPow4 entryL4Pow4
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  exact complex_norm_pow4_sub_ge ((Z * Q) m n) ((Z * Qt) m n)

/-- **Theorem 3b (Polar-Factor Variational Necessary Condition for Global Maximizers).**
    If $Q^\star \in U(N)$ globally maximizes $\|Z Q\|_4^4$ over $U(N)$, then $Q^\star$
    also globally maximizes $\tilde Q \mapsto \operatorname{Re}\operatorname{Tr}(G(Q^\star)^H \tilde Q)$
    over $U(N)$ (i.e., $Q^\star$ is a polar factor of $G(Q^\star) = Z^H (Z Q^\star)^{\odot 3}$). -/
theorem global_max_polar_trace_ineq (Z : Matrix (Fin M) (Fin N) ℂ)
    (Qstar : Matrix (Fin N) (Fin N) ℂ)
    (hmax : ∀ Qt : Matrix (Fin N) (Fin N) ℂ, Qt * Qtᴴ = 1 → l4NormPow4 Z Qt ≤ l4NormPow4 Z Qstar)
    (Qt : Matrix (Fin N) (Fin N) ℂ) (hQt : Qt * Qtᴴ = 1) :
    (((gradMat Z Qstar)ᴴ * Qt).trace).re ≤ (((gradMat Z Qstar)ᴴ * Qstar).trace).re := by
  have hconv := l4NormPow4_sub_ge_four_re_trace Z Qstar Qt
  have hle := hmax Qt hQt
  have hsub : (((gradMat Z Qstar)ᴴ * (Qt - Qstar)).trace).re =
      (((gradMat Z Qstar)ᴴ * Qt).trace).re - (((gradMat Z Qstar)ᴴ * Qstar).trace).re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

/-- **Theorem 3c (Alignment Matrix Variational Condition).**
    At any global maximizer $Q^\star \in U(N)$, the alignment matrix
    $S(Q^\star) = (Q^\star)^H G(Q^\star) = (Z Q^\star)^H (Z Q^\star)^{\odot 3}$
    satisfies $\operatorname{Re}\operatorname{Tr}(S(Q^\star)^H W) \le \operatorname{Re}\operatorname{Tr}(S(Q^\star)^H)$
    for every $W \in U(N)$ (equivalently, $S(Q^\star)$ is Hermitian positive semidefinite). -/
theorem global_max_alignment_variational (Z : Matrix (Fin M) (Fin N) ℂ)
    (Qstar : Matrix (Fin N) (Fin N) ℂ) (hQstar : Qstar * Qstarᴴ = 1)
    (hmax : ∀ Qt : Matrix (Fin N) (Fin N) ℂ, Qt * Qtᴴ = 1 → l4NormPow4 Z Qt ≤ l4NormPow4 Z Qstar)
    (W : Matrix (Fin N) (Fin N) ℂ) (hW : W * Wᴴ = 1) :
    (((Qstarᴴ * gradMat Z Qstar)ᴴ * W).trace).re ≤
      (((Qstarᴴ * gradMat Z Qstar)ᴴ).trace).re := by
  have hQW : (Qstar * W) * (Qstar * W)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W Wᴴ Qstarᴴ, hW,
      Matrix.one_mul, hQstar]
  have hineq := global_max_polar_trace_ineq Z Qstar hmax (Qstar * W) hQW
  have hlhs : ((Qstarᴴ * gradMat Z Qstar)ᴴ * W).trace = ((gradMat Z Qstar)ᴴ * (Qstar * W)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hrhs : ((Qstarᴴ * gradMat Z Qstar)ᴴ).trace = ((gradMat Z Qstar)ᴴ * Qstar).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hlhs, hrhs]
  exact hineq

/-- **Theorem 3d (Monotonicity of Polar-MM / MSP Iteration).**
    If $Q_{\text{next}}$ achieves $\operatorname{Re}\operatorname{Tr}(G(Q)^H Q_{\text{next}})
    \ge \operatorname{Re}\operatorname{Tr}(G(Q)^H Q)$ (in particular, $Q_{\text{next}} = \operatorname{polar}(G(Q))$),
    then $\|Z Q_{\text{next}}\|_4^4 \ge \|Z Q\|_4^4$. -/
theorem polar_mm_monotone (Z : Matrix (Fin M) (Fin N) ℂ)
    (Q Qnext : Matrix (Fin N) (Fin N) ℂ)
    (hpolar : (((gradMat Z Q)ᴴ * Q).trace).re ≤ (((gradMat Z Q)ᴴ * Qnext).trace).re) :
    l4NormPow4 Z Q ≤ l4NormPow4 Z Qnext := by
  have hconv := l4NormPow4_sub_ge_four_re_trace Z Q Qnext
  have hsub : (((gradMat Z Q)ᴴ * (Qnext - Q)).trace).re =
      (((gradMat Z Q)ᴴ * Qnext).trace).re - (((gradMat Z Q)ᴴ * Q).trace).re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

end L4UnitaryMax
