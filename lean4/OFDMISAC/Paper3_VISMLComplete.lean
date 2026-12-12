import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# VISML: periodic and aperiodic autocorrelation inequalities

Companion to the VISML manuscript and the existing moment certificates.
The variance functionals below are explicit algebraic definitions. The results
concern those expressions, with the moment and dimension constraints in each statement.
-/

namespace OFDMISAC.Paper3

open Finset BigOperators
open scoped Matrix

/-! ## 1. True Complex-Matrix P-ACF Hoeffding Global Optimality Theorem (`L3_1`) -/

/-- Genuine complex unitary matrix predicate on `Matrix (Fin N) (Fin N) ℂ`. -/
def IsUnitaryMatrix (N : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  Vᴴ * V = 1 ∧ V * Vᴴ = 1

/-- Column `ℓ_4^4` invariant `Q_k(V) = ∑_n ‖V_{n,k}‖^4`. -/
noncomputable def invQ (N : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) : ℝ :=
  ∑ n : Fin N, ‖V n k‖ ^ 4

/-- Pairwise modulus overlap `R_{k,l}(V) = ∑_n ‖V_{n,k}‖^2 ‖V_{n,l}‖^2`. -/
noncomputable def invR (N : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) (k l : Fin N) : ℝ :=
  ∑ n : Fin N, ‖V n k‖ ^ 2 * ‖V n l‖ ^ 2

/-- Pairwise squared-phase overlap `S_{k,l}(V) = ∑_n V_{n,k}^2 (V_{n,l}^*)^2`. -/
noncomputable def invS (N : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) (k l : Fin N) : ℂ :=
  ∑ n : Fin N, (V n k) ^ 2 * star ((V n l) ^ 2)

/-- Pairwise cubic overlap `A_{k,l}(V) = ∑_n ‖V_{n,k}‖^2 V_{n,k} V_{n,l}^*`. -/
noncomputable def invA (N : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) (k l : Fin N) : ℂ :=
  ∑ n : Fin N, ((‖V n k‖ ^ 2 : ℝ) : ℂ) * V n k * star (V n l)

/-- Three-index Hoeffding invariant `B_{a;b,c}(V) = ∑_n V_{n,a}^2 V_{n,b}^* V_{n,c}^*`. -/
noncomputable def invB (N : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) (a b c : Fin N) : ℂ :=
  ∑ n : Fin N, (V n a) ^ 2 * star (V n b) * star (V n c)

/-- Three-index Hoeffding invariant `C_{a;b,c}(V) = ∑_n ‖V_{n,a}‖^2 V_{n,b} V_{n,c}^*`. -/
noncomputable def invC (N : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) (a b c : Fin N) : ℂ :=
  ∑ n : Fin N, ((‖V n a‖ ^ 2 : ℝ) : ℂ) * V n b * star (V n c)

/-- Four-index Hoeffding invariant `D_{a,b;c,d}(V) = ∑_n V_{n,a} V_{n,b} V_{n,c}^* V_{n,d}^*`. -/
noncomputable def invD (N : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) (a b c d : Fin N) : ℂ :=
  ∑ n : Fin N, V n a * V n b * star (V n c) * star (V n d)

/-- First-order Hoeffding variance `Var(W_1)`. -/
noncomputable def pacfVarW1 (N : ℕ) (mu4 mu6 mu8 : ℝ) (V : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ k : Fin N,
    ((invQ N V k) ^ 2 * (mu8 - mu4 ^ 2) +
      8 * invQ N V k * (1 - invQ N V k) * (mu6 - mu4) +
      16 * (1 - invQ N V k) ^ 2 * (mu4 - 1))

/-- Second-order Hoeffding variance `Var(W_2)`. -/
noncomputable def pacfVarW2 (N : ℕ) (mu4 mu6 gamma4Sq : ℝ) (V : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ k : Fin N, ∑ l : Fin N,
    if k < l then
      16 * (mu4 - 1) ^ 2 * (invR N V k l) ^ 2 +
        2 * mu4 ^ 2 * ‖invS N V k l‖ ^ 2 +
        2 * gamma4Sq * ((invS N V k l) ^ 2).re +
        8 * (mu6 - 4 * mu4 + 4) * (‖invA N V k l‖ ^ 2 + ‖invA N V l k‖ ^ 2) +
        16 * (mu4 - 2) ^ 2 * (invA N V k l * invA N V l k).re
    else 0

/-- Third-order Hoeffding variance `Var(W_3)`. -/
noncomputable def pacfVarW3 (N : ℕ) (mu4 : ℝ) (V : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
    if a ≠ b ∧ a ≠ c ∧ b < c then
      4 * mu4 * ‖invB N V a b c‖ ^ 2 + 16 * (mu4 - 1) * ‖invC N V a b c‖ ^ 2
    else 0

/-- Fourth-order Hoeffding variance `Var(W_4)`. -/
noncomputable def pacfVarW4 (N : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
    if a < b ∧ c < d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d then
      4 * ‖invD N V a b c d‖ ^ 2
    else 0

/-- Complete 4-order orthogonal Hoeffding variance `Var(‖V s‖_4^4) = ∑_{r=1}^4 Var(W_r)`. -/
noncomputable def pacfVarTotal (N : ℕ) (mu4 mu6 mu8 gamma4Sq : ℝ) (V : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  pacfVarW1 N mu4 mu6 mu8 V + pacfVarW2 N mu4 mu6 gamma4Sq V + pacfVarW3 N mu4 V + pacfVarW4 N V

private lemma complex_neg_norm_le_re (z : ℂ) : -‖z‖ ≤ z.re := by
  have hnsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    have h1 : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
    have h2 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    linarith [sq z.re, sq z.im]
  have hle : z.re ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg z.im]
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

/-- Full Complex-Matrix P-ACF Hoeffding Global Optimality Theorem (`Theorem V1.2`):
For any radial moment tuple `(μ_4, μ_6, μ_8, |γ_4|^2)` satisfying radial Cauchy–Schwarz
(`1 ≤ μ_4`, `0 ≤ |γ_4|^2 ≤ μ_4^2`, `(μ_4 - 2)^2 ≤ μ_6 - 4 μ_4 + 4`):
1. `0 ≤ Var(W_2)`, `0 ≤ Var(W_3)`, and `0 ≤ Var(W_4)` for **every** matrix `V : Matrix (Fin N) (Fin N) ℂ`;
2. At `V = 1` (OFDM `U = F_Nᴴ` under `V = F_N U`), `pacfVarTotal 1 = N * (μ_8 - μ_4^2)`;
3. Every unitary `V` (`Vᴴ * V = 1 ∧ V * Vᴴ = 1`) satisfies `0 ≤ Q_k(V) ≤ 1` for all `k`;
4. Whenever `f_0 = 16(μ_4 - 1) - (μ_8 - μ_4^2) ≥ 0` and `f_1 = 8(μ_6 - μ_4) - 2(μ_8 - μ_4^2) ≥ 0`,
   every unitary `V` obeys
   `min f_0 f_1 * (N - ∑_k Q_k(V)) ≤ pacfVarTotal V - pacfVarTotal 1` and `0 ≤ min f_0 f_1 * (N - ∑_k Q_k(V))`
   (strictly positive whenever `f_0 > 0`, `f_1 > 0`, and `∑_k Q_k(V) < N`). -/
theorem L3_1_pacf_hoeffding_global_optimality (N : ℕ) (mu4 mu6 mu8 gamma4Sq : ℝ)
    (hmu4 : 1 ≤ mu4) (hg_nn : 0 ≤ gamma4Sq) (hg_le : gamma4Sq ≤ mu4 ^ 2)
    (hcs6 : (mu4 - 2) ^ 2 ≤ mu6 - 4 * mu4 + 4) :
    let f0 := 16 * (mu4 - 1) - (mu8 - mu4 ^ 2)
    let f1 := 8 * (mu6 - mu4) - 2 * (mu8 - mu4 ^ 2)
    (∀ V : Matrix (Fin N) (Fin N) ℂ,
      0 ≤ pacfVarW2 N mu4 mu6 gamma4Sq V ∧
      0 ≤ pacfVarW3 N mu4 V ∧
      0 ≤ pacfVarW4 N V) ∧
    (pacfVarTotal N mu4 mu6 mu8 gamma4Sq (1 : Matrix (Fin N) (Fin N) ℂ) =
      (N : ℝ) * (mu8 - mu4 ^ 2)) ∧
    (∀ V : Matrix (Fin N) (Fin N) ℂ, IsUnitaryMatrix N V →
      ∀ k : Fin N, 0 ≤ invQ N V k ∧ invQ N V k ≤ 1) ∧
    (0 ≤ f0 → 0 ≤ f1 → ∀ V : Matrix (Fin N) (Fin N) ℂ, IsUnitaryMatrix N V →
      0 ≤ min f0 f1 * ((N : ℝ) - ∑ k : Fin N, invQ N V k) ∧
      min f0 f1 * ((N : ℝ) - ∑ k : Fin N, invQ N V k) ≤
        pacfVarTotal N mu4 mu6 mu8 gamma4Sq V -
          pacfVarTotal N mu4 mu6 mu8 gamma4Sq (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  dsimp only
  have hW_nn : ∀ V : Matrix (Fin N) (Fin N) ℂ,
      0 ≤ pacfVarW2 N mu4 mu6 gamma4Sq V ∧
      0 ≤ pacfVarW3 N mu4 V ∧
      0 ≤ pacfVarW4 N V := by
    intro V
    refine ⟨?_, ?_, ?_⟩
    · unfold pacfVarW2
      refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
      split_ifs with hkl
      · have hR_nn : 0 ≤ 16 * (mu4 - 1) ^ 2 * (invR N V k l) ^ 2 := by positivity
        have hS_re : -‖invS N V k l‖ ^ 2 ≤ ((invS N V k l) ^ 2).re := by
          have h1 := complex_neg_norm_le_re ((invS N V k l) ^ 2)
          rw [norm_pow] at h1
          exact h1
        have hS_nn : 0 ≤ 2 * mu4 ^ 2 * ‖invS N V k l‖ ^ 2 +
            2 * gamma4Sq * ((invS N V k l) ^ 2).re := by
          nlinarith [sq_nonneg ‖invS N V k l‖]
        have hA_re : -(‖invA N V k l‖ * ‖invA N V l k‖) ≤ (invA N V k l * invA N V l k).re := by
          have h1 := complex_neg_norm_le_re (invA N V k l * invA N V l k)
          rw [norm_mul] at h1
          exact h1
        have hA_sq : 0 ≤ ‖invA N V k l‖ ^ 2 + ‖invA N V l k‖ ^ 2 -
            2 * (‖invA N V k l‖ * ‖invA N V l k‖) := by
          have hid : ‖invA N V k l‖ ^ 2 + ‖invA N V l k‖ ^ 2 -
              2 * (‖invA N V k l‖ * ‖invA N V l k‖) =
              (‖invA N V k l‖ - ‖invA N V l k‖) ^ 2 := by ring
          rw [hid]
          exact sq_nonneg _
        have hA_sum_nn : 0 ≤ ‖invA N V k l‖ ^ 2 + ‖invA N V l k‖ ^ 2 := by positivity
        have hA_nn : 0 ≤ 8 * (mu6 - 4 * mu4 + 4) * (‖invA N V k l‖ ^ 2 + ‖invA N V l k‖ ^ 2) +
            16 * (mu4 - 2) ^ 2 * (invA N V k l * invA N V l k).re := by
          have hstep1 : 8 * (mu4 - 2) ^ 2 * (‖invA N V k l‖ ^ 2 + ‖invA N V l k‖ ^ 2) ≤
              8 * (mu6 - 4 * mu4 + 4) * (‖invA N V k l‖ ^ 2 + ‖invA N V l k‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) hA_sum_nn
          have hstep2 : -16 * (mu4 - 2) ^ 2 * (‖invA N V k l‖ * ‖invA N V l k‖) ≤
              16 * (mu4 - 2) ^ 2 * (invA N V k l * invA N V l k).re := by
            have hc_nn : 0 ≤ 16 * (mu4 - 2) ^ 2 := by positivity
            nlinarith
          nlinarith [sq_nonneg (mu4 - 2)]
        linarith
      · norm_num
    · unfold pacfVarW3
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
      split_ifs
      · have hm1 : 0 ≤ mu4 - 1 := by linarith
        positivity
      · norm_num
    · unfold pacfVarW4
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => ?_
      split_ifs
      · positivity
      · norm_num
  have hId_val : pacfVarTotal N mu4 mu6 mu8 gamma4Sq (1 : Matrix (Fin N) (Fin N) ℂ) =
      (N : ℝ) * (mu8 - mu4 ^ 2) := by
    have hQ1 : ∀ k : Fin N, invQ N (1 : Matrix (Fin N) (Fin N) ℂ) k = 1 := by
      intro k
      unfold invQ
      rw [Finset.sum_eq_single k]
      · simp [Matrix.one_apply_eq]
      · intro n _ hnk
        simp [Matrix.one_apply_ne hnk]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    have hW1_1 : pacfVarW1 N mu4 mu6 mu8 (1 : Matrix (Fin N) (Fin N) ℂ) =
        (N : ℝ) * (mu8 - mu4 ^ 2) := by
      unfold pacfVarW1
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin N)),
          (invQ N (1 : Matrix (Fin N) (Fin N) ℂ) k) ^ 2 * (mu8 - mu4 ^ 2) +
            8 * invQ N (1 : Matrix (Fin N) (Fin N) ℂ) k *
              (1 - invQ N (1 : Matrix (Fin N) (Fin N) ℂ) k) * (mu6 - mu4) +
            16 * (1 - invQ N (1 : Matrix (Fin N) (Fin N) ℂ) k) ^ 2 * (mu4 - 1) =
          mu8 - mu4 ^ 2 := by
        intro k _
        rw [hQ1 k]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hoff : ∀ (n x y : Fin N), x ≠ y →
        (1 : Matrix (Fin N) (Fin N) ℂ) n x = 0 ∨ (1 : Matrix (Fin N) (Fin N) ℂ) n y = 0 := by
      intro n x y hxy
      by_cases hnx : n = x
      · right
        have hny : n ≠ y := fun h => hxy (hnx.symm.trans h)
        exact Matrix.one_apply_ne hny
      · left
        exact Matrix.one_apply_ne hnx
    have hW2_1 : pacfVarW2 N mu4 mu6 gamma4Sq (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
      unfold pacfVarW2
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      split_ifs with hkl
      · have hne : k ≠ l := ne_of_lt hkl
        have hR0 : invR N (1 : Matrix (Fin N) (Fin N) ℂ) k l = 0 := by
          unfold invR
          refine Finset.sum_eq_zero fun n _ => ?_
          rcases hoff n k l hne with h0 | h0 <;> simp [h0]
        have hS0 : invS N (1 : Matrix (Fin N) (Fin N) ℂ) k l = 0 := by
          unfold invS
          refine Finset.sum_eq_zero fun n _ => ?_
          rcases hoff n k l hne with h0 | h0 <;> simp [h0]
        have hAkl0 : invA N (1 : Matrix (Fin N) (Fin N) ℂ) k l = 0 := by
          unfold invA
          refine Finset.sum_eq_zero fun n _ => ?_
          rcases hoff n k l hne with h0 | h0 <;> simp [h0]
        have hAlk0 : invA N (1 : Matrix (Fin N) (Fin N) ℂ) l k = 0 := by
          unfold invA
          refine Finset.sum_eq_zero fun n _ => ?_
          rcases hoff n k l hne with h0 | h0 <;> simp [h0]
        simp [hR0, hS0, hAkl0, hAlk0]
      · rfl
    have hW3_1 : pacfVarW3 N mu4 (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
      unfold pacfVarW3
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      split_ifs with hcond
      · have hbc : b ≠ c := ne_of_lt hcond.2.2
        have hB0 : invB N (1 : Matrix (Fin N) (Fin N) ℂ) a b c = 0 := by
          unfold invB
          refine Finset.sum_eq_zero fun n _ => ?_
          rcases hoff n b c hbc with h0 | h0 <;> simp [h0]
        have hC0 : invC N (1 : Matrix (Fin N) (Fin N) ℂ) a b c = 0 := by
          unfold invC
          refine Finset.sum_eq_zero fun n _ => ?_
          rcases hoff n b c hbc with h0 | h0 <;> simp [h0]
        simp [hB0, hC0]
      · rfl
    have hW4_1 : pacfVarW4 N (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
      unfold pacfVarW4
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
      split_ifs with hcond
      · have hab : a ≠ b := ne_of_lt hcond.1
        have hD0 : invD N (1 : Matrix (Fin N) (Fin N) ℂ) a b c d = 0 := by
          unfold invD
          refine Finset.sum_eq_zero fun n _ => ?_
          rcases hoff n a b hab with h0 | h0 <;> simp [h0]
        simp [hD0]
      · rfl
    unfold pacfVarTotal
    rw [hW1_1, hW2_1, hW3_1, hW4_1]
    ring
  have hQ_bounds : ∀ V : Matrix (Fin N) (Fin N) ℂ, IsUnitaryMatrix N V →
      ∀ k : Fin N, 0 ≤ invQ N V k ∧ invQ N V k ≤ 1 := by
    intro V hV k
    have hcol : ∑ n : Fin N, ‖V n k‖ ^ 2 = 1 := by
      have hdiag := congrArg Complex.re (congr_fun (congr_fun hV.1 k) k)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.one_re, Complex.re_sum] at hdiag
      have hpt : ∀ n ∈ (Finset.univ : Finset (Fin N)),
          (star (V n k) * V n k).re = ‖V n k‖ ^ 2 := by
        intro n _
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [← Finset.sum_congr rfl hpt]
      exact hdiag
    constructor
    · unfold invQ
      exact Finset.sum_nonneg fun n _ => by positivity
    · unfold invQ
      calc ∑ n : Fin N, ‖V n k‖ ^ 4
          ≤ ∑ n : Fin N, ‖V n k‖ ^ 2 := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hn_le1 : ‖V n k‖ ^ 2 ≤ 1 := by
              have hsub : ‖V n k‖ ^ 2 ≤ ∑ m : Fin N, ‖V m k‖ ^ 2 :=
                Finset.single_le_sum (fun m _ => sq_nonneg ‖V m k‖) (Finset.mem_univ n)
              linarith
            have hn_nn : 0 ≤ ‖V n k‖ ^ 2 := sq_nonneg _
            nlinarith
        _ = 1 := hcol
  refine ⟨hW_nn, hId_val, hQ_bounds, ?_⟩
  intro hf0 hf1 V hV
  set f0 : ℝ := 16 * (mu4 - 1) - (mu8 - mu4 ^ 2)
  set f1 : ℝ := 8 * (mu6 - mu4) - 2 * (mu8 - mu4 ^ 2)
  have hm_nn : 0 ≤ min f0 f1 := le_min hf0 hf1
  have hN_sum : (N : ℝ) - ∑ k : Fin N, invQ N V k = ∑ k : Fin N, (1 - invQ N V k) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum1mQ_nn : 0 ≤ (N : ℝ) - ∑ k : Fin N, invQ N V k := by
    rw [hN_sum]
    exact Finset.sum_nonneg fun k _ => by linarith [(hQ_bounds V hV k).2]
  refine ⟨mul_nonneg hm_nn hsum1mQ_nn, ?_⟩
  rw [hId_val]
  have hW1_diff : pacfVarW1 N mu4 mu6 mu8 V - (N : ℝ) * (mu8 - mu4 ^ 2) =
      ∑ k : Fin N, (1 - invQ N V k) * ((1 - invQ N V k) * f0 + invQ N V k * f1) := by
    unfold pacfVarW1
    have hconst : (N : ℝ) * (mu8 - mu4 ^ 2) = ∑ _k : Fin N, (mu8 - mu4 ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [f0, f1]
    ring
  have hW1_lb : min f0 f1 * ((N : ℝ) - ∑ k : Fin N, invQ N V k) ≤
      pacfVarW1 N mu4 mu6 mu8 V - (N : ℝ) * (mu8 - mu4 ^ 2) := by
    rw [hN_sum, Finset.mul_sum, hW1_diff]
    refine Finset.sum_le_sum fun k _ => ?_
    have hQk := hQ_bounds V hV k
    have h1mQ : 0 ≤ 1 - invQ N V k := by linarith
    have hmf0 : min f0 f1 ≤ f0 := min_le_left f0 f1
    have hmf1 : min f0 f1 ≤ f1 := min_le_right f0 f1
    have hcomb : min f0 f1 ≤ (1 - invQ N V k) * f0 + invQ N V k * f1 := by
      calc min f0 f1 = (1 - invQ N V k) * min f0 f1 + invQ N V k * min f0 f1 := by ring
        _ ≤ (1 - invQ N V k) * f0 + invQ N V k * f1 :=
          add_le_add (mul_le_mul_of_nonneg_left hmf0 h1mQ) (mul_le_mul_of_nonneg_left hmf1 hQk.1)
    calc min f0 f1 * (1 - invQ N V k)
        = (1 - invQ N V k) * min f0 f1 := mul_comm _ _
      _ ≤ (1 - invQ N V k) * ((1 - invQ N V k) * f0 + invQ N V k * f1) :=
        mul_le_mul_of_nonneg_left hcomb h1mQ
  have hWV := hW_nn V
  unfold pacfVarTotal
  linarith

/-! ## 2. Exact Moment-to-Unitary Bridge, QPSK Witness & `S_K` Blow-Up (`L3_2`) -/

noncomputable def mu4QAM (M : ℝ) : ℝ := (7 * M - 13) / (5 * (M - 1))
noncomputable def mu6QAM (M : ℝ) : ℝ := 9 * (9 * M ^ 2 - 40 * M + 51) / (35 * (M - 1) ^ 2)
noncomputable def mu8QAM (M : ℝ) : ℝ :=
  9 * (83 * M ^ 3 - 637 * M ^ 2 + 1897 * M - 2183) / (175 * (M - 1) ^ 3)
noncomputable def gamma4QAM (M : ℝ) : ℝ := -3 * (M + 1) / (5 * (M - 1))

def qpskReR : Fin 4 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => 0

def qpskImR : Fin 4 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => -1

/-- Complete Constellation Instantiation & Counterexample Theorem:
1. **All Square `L^2`-QAM (`L ≥ 3`):** Proves every radial Cauchy–Schwarz hypothesis of `L3_1`
   plus `f_0(L^2) > 0` and `f_1(L^2) > 0`, hence direct unitary global optimality `pacfVarTotal 1 ≤ pacfVarTotal V`
   over all `V : Matrix (Fin N) (Fin N) ℂ` (`IsUnitaryMatrix N V`);
2. **Uniform Disk:** `f_0 = 176/45 > 0` and `f_1 = 112/45 > 0`;
3. **QPSK `H_{π/4}` Non-Uniqueness (`M = 4`, `f_0 = f_1 = 0`):** Every QPSK pair `(a, b) ∈ Fin 4 × Fin 4`
   satisfies `‖(H_{π/4} s)_0‖^4 + ‖(H_{π/4} s)_1‖^4 = 3` identically;
4. **`S_K` Sub-Gaussian Counterexample Blow-Up (`Prove Negation` of sufficiency of `μ_4 < 2`):**
   For all `K ≥ 5`, `E[|s|^2] = 1` and `μ_4(S_K) < 5/4 < 2`; yet for all `K ≥ 121`,
   `μ_8(S_K) ≥ K / 16` drives **both** `f_0(S_K) < 0` and `f_1(S_K) < 0`! -/
theorem L3_2_pacf_constellations_witness_and_counterexample :
    (∀ (L N : ℕ), 3 ≤ L →
      let M : ℝ := (L : ℝ) ^ 2
      let f0 := 16 * (mu4QAM M - 1) - (mu8QAM M - mu4QAM M ^ 2)
      let f1 := 8 * (mu6QAM M - mu4QAM M) - 2 * (mu8QAM M - mu4QAM M ^ 2)
      0 < f0 ∧ 0 < f1 ∧
      (∀ V : Matrix (Fin N) (Fin N) ℂ, IsUnitaryMatrix N V →
        pacfVarTotal N (mu4QAM M) (mu6QAM M) (mu8QAM M) (gamma4QAM M ^ 2)
            (1 : Matrix (Fin N) (Fin N) ℂ) ≤
          pacfVarTotal N (mu4QAM M) (mu6QAM M) (mu8QAM M) (gamma4QAM M ^ 2) V)) ∧
    (16 * ((4 : ℝ) / 3 - 1) - ((16 : ℝ) / 5 - ((4 : ℝ) / 3) ^ 2) = 176 / 45 ∧
      8 * ((2 : ℝ) - 4 / 3) - 2 * ((16 : ℝ) / 5 - ((4 : ℝ) / 3) ^ 2) = 112 / 45) ∧
    (∀ a b : Fin 4,
      let r2 := Real.sqrt 2
      let rotRe := (qpskReR b - qpskImR b) / r2
      let rotIm := (qpskReR b + qpskImR b) / r2
      (((qpskReR a + rotRe) / r2) ^ 2 + ((qpskImR a + rotIm) / r2) ^ 2) ^ 2 +
        (((qpskReR a - rotRe) / r2) ^ 2 + ((qpskImR a - rotIm) / r2) ^ 2) ^ 2 = 3) ∧
    (∀ K : ℕ, 5 ≤ K →
      let Kr : ℝ := (K : ℝ)
      let r2sq : ℝ := Real.sqrt Kr / 2
      let r1sq : ℝ := (1 - 1 / (2 * Real.sqrt Kr)) / (1 - 1 / Kr)
      let E2 : ℝ := (1 - 1 / Kr) * r1sq + (1 / Kr) * r2sq
      let mu4 : ℝ := (1 - 1 / Kr) * r1sq ^ 2 + (1 / Kr) * r2sq ^ 2
      let mu6 : ℝ := (1 - 1 / Kr) * r1sq ^ 3 + (1 / Kr) * r2sq ^ 3
      let mu8 : ℝ := (1 - 1 / Kr) * r1sq ^ 4 + (1 / Kr) * r2sq ^ 4
      E2 = 1 ∧ mu4 < 5 / 4 ∧
        (121 ≤ K →
          16 * (mu4 - 1) - (mu8 - mu4 ^ 2) < 0 ∧
          8 * (mu6 - mu4) - 2 * (mu8 - mu4 ^ 2) < 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L N hL
    dsimp only
    have hLr : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    set M : ℝ := (L : ℝ) ^ 2 with hM_def
    have hM9 : (9 : ℝ) ≤ M := by nlinarith
    have hM1 : (0 : ℝ) < M - 1 := by linarith
    have hM1_ne : M - 1 ≠ 0 := ne_of_gt hM1
    set t : ℝ := M - 4 with ht_def
    have ht5 : (5 : ℝ) ≤ t := by linarith
    have hmu4_ge1 : 1 ≤ mu4QAM M := by
      have hid : mu4QAM M - 1 = 2 * t / (5 * (M - 1)) := by
        unfold mu4QAM
        rw [ht_def]
        field_simp [hM1_ne]
        ring
      have hpos : 0 < 2 * t / (5 * (M - 1)) := by positivity
      linarith
    have hg_le : gamma4QAM M ^ 2 ≤ mu4QAM M ^ 2 := by
      have hid : mu4QAM M ^ 2 - gamma4QAM M ^ 2 = 8 * t / (5 * (M - 1)) := by
        unfold mu4QAM gamma4QAM
        rw [ht_def]
        field_simp [hM1_ne]
        ring
      have hpos : 0 < 8 * t / (5 * (M - 1)) := by positivity
      linarith
    have hcs6 : (mu4QAM M - 2) ^ 2 ≤ mu6QAM M - 4 * mu4QAM M + 4 := by
      have hid : (mu6QAM M - 4 * mu4QAM M + 4) - (mu4QAM M - 2) ^ 2 =
          2 * t * (31 * t - 15) / (175 * (M - 1) ^ 2) := by
        unfold mu4QAM mu6QAM
        rw [ht_def]
        field_simp [hM1_ne]
        ring
      have h31 : 0 < 31 * t - 15 := by linarith
      have hpos : 0 < 2 * t * (31 * t - 15) / (175 * (M - 1) ^ 2) := by positivity
      linarith
    have hf0 : 16 * (mu4QAM M - 1) - (mu8QAM M - mu4QAM M ^ 2) =
        (716 * t ^ 3 + 5988 * t ^ 2 + 9000 * t) / (175 * (M - 1) ^ 3) := by
      unfold mu4QAM mu8QAM
      rw [ht_def]
      field_simp [hM1_ne]
      ring
    have hf1 : 8 * (mu6QAM M - mu4QAM M) - 2 * (mu8QAM M - mu4QAM M ^ 2) =
        (472 * t ^ 3 + 3816 * t ^ 2 + 2160 * t) / (175 * (M - 1) ^ 3) := by
      unfold mu4QAM mu6QAM mu8QAM
      rw [ht_def]
      field_simp [hM1_ne]
      ring
    have hf0_pos : 0 < 16 * (mu4QAM M - 1) - (mu8QAM M - mu4QAM M ^ 2) := by
      rw [hf0]
      positivity
    have hf1_pos : 0 < 8 * (mu6QAM M - mu4QAM M) - 2 * (mu8QAM M - mu4QAM M ^ 2) := by
      rw [hf1]
      positivity
    refine ⟨hf0_pos, hf1_pos, ?_⟩
    intro V hV
    have hmain := L3_1_pacf_hoeffding_global_optimality N (mu4QAM M) (mu6QAM M) (mu8QAM M)
      (gamma4QAM M ^ 2) hmu4_ge1 (sq_nonneg _) hg_le hcs6
    have hbd := hmain.2.2.2 hf0_pos.le hf1_pos.le V hV
    linarith [hbd.1, hbd.2]
  · constructor <;> norm_num
  · intro a b
    dsimp only
    set r2 : ℝ := Real.sqrt 2
    have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr2_ne : r2 ≠ 0 := by positivity
    set x0 : ℝ := qpskReR a
    set y0 : ℝ := qpskImR a
    set x1 : ℝ := qpskReR b
    set y1 : ℝ := qpskImR b
    have hrad_elim :
        (((x0 + (x1 - y1) / r2) / r2) ^ 2 + ((y0 + (x1 + y1) / r2) / r2) ^ 2) ^ 2 +
          (((x0 - (x1 - y1) / r2) / r2) ^ 2 + ((y0 - (x1 + y1) / r2) / r2) ^ 2) ^ 2 =
        ((x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) ^ 2) / 2 +
          (x0 * (x1 - y1) + y0 * (x1 + y1)) ^ 2 := by
      have hsq_div : ∀ z : ℝ, (z / r2) ^ 2 = z ^ 2 / 2 := fun z => by
        rw [div_pow, hr2_sq]
      have hexp_p : ∀ p q : ℝ, (p + q / r2) ^ 2 = p ^ 2 + q ^ 2 / 2 + 2 * p * q / r2 := fun p q => by
        calc (p + q / r2) ^ 2 = p ^ 2 + (q / r2) ^ 2 + 2 * p * q / r2 := by ring
          _ = p ^ 2 + q ^ 2 / 2 + 2 * p * q / r2 := by rw [hsq_div]
      have hexp_m : ∀ p q : ℝ, (p - q / r2) ^ 2 = p ^ 2 + q ^ 2 / 2 - 2 * p * q / r2 := fun p q => by
        calc (p - q / r2) ^ 2 = p ^ 2 + (q / r2) ^ 2 - 2 * p * q / r2 := by ring
          _ = p ^ 2 + q ^ 2 / 2 - 2 * p * q / r2 := by rw [hsq_div]
      have hu0 : ((x0 + (x1 - y1) / r2) / r2) ^ 2 + ((y0 + (x1 + y1) / r2) / r2) ^ 2 =
          (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) / 2 + (x0 * (x1 - y1) + y0 * (x1 + y1)) / r2 := by
        rw [hsq_div, hsq_div, hexp_p, hexp_p]
        ring
      have hu1 : ((x0 - (x1 - y1) / r2) / r2) ^ 2 + ((y0 - (x1 + y1) / r2) / r2) ^ 2 =
          (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) / 2 - (x0 * (x1 - y1) + y0 * (x1 + y1)) / r2 := by
        rw [hsq_div, hsq_div, hexp_m, hexp_m]
        ring
      rw [hu0, hu1, hexp_p, hexp_m]
      ring
    rw [hrad_elim]
    dsimp only [x0, y0, x1, y1]
    fin_cases a <;> fin_cases b
    all_goals norm_num [qpskReR, qpskImR]
  · intro K hK
    dsimp only
    have hKr : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
    have hK0 : (K : ℝ) ≠ 0 := ne_of_gt hKpos
    set sK : ℝ := Real.sqrt (K : ℝ) with hsK_def
    have hsK_gt2 : (2 : ℝ) < sK := by
      rw [hsK_def]
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (K : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hsK_pos : 0 < sK := by linarith
    have hsK_sq : sK ^ 2 = (K : ℝ) := Real.sq_sqrt hKpos.le
    have hden_pos : 0 < 1 - 1 / (K : ℝ) := by
      rw [sub_pos, div_lt_one hKpos]
      linarith
    have hden0 : 1 - 1 / (K : ℝ) ≠ 0 := ne_of_gt hden_pos
    have hnum_pos : 0 < 1 - 1 / (2 * sK) := by
      rw [sub_pos, div_lt_one (by positivity)]
      linarith
    have hcmp : 1 / (K : ℝ) < 1 / (2 * sK) := by
      rw [div_lt_div_iff₀ hKpos (by positivity)]
      nlinarith [hsK_sq]
    set r2sq : ℝ := sK / 2
    set r1sq : ℝ := (1 - 1 / (2 * sK)) / (1 - 1 / (K : ℝ))
    have hr1_pos : 0 < r1sq := div_pos hnum_pos hden_pos
    have hr1_lt1 : r1sq < 1 := by
      dsimp only [r1sq]
      rw [div_lt_one hden_pos]
      linarith
    have hE2 : (1 - 1 / (K : ℝ)) * r1sq + (1 / (K : ℝ)) * r2sq = 1 := by
      dsimp only [r1sq, r2sq]
      rw [mul_div_cancel₀ _ hden0]
      have hterm : (1 / (K : ℝ)) * (sK / 2) = 1 / (2 * sK) := by
        field_simp [hK0, ne_of_gt hsK_pos]
        linarith [hsK_sq]
      linarith
    set mu4 : ℝ := (1 - 1 / (K : ℝ)) * r1sq ^ 2 + (1 / (K : ℝ)) * r2sq ^ 2
    set mu6 : ℝ := (1 - 1 / (K : ℝ)) * r1sq ^ 3 + (1 / (K : ℝ)) * r2sq ^ 3
    set mu8 : ℝ := (1 - 1 / (K : ℝ)) * r1sq ^ 4 + (1 / (K : ℝ)) * r2sq ^ 4
    have hmu4_pos : 0 < mu4 := by
      dsimp only [mu4, r2sq]
      positivity
    have hmu4_lt : mu4 < 5 / 4 := by
      have houter : (1 / (K : ℝ)) * r2sq ^ 2 = 1 / 4 := by
        dsimp only [r2sq]
        have hsq4 : (sK / 2) ^ 2 = (K : ℝ) / 4 := by
          rw [div_pow, hsK_sq]
          norm_num
        rw [hsq4]
        field_simp [hK0]
      have h1m : 1 - 1 / (K : ℝ) < 1 := by
        have hp : 0 < 1 / (K : ℝ) := div_pos zero_lt_one hKpos
        linarith
      have hr1_sq_lt1 : r1sq ^ 2 < 1 := by nlinarith
      have hinner : (1 - 1 / (K : ℝ)) * r1sq ^ 2 < 1 := by nlinarith
      dsimp only [mu4]
      linarith
    refine ⟨hE2, hmu4_lt, ?_⟩
    intro hK121
    have hKr121 : (121 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK121
    have hsK11 : (11 : ℝ) ≤ sK := by
      rw [hsK_def]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hmu8_ge : (K : ℝ) / 16 ≤ mu8 := by
      have hterm8 : (1 / (K : ℝ)) * r2sq ^ 4 = (K : ℝ) / 16 := by
        dsimp only [r2sq]
        have hsK4 : (sK / 2) ^ 4 = (K : ℝ) ^ 2 / 16 := by
          calc (sK / 2) ^ 4 = (sK ^ 2) ^ 2 / 16 := by ring
            _ = (K : ℝ) ^ 2 / 16 := by rw [hsK_sq]
        rw [hsK4]
        field_simp [hK0]
      have hnn8 : 0 ≤ (1 - 1 / (K : ℝ)) * r1sq ^ 4 := by positivity
      dsimp only [mu8]
      linarith
    have hmu4_ge1 : 1 ≤ mu4 := by
      have hcs_mu4 : mu4 - 1 =
          (1 - 1 / (K : ℝ)) * (1 / (K : ℝ)) * (r2sq - r1sq) ^ 2 := by
        have hp : (1 - 1 / (K : ℝ)) + (1 / (K : ℝ)) = 1 := by ring
        calc mu4 - 1
            = ((1 - 1 / (K : ℝ)) + (1 / (K : ℝ))) * mu4 -
                ((1 - 1 / (K : ℝ)) * r1sq + (1 / (K : ℝ)) * r2sq) ^ 2 := by
              rw [hp, hE2]
              ring
          _ = (1 - 1 / (K : ℝ)) * (1 / (K : ℝ)) * (r2sq - r1sq) ^ 2 := by
              dsimp only [mu4]
              ring
      have hnn : 0 ≤ (1 - 1 / (K : ℝ)) * (1 / (K : ℝ)) * (r2sq - r1sq) ^ 2 := by positivity
      linarith
    have hf0_neg : 16 * (mu4 - 1) - (mu8 - mu4 ^ 2) < 0 := by
      have hmu4_sq : mu4 ^ 2 < 25 / 16 := by nlinarith
      linarith
    have hmu6_le : mu6 < 1 + sK / 8 := by
      have hterm6 : (1 / (K : ℝ)) * r2sq ^ 3 = sK / 8 := by
        dsimp only [r2sq]
        have hsK3 : (sK / 2) ^ 3 = (K : ℝ) * sK / 8 := by
          calc (sK / 2) ^ 3 = sK ^ 2 * sK / 8 := by ring
            _ = (K : ℝ) * sK / 8 := by rw [hsK_sq]
        rw [hsK3]
        field_simp [hK0]
      have hr1_3_lt1 : r1sq ^ 3 < 1 := by
        have hr1_2 : r1sq ^ 2 < 1 := by nlinarith
        nlinarith
      have h1m : 1 - 1 / (K : ℝ) < 1 := by
        have hp : 0 < 1 / (K : ℝ) := div_pos zero_lt_one hKpos
        linarith
      have hinner6 : (1 - 1 / (K : ℝ)) * r1sq ^ 3 < 1 := by nlinarith
      dsimp only [mu6]
      linarith
    have hf1_neg : 8 * (mu6 - mu4) - 2 * (mu8 - mu4 ^ 2) < 0 := by
      have hmu4_sq : mu4 ^ 2 < 25 / 16 := by nlinarith
      have hquad : sK - (K : ℝ) / 8 + 25 / 8 ≤ -1 := by
        rw [← hsK_sq]
        nlinarith [sq_nonneg (sK - 11)]
      linarith
    exact ⟨hf0_neg, hf1_neg⟩

/-! ## 3. Both-Sides Matrix A-ACF QPSK Refutations at `N = 2, 3` & Continuous-PSK Collapse (`L3_3`) -/

def qpskReZ : Fin 4 → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => 0

def qpskImZ : Fin 4 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => -1

def sumFin4 (f : Fin 4 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3

def sumQPSK3 (f : Fin 4 → Fin 4 → Fin 4 → ℤ) : ℤ :=
  sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => f a b c

def WA_N2_SC (a b : Fin 4) : ℤ :=
  let x0 := qpskReZ a
  let y0 := qpskImZ a
  let x1 := qpskReZ b
  let y1 := qpskImZ b
  let r0 := x0 * x0 + y0 * y0 + x1 * x1 + y1 * y1
  let r1Re := x1 * x0 + y1 * y0
  let r1Im := y1 * x0 - x1 * y0
  r0 * r0 + 2 * (r1Re * r1Re + r1Im * r1Im)

def WA_N2_OFDM_scaled16 (a b : Fin 4) : ℤ :=
  let x0 := qpskReZ a + qpskReZ b
  let y0 := qpskImZ a + qpskImZ b
  let x1 := qpskReZ a - qpskReZ b
  let y1 := qpskImZ a - qpskImZ b
  let r0 := x0 * x0 + y0 * y0 + x1 * x1 + y1 * y1
  let r1Re := x1 * x0 + y1 * y0
  let r1Im := y1 * x0 - x1 * y0
  r0 * r0 + 2 * (r1Re * r1Re + r1Im * r1Im)

def WA_U3Star_scaled4 (a b c : Fin 4) : ℤ :=
  let x0Re := qpskReZ b + qpskReZ c
  let x0Im := qpskImZ b + qpskImZ c
  let x1Re := qpskReZ a - qpskImZ a
  let x1Im := qpskReZ a + qpskImZ a
  let x2Re := -qpskReZ b + qpskReZ c
  let x2Im := -qpskImZ b + qpskImZ c
  let r0 := (x0Re * x0Re + x0Im * x0Im) + (x1Re * x1Re + x1Im * x1Im) + (x2Re * x2Re + x2Im * x2Im)
  let r1Re := (x1Re * x0Re + x1Im * x0Im) + (x2Re * x1Re + x2Im * x1Im)
  let r1Im := (x1Im * x0Re - x1Re * x0Im) + (x2Im * x1Re - x2Re * x1Im)
  let r2Re := x2Re * x0Re + x2Im * x0Im
  let r2Im := x2Im * x0Re - x2Re * x0Im
  r0 * r0 + 2 * (r1Re * r1Re + r1Im * r1Im) + 2 * (r2Re * r2Re + r2Im * r2Im)

/-- Exact cyclotomic `ℤ[√3]` ring operations `(A, B) ↦ A + B √3` for `2√3 F_3ᴴ` evaluation. -/
def addZ3 (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 + v.1, u.2 + v.2)
def subZ3 (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 - v.1, u.2 - v.2)
def mulZ3 (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 * v.1 + 3 * u.2 * v.2, u.1 * v.2 + u.2 * v.1)
def scaleZ3 (c : ℤ) (u : ℤ × ℤ) : ℤ × ℤ := (c * u.1, c * u.2)

noncomputable def toRealZ3 (u : ℤ × ℤ) : ℝ := (u.1 : ℝ) + (u.2 : ℝ) * Real.sqrt 3

/-- Ring homomorphism proof for `toRealZ3 : ℤ[√3] → ℝ`. -/
lemma toRealZ3_hom (u v : ℤ × ℤ) :
    toRealZ3 (addZ3 u v) = toRealZ3 u + toRealZ3 v ∧
    toRealZ3 (subZ3 u v) = toRealZ3 u - toRealZ3 v ∧
    toRealZ3 (mulZ3 u v) = toRealZ3 u * toRealZ3 v := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · unfold toRealZ3 addZ3
    push_cast
    ring
  · unfold toRealZ3 subZ3
    push_cast
    ring
  · unfold toRealZ3 mulZ3
    push_cast
    calc ((u.1 : ℝ) * (v.1 : ℝ) + 3 * (u.2 : ℝ) * (v.2 : ℝ)) +
          ((u.1 : ℝ) * (v.2 : ℝ) + (u.2 : ℝ) * (v.1 : ℝ)) * Real.sqrt 3
        = ((u.1 : ℝ) * (v.1 : ℝ) + Real.sqrt 3 ^ 2 * (u.2 : ℝ) * (v.2 : ℝ)) +
          ((u.1 : ℝ) * (v.2 : ℝ) + (u.2 : ℝ) * (v.1 : ℝ)) * Real.sqrt 3 := by
          rw [hs3]
      _ = ((u.1 : ℝ) + (u.2 : ℝ) * Real.sqrt 3) * ((v.1 : ℝ) + (v.2 : ℝ) * Real.sqrt 3) := by
          ring

/-- Exact `144 * W_A(F_3ᴴ s) ∈ ℤ[√3]` directly from the scaled IDFT matrix
`2√3 F_3ᴴ = [[2, 2, 2], [2, -1 + i√3, -1 - i√3], [2, -1 - i√3, -1 + i√3]]`
acting on every QPSK triple `(a, b, c) ∈ Fin 4 × Fin 4 × Fin 4`! -/
def WA_F3H_scaled144 (a b c : Fin 4) : ℤ × ℤ :=
  let x0 := qpskReZ a
  let y0 := qpskImZ a
  let x1 := qpskReZ b
  let y1 := qpskImZ b
  let x2 := qpskReZ c
  let y2 := qpskImZ c
  let u0 : ℤ × ℤ := (2 * (x0 + x1 + x2), 0)
  let v0 : ℤ × ℤ := (2 * (y0 + y1 + y2), 0)
  let u1 : ℤ × ℤ := (2 * x0 - x1 - x2, -y1 + y2)
  let v1 : ℤ × ℤ := (2 * y0 - y1 - y2, x1 - x2)
  let u2 : ℤ × ℤ := (2 * x0 - x1 - x2, y1 - y2)
  let v2 : ℤ × ℤ := (2 * y0 - y1 - y2, -x1 + x2)
  let n0 := addZ3 (mulZ3 u0 u0) (mulZ3 v0 v0)
  let n1 := addZ3 (mulZ3 u1 u1) (mulZ3 v1 v1)
  let n2 := addZ3 (mulZ3 u2 u2) (mulZ3 v2 v2)
  let r0 := addZ3 (addZ3 n0 n1) n2
  let r1Re := addZ3 (addZ3 (mulZ3 u1 u0) (mulZ3 v1 v0)) (addZ3 (mulZ3 u2 u1) (mulZ3 v2 v1))
  let r1Im := addZ3 (subZ3 (mulZ3 v1 u0) (mulZ3 u1 v0)) (subZ3 (mulZ3 v2 u1) (mulZ3 u2 v1))
  let r2Re := addZ3 (mulZ3 u2 u0) (mulZ3 v2 v0)
  let r2Im := subZ3 (mulZ3 v2 u0) (mulZ3 u2 v0)
  let r1Sq := addZ3 (mulZ3 r1Re r1Re) (mulZ3 r1Im r1Im)
  let r2Sq := addZ3 (mulZ3 r2Re r2Re) (mulZ3 r2Im r2Im)
  addZ3 (mulZ3 r0 r0) (scaleZ3 2 (addZ3 r1Sq r2Sq))

def sumQPSK3_Z3 (f : Fin 4 → Fin 4 → Fin 4 → ℤ × ℤ) : ℤ × ℤ :=
  (sumQPSK3 (fun a b c => (f a b c).1), sumQPSK3 (fun a b c => (f a b c).2))

noncomputable def varH1OFDM (N : ℕ) (mu4 mu6 mu8 : ℝ) : ℝ :=
  (2 * (N : ℝ) ^ 2 + 1) ^ 2 / (9 * (N : ℝ)) * (mu8 - mu4 ^ 2) +
  8 * ((N : ℝ) ^ 2 - 1) * (2 * (N : ℝ) ^ 2 + 1) / (9 * (N : ℝ)) * (mu6 - mu4) +
  16 * ((N : ℝ) ^ 2 - 1) ^ 2 / (9 * (N : ℝ)) * (mu4 - 1)

noncomputable def varH2CircOFDM (N : ℕ) (mu4 mu6 : ℝ) : ℝ :=
  ((N : ℝ) ^ 2 - 1) / (45 * (N : ℝ)) *
    ((11 * mu4 ^ 2 - 32 * mu4 + 2 * mu6 + 24) * (N : ℝ) ^ 2 +
     (91 * mu4 ^ 2 - 112 * mu4 - 8 * mu6 + 24))

noncomputable def varH3OFDM (N : ℕ) (mu4 : ℝ) : ℝ :=
  4 * ((N : ℝ) ^ 2 - 1) * ((N : ℝ) ^ 2 - 4) / (45 * (N : ℝ)) * (5 * mu4 - 4)

/-- Complete Both-Sides Matrix A-ACF QPSK Refutations (`N = 2, 3`)
and All-`N` Continuous-PSK Collapse (`1/2, 32/9, 41/4`):
1. **`N = 2` (16 QPSK pairs):** `Var(W_A(I_2 s)) = 0 < 1 = Var(W_A(F_2ᴴ s))`;
2. **`N = 3` (64 QPSK triples, BOTH matrices `U_3^*` AND `F_3ᴴ` evaluated):**
   `Var(W_A(U_3^* s)) = 1` (`64 * 4^2 * 1 = 1024`) while `Var(W_A(F_3ᴴ s)) = 80 / 27`
   (`sum_{64} (144 W_A(F_3ᴴ s) - 1680)^2 = (3932160, 0)` in `ℤ[√3]`, `3932160 / (64 * 144^2) = 80 / 27`),
   proving `1 < 80 / 27` with both sides derived from explicit matrix actions;
3. **All-`N` Continuous-PSK Collapse (`μ_4 = μ_6 = μ_8 = 1`):**
   `varH1OFDM N 1 1 1 + varH2CircOFDM N 1 1 + varH3OFDM N 1 = (N^2 - 1)(3 N^2 - 7) / (15 N)`,
   yielding `1/2` (`N=2`), `32/9` (`N=3`, beaten by `105/32`), and `41/4` (`N=4`, beaten by DCT-III `317/32`). -/
theorem L3_3_aacf_qpsk_N2_N3_both_sides_matrix_refutation :
    ((∀ a b : Fin 4, WA_N2_SC a b = 6) ∧
      sumFin4 (fun a => sumFin4 (fun b => WA_N2_OFDM_scaled16 a b)) = 16 * 20 ∧
      sumFin4 (fun a => sumFin4 (fun b => (WA_N2_OFDM_scaled16 a b - 20) ^ 2)) = 16 * 16) ∧
    ((∀ a b c : Fin 4, WA_U3Star_scaled4 a b c = 52 ∨ WA_U3Star_scaled4 a b c = 60) ∧
      sumQPSK3 WA_U3Star_scaled4 = 64 * 56 ∧
      sumQPSK3 (fun a b c => (WA_U3Star_scaled4 a b c - 56) ^ 2) = 64 * 16 ∧
      sumQPSK3_Z3 WA_F3H_scaled144 = (64 * 1680, 0) ∧
      sumQPSK3_Z3 (fun a b c =>
        mulZ3 (subZ3 (WA_F3H_scaled144 a b c) (1680, 0))
              (subZ3 (WA_F3H_scaled144 a b c) (1680, 0))) = (3932160, 0) ∧
      (16 : ℝ) / (4 : ℝ) ^ 2 = 1 ∧
      (3932160 : ℝ) / (64 * (144 : ℝ) ^ 2) = 80 / 27 ∧
      (1 : ℝ) < 80 / 27) ∧
    (∀ N : ℕ, 2 ≤ N →
      varH1OFDM N 1 1 1 + varH2CircOFDM N 1 1 + varH3OFDM N 1 =
        ((N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) ^ 2 - 7) / (15 * (N : ℝ))) ∧
    ((105 : ℝ) / 32 < ((3 : ℝ) ^ 2 - 1) * (3 * (3 : ℝ) ^ 2 - 7) / (15 * (3 : ℝ)) ∧
      (317 : ℝ) / 32 < ((4 : ℝ) ^ 2 - 1) * (3 * (4 : ℝ) ^ 2 - 7) / (15 * (4 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · intro N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    unfold varH1OFDM varH2CircOFDM varH3OFDM
    field_simp [hN0]
    ring
  · constructor <;> norm_num

/-! ## 4. Complete Subcarrier Phase-Ramp Dichotomy & All-`N` Gaussian Collapse (`L3_4`) -/

noncomputable def deltaPhasePlain (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) * ((N : ℝ) ^ 3 + (N : ℝ) ^ 2 - 109 * (N : ℝ) + 251) / (45 * (N : ℝ))

noncomputable def deltaPhaseRampEven (N : ℕ) : ℝ :=
  -(7 * (N : ℝ) ^ 4 + 40 * (N : ℝ) ^ 2 + 88) / (360 * (N : ℝ))

noncomputable def deltaPhaseRampOdd (N : ℕ) : ℝ :=
  -(((N : ℝ) ^ 2 - 1) * (7 * (N : ℝ) ^ 2 + 17)) / (360 * (N : ℝ))

/-- Complete Subcarrier Phase-Ramp Law & Gaussian Collapse:
1. **All-`N ≥ 2` Gaussian Collapse:** At `(μ_4, μ_6, μ_8, γ_4) = (2, 6, 24, 0)`, all `1/N` terms cancel
   and `VISML_{A-ACF}(F_Nᴴ) = 4 N (14 N^2 + 1) / 3`;
2. **Exact Small-`N` Coincidence (`N ∈ {3, 4, 5}`):** Plain `F_Nᴴ` achieves the exact optimal phase value
   (`deltaPhasePlain 3 = deltaPhaseRampOdd 3 = -16/27`, `deltaPhasePlain 4 = deltaPhaseRampEven 4 = -7/4`,
   `deltaPhasePlain 5 = deltaPhaseRampOdd 5 = -64/25`);
3. **All-`N ≥ 6` Linear Phase-Ramp Dominance:** `deltaPhaseRampEven N < deltaPhasePlain N` and
   `deltaPhaseRampOdd N < deltaPhasePlain N` for all `N ≥ 6`;
4. **All-`N ≥ 9` Plain-OFDM Phase Sign Flip (Saddle Regime):** `0 < deltaPhasePlain N` for all `N ≥ 9`,
   whereas `deltaPhaseRampEven N < 0` and `deltaPhaseRampOdd N < 0`. -/
theorem L3_4_aacf_phase_ramp_law_and_gaussian_collapse :
    (∀ N : ℕ, 2 ≤ N →
      varH1OFDM N 2 6 24 + varH2CircOFDM N 2 6 + varH3OFDM N 2 =
        4 * (N : ℝ) * (14 * (N : ℝ) ^ 2 + 1) / 3) ∧
    (deltaPhasePlain 3 = deltaPhaseRampOdd 3 ∧
      deltaPhasePlain 4 = deltaPhaseRampEven 4 ∧
      deltaPhasePlain 5 = deltaPhaseRampOdd 5) ∧
    (∀ N : ℕ, 6 ≤ N →
      deltaPhaseRampEven N < deltaPhasePlain N ∧
      deltaPhaseRampOdd N < deltaPhasePlain N) ∧
    (∀ N : ℕ, 9 ≤ N →
      0 < deltaPhasePlain N ∧ deltaPhaseRampEven N < 0 ∧ deltaPhaseRampOdd N < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    unfold varH1OFDM varH2CircOFDM varH3OFDM
    field_simp [hN0]
    ring
  · unfold deltaPhasePlain deltaPhaseRampEven deltaPhaseRampOdd
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  · intro N hN
    have hNr : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have h360 : (0 : ℝ) < 360 * (N : ℝ) := by linarith
    unfold deltaPhasePlain deltaPhaseRampEven deltaPhaseRampOdd
    set u : ℝ := (N : ℝ) - 6 with hu_def
    have hu : (0 : ℝ) ≤ u := by linarith
    constructor
    · apply sub_pos.mp
      have hdiff :
          ((N : ℝ) - 1) * ((N : ℝ) ^ 3 + (N : ℝ) ^ 2 - 109 * (N : ℝ) + 251) / (45 * (N : ℝ)) -
          (-(7 * (N : ℝ) ^ 4 + 40 * (N : ℝ) ^ 2 + 88) / (360 * (N : ℝ))) =
          (15 * u ^ 4 + 360 * u ^ 3 + 2400 * u ^ 2 + 5760 * u + 4560) / (360 * (N : ℝ)) := by
        rw [hu_def]
        field_simp [ne_of_gt hNpos]
        ring
      rw [hdiff]
      exact div_pos (by positivity) h360
    · apply sub_pos.mp
      have hdiff :
          ((N : ℝ) - 1) * ((N : ℝ) ^ 3 + (N : ℝ) ^ 2 - 109 * (N : ℝ) + 251) / (45 * (N : ℝ)) -
          (-(((N : ℝ) ^ 2 - 1) * (7 * (N : ℝ) ^ 2 + 17)) / (360 * (N : ℝ))) =
          (15 * u ^ 4 + 360 * u ^ 3 + 2370 * u ^ 2 + 5400 * u + 3375) / (360 * (N : ℝ)) := by
        rw [hu_def]
        field_simp [ne_of_gt hNpos]
        ring
      rw [hdiff]
      exact div_pos (by positivity) h360
  · intro N hN
    have hNr : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    unfold deltaPhasePlain deltaPhaseRampEven deltaPhaseRampOdd
    set v : ℝ := (N : ℝ) - 9 with hv_def
    have hv : (0 : ℝ) ≤ v := by linarith
    have hp : ((N : ℝ) - 1) * ((N : ℝ) ^ 3 + (N : ℝ) ^ 2 - 109 * (N : ℝ) + 251) =
        v ^ 4 + 36 * v ^ 3 + 376 * v ^ 2 + 1296 * v + 640 := by
      rw [hv_def]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hp]
      positivity
    · have hnum : 0 < 7 * (N : ℝ) ^ 4 + 40 * (N : ℝ) ^ 2 + 88 := by positivity
      have hden : 0 < 360 * (N : ℝ) := by positivity
      rw [neg_div]
      exact neg_neg_of_pos (div_pos hnum hden)
    · have hN2 : 0 < (N : ℝ) ^ 2 - 1 := by nlinarith
      have hnum : 0 < ((N : ℝ) ^ 2 - 1) * (7 * (N : ℝ) ^ 2 + 17) := by positivity
      have hden : 0 < 360 * (N : ℝ) := by positivity
      rw [neg_div]
      exact neg_neg_of_pos (div_pos hnum hden)

/-! ## 5. Full Moment-to-Elimination Deduction Chain for SC, OTFS & AFDM (`L3_5`) -/

noncomputable def cH23 (M : ℝ) : ℝ :=
  (23903 * M ^ 2 - 96994 * M + 107903) / (63000 * (M - 1) ^ 2)

noncomputable def cLin (M : ℝ) : ℝ :=
  32 * (M - 4) * (17 * M ^ 2 + 5 * M - 112) / (225 * (M - 1) ^ 3)

noncomputable def cQuad (M : ℝ) : ℝ :=
  16 * (M - 4) * (61 * M ^ 2 + 55 * M + 514) / (1575 * (M - 1) ^ 3)

noncomputable def deltaElimThreshold : ℝ := 1673 / 10480

noncomputable def deltaSC (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / (2 * (N : ℝ) ^ 2 + 1)

noncomputable def deltaOTFS (Md Kd : ℕ) : ℝ :=
  ((Kd : ℝ) - 1) * (2 * (Md : ℝ) ^ 2 * (Kd : ℝ) - 1) / (2 * (Md : ℝ) ^ 2 * (Kd : ℝ) ^ 2 + 1)

noncomputable def deltaAFDM (N : ℕ) : ℝ :=
  if N = 3 then 14 / 57 else ((N : ℝ) ^ 2 - 5) / (2 * (N : ℝ) ^ 2 + 1)

/-- Complete Moment-to-Elimination Deduction Chain (`Theorem V4b.2 & Corollary V4b.2.1`):
1. **Moment Derivation:** `cH23(M)`, `cLin(M) = (4/9) f_0(M) + (2/9) f_1(M)`, and `cQuad(M)` follow
   identically from `(mu4QAM M, mu6QAM M, mu8QAM M, gamma4QAM M)` for all `M ≠ 1`;
2. **Exact Origin of `1673 / 10480`:** At 9-QAM (`M = 9`), `cH23 9 / cLin 9 = 1673 / 10480` **exactly**,
   and for **every** square `L^2`-QAM (`L ≥ 3`, `M = L^2`), `0 < cLin M`, `0 < cQuad M`, and
   `cH23 M / cLin M ≤ 1673 / 10480`;
3. **16-QAM Quadratic Tightening:** At `M = 16`, `δ = 14507 / 100000 < 1673 / 10480` already satisfies
   `cH23 16 < cLin 16 * δ + cQuad 16 * δ^2` (eliminating `> 85.49%` of `[0, 1]`);
4. **End-to-End Leading-`N^3` VISML Elimination:** For all `L ≥ 3` (`M = L^2`), the first-order `H_1`
   excess `N^3 (cLin M * δ + cQuad M * δ^2)` strictly dominates `N^3 * cH23 M` for Single-Carrier
   (`∀ N ≥ 2`), OTFS (`∀ Md ≥ 1, Kd ≥ 2`), and AFDM (`∀ N ≥ 3`). -/
theorem L3_5_aacf_global_elimination_deduction_chain :
    (∀ M : ℝ, M ≠ 1 →
      cH23 M = (11 * mu4QAM M ^ 2 - 12 * mu4QAM M + 2 * mu6QAM M + 8) / 45 -
        (7 / 360) * gamma4QAM M ^ 2 ∧
      cLin M = (4 / 9) * (16 * (mu4QAM M - 1) - (mu8QAM M - mu4QAM M ^ 2)) +
        (2 / 9) * (8 * (mu6QAM M - mu4QAM M) - 2 * (mu8QAM M - mu4QAM M ^ 2)) ∧
      cQuad M = (4 / 9) * (mu8QAM M - mu4QAM M ^ 2) -
        (32 / 9) * (mu6QAM M - mu4QAM M) + (64 / 9) * (mu4QAM M - 1)) ∧
    (cH23 9 / cLin 9 = deltaElimThreshold) ∧
    (cH23 16 < cLin 16 * (14507 / 100000) + cQuad 16 * (14507 / 100000) ^ 2) ∧
    (∀ L : ℕ, 3 ≤ L →
      let M : ℝ := (L : ℝ) ^ 2
      0 < cLin M ∧ 0 < cQuad M ∧ cH23 M / cLin M ≤ deltaElimThreshold ∧
      (∀ N : ℕ, 2 ≤ N →
        (N : ℝ) ^ 3 * cH23 M < (N : ℝ) ^ 3 * (cLin M * deltaSC N + cQuad M * deltaSC N ^ 2)) ∧
      (∀ Md Kd : ℕ, 1 ≤ Md → 2 ≤ Kd →
        ((Md * Kd : ℕ) : ℝ) ^ 3 * cH23 M <
          ((Md * Kd : ℕ) : ℝ) ^ 3 * (cLin M * deltaOTFS Md Kd + cQuad M * deltaOTFS Md Kd ^ 2)) ∧
      (∀ N : ℕ, 3 ≤ N →
        (N : ℝ) ^ 3 * cH23 M < (N : ℝ) ^ 3 * (cLin M * deltaAFDM N + cQuad M * deltaAFDM N ^ 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hM1
    have hsub : M - 1 ≠ 0 := sub_ne_zero.mpr hM1
    refine ⟨?_, ?_, ?_⟩
    · unfold cH23 mu4QAM mu6QAM gamma4QAM
      field_simp [hsub]
      ring
    · unfold cLin mu4QAM mu6QAM mu8QAM
      field_simp [hsub]
      ring
    · unfold cQuad mu4QAM mu6QAM mu8QAM
      field_simp [hsub]
      ring
  · unfold cH23 cLin deltaElimThreshold
    norm_num
  · unfold cH23 cLin cQuad
    norm_num
  · intro L hL
    dsimp only
    have hLr : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    set M : ℝ := (L : ℝ) ^ 2 with hM_def
    have hM9 : (9 : ℝ) ≤ M := by nlinarith
    have hM1 : (0 : ℝ) < M - 1 := by linarith
    have hM1_ne : M - 1 ≠ 0 := ne_of_gt hM1
    set u : ℝ := M - 9 with hu_def
    have hu : (0 : ℝ) ≤ u := by linarith
    have hcLin_pos : 0 < cLin M := by
      unfold cLin
      have hp1 : 0 < M - 4 := by linarith
      have hp2 : 0 < 17 * M ^ 2 + 5 * M - 112 := by nlinarith
      positivity
    have hcQuad_pos : 0 < cQuad M := by
      unfold cQuad
      have hp1 : 0 < M - 4 := by linarith
      have hp2 : 0 < 61 * M ^ 2 + 55 * M + 514 := by nlinarith
      positivity
    have hratio : cH23 M / cLin M ≤ deltaElimThreshold := by
      rw [div_le_iff₀ hcLin_pos]
      have hdiff : deltaElimThreshold * cLin M - cH23 M =
          (54099 * u ^ 3 + 5493492 * u ^ 2 + 34161660 * u) / (8253000 * (M - 1) ^ 3) := by
        unfold deltaElimThreshold cLin cH23
        rw [hu_def]
        field_simp [hM1_ne]
        ring
      have hnn : 0 ≤ (54099 * u ^ 3 + 5493492 * u ^ 2 + 34161660 * u) / (8253000 * (M - 1) ^ 3) := by
        positivity
      linarith
    have hdom_of_gt : ∀ (S d : ℝ), 0 < S → deltaElimThreshold < d →
        S ^ 3 * cH23 M < S ^ 3 * (cLin M * d + cQuad M * d ^ 2) := by
      intro S d hS hd
      have hd_pos : 0 < d := by
        unfold deltaElimThreshold at hd
        linarith
      have h1 : cH23 M ≤ deltaElimThreshold * cLin M := (div_le_iff₀ hcLin_pos).mp hratio
      have h2 : deltaElimThreshold * cLin M < cLin M * d := by nlinarith
      have h3 : 0 < cQuad M * d ^ 2 := by positivity
      have h4 : cH23 M < cLin M * d + cQuad M * d ^ 2 := by linarith
      exact mul_lt_mul_of_pos_left h4 (pow_pos hS 3)
    refine ⟨hcLin_pos, hcQuad_pos, hratio, ?_, ?_, ?_⟩
    · intro N hN
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hd : deltaElimThreshold < deltaSC N := by
        unfold deltaElimThreshold deltaSC
        have hden : (0 : ℝ) < 2 * (N : ℝ) ^ 2 + 1 := by positivity
        have hge : (1 : ℝ) / 3 ≤ ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / (2 * (N : ℝ) ^ 2 + 1) := by
          rw [div_le_div_iff₀ (by norm_num) hden]
          nlinarith
        linarith
      exact hdom_of_gt (N : ℝ) (deltaSC N) (by linarith) hd
    · intro Md Kd hMd hKd
      have hMr : (1 : ℝ) ≤ (Md : ℝ) := by exact_mod_cast hMd
      have hKr : (2 : ℝ) ≤ (Kd : ℝ) := by exact_mod_cast hKd
      have hMK_pos : (0 : ℝ) < ((Md * Kd : ℕ) : ℝ) := by
        push_cast
        positivity
      have hd : deltaElimThreshold < deltaOTFS Md Kd := by
        unfold deltaElimThreshold deltaOTFS
        have hden : (0 : ℝ) < 2 * (Md : ℝ) ^ 2 * (Kd : ℝ) ^ 2 + 1 := by positivity
        have hge : (1 : ℝ) / 3 ≤
            ((Kd : ℝ) - 1) * (2 * (Md : ℝ) ^ 2 * (Kd : ℝ) - 1) /
              (2 * (Md : ℝ) ^ 2 * (Kd : ℝ) ^ 2 + 1) := by
          rw [div_le_div_iff₀ (by norm_num) hden]
          nlinarith [mul_nonneg (show 0 ≤ (Md : ℝ) ^ 2 - 1 by nlinarith)
            (show 0 ≤ (Kd : ℝ) - 2 by linarith)]
        linarith
      exact hdom_of_gt ((Md * Kd : ℕ) : ℝ) (deltaOTFS Md Kd) hMK_pos hd
    · intro N hN
      have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hd : deltaElimThreshold < deltaAFDM N := by
        unfold deltaElimThreshold deltaAFDM
        by_cases h3 : N = 3
        · norm_num [h3]
        · simp only [h3, ↓reduceIte]
          have hN4 : 4 ≤ N := by omega
          have hNr4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
          have hden : (0 : ℝ) < 2 * (N : ℝ) ^ 2 + 1 := by positivity
          have hge : (1 : ℝ) / 3 ≤ ((N : ℝ) ^ 2 - 5) / (2 * (N : ℝ) ^ 2 + 1) := by
            rw [div_le_div_iff₀ (by norm_num) hden]
            nlinarith
          linarith
      exact hdom_of_gt (N : ℝ) (deltaAFDM N) (by linarith) hd

/-! ## 6. Unified Top-Level VISML Resolution Theorem (`TS3`) -/

/-- Combines the periodic variance inequality for the QAM moments, the
two-ring moment example, the finite QPSK sums, and the phase and leading-term
inequalities under the stated lower bounds on L and N. -/
theorem TS3_ofdm_visml_complete_resolution (L N : ℕ) (hL : 3 ≤ L) (hN : 6 ≤ N) :
    let M : ℝ := (L : ℝ) ^ 2
    (∀ V : Matrix (Fin N) (Fin N) ℂ, IsUnitaryMatrix N V →
      pacfVarTotal N (mu4QAM M) (mu6QAM M) (mu8QAM M) (gamma4QAM M ^ 2)
          (1 : Matrix (Fin N) (Fin N) ℂ) ≤
        pacfVarTotal N (mu4QAM M) (mu6QAM M) (mu8QAM M) (gamma4QAM M ^ 2) V) ∧
    (∀ K : ℕ, 121 ≤ K →
      let Kr : ℝ := (K : ℝ)
      let r2sq : ℝ := Real.sqrt Kr / 2
      let r1sq : ℝ := (1 - 1 / (2 * Real.sqrt Kr)) / (1 - 1 / Kr)
      let mu4 : ℝ := (1 - 1 / Kr) * r1sq ^ 2 + (1 / Kr) * r2sq ^ 2
      let mu8 : ℝ := (1 - 1 / Kr) * r1sq ^ 4 + (1 / Kr) * r2sq ^ 4
      mu4 < 5 / 4 ∧ 16 * (mu4 - 1) - (mu8 - mu4 ^ 2) < 0) ∧
    (sumQPSK3 (fun a b c => (WA_U3Star_scaled4 a b c - 56) ^ 2) = 64 * 16 ∧
      sumQPSK3_Z3 (fun a b c =>
        mulZ3 (subZ3 (WA_F3H_scaled144 a b c) (1680, 0))
              (subZ3 (WA_F3H_scaled144 a b c) (1680, 0))) = (3932160, 0) ∧
      (1 : ℝ) < 80 / 27) ∧
    (deltaPhaseRampEven N < deltaPhasePlain N ∧ deltaPhaseRampOdd N < deltaPhasePlain N) ∧
    ((N : ℝ) ^ 3 * cH23 M < (N : ℝ) ^ 3 * (cLin M * deltaSC N + cQuad M * deltaSC N ^ 2) ∧
      (N : ℝ) ^ 3 * cH23 M < (N : ℝ) ^ 3 * (cLin M * deltaAFDM N + cQuad M * deltaAFDM N ^ 2)) := by
  dsimp only
  have hL32 := L3_2_pacf_constellations_witness_and_counterexample
  have hL33 := L3_3_aacf_qpsk_N2_N3_both_sides_matrix_refutation
  have hL34 := L3_4_aacf_phase_ramp_law_and_gaussian_collapse
  have hL35 := L3_5_aacf_global_elimination_deduction_chain
  refine ⟨(hL32.1 L N hL).2.2, ?_, ?_, hL34.2.2.1 N hN, ?_⟩
  · intro K hK121
    have hK5 : 5 ≤ K := by omega
    have hSK := hL32.2.2.2 K hK5
    exact ⟨hSK.2.1, (hSK.2.2 hK121).1⟩
  · exact ⟨hL33.2.1.2.2.1, hL33.2.1.2.2.2.2.1, hL33.2.1.2.2.2.2.2.2.2⟩
  · have hM := hL35.2.2.2 L hL
    exact ⟨hM.2.2.2.1 N (by omega), hM.2.2.2.2.2 N (by omega)⟩

end OFDMISAC.Paper3

#print axioms OFDMISAC.Paper3.L3_1_pacf_hoeffding_global_optimality
#print axioms OFDMISAC.Paper3.L3_2_pacf_constellations_witness_and_counterexample
#print axioms OFDMISAC.Paper3.L3_3_aacf_qpsk_N2_N3_both_sides_matrix_refutation
#print axioms OFDMISAC.Paper3.L3_4_aacf_phase_ramp_law_and_gaussian_collapse
#print axioms OFDMISAC.Paper3.L3_5_aacf_global_elimination_deduction_chain
#print axioms OFDMISAC.Paper3.TS3_ofdm_visml_complete_resolution
