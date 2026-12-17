import SwapSum
import SwapGradient
import Mathlib.Tactic.Abel

/-! # Two coordinates of an independent finite law (Paper 2, F6 L4) -/

namespace OFDMISAC.Paper2.Ranging.Exchange
open Finset hiding expect
open OFDMISAC.Paper1.Moments (expect kurtosis)
open OFDMISAC.Paper2.Ranging.Fourth
open scoped RealInnerProductSpace
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (C : Fin N → E)

def weight (a b : A) := |ξ d a - ξ d b| * |ξ d a|
def mixed (a b : A) := ((ξ d a)^2 + (ξ d b)^2) * weight d a b

theorem pair_nonneg (f : A → A → ℝ) (hf : ∀ a b, 0 ≤ f a b) : 0 ≤ pair d f :=
  sum_nonneg fun a _ => mul_nonneg (d.nonneg a)
    (sum_nonneg fun b _ => mul_nonneg (d.nonneg b) (hf a b))

theorem weight_nn (a b : A) : 0 ≤ weight d a b :=
  mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem mixed_nn (a b : A) : 0 ≤ mixed d a b :=
  mul_nonneg (by positivity) (weight_nn d a b)

def rest (i j : Fin N) := (univ.erase i).erase j

theorem left_out (i j : Fin N) : i ∉ rest i j :=
  fun h => notMem_erase _ _ (mem_erase.mp h).2

theorem right_out (i j : Fin N) : j ∉ rest i j := notMem_erase _ _

theorem unchanged (i j : Fin N) (x : Word N A) :
    Z d C (rest i j) (exchange i j x) = Z d C (rest i j) x := by
  unfold Z
  refine sum_congr rfl fun k hk => ?_
  have hi : k ≠ i := by rintro rfl; exact left_out _ _ hk
  have hj : k ≠ j := by rintro rfl; exact right_out _ _ hk
  simp only [exchange,Equiv.coe_fn_mk,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem expand_pair {i j : Fin N} (hne : i ≠ j) (x : Word N A) :
    Z d C univ x = ξ d (x i) • C i + (ξ d (x j) • C j + Z d C (rest i j) x) := by
  rw [split_sum d C (mem_univ i),
    split_sum d C (mem_erase.mpr ⟨hne.symm,mem_univ j⟩),rest]

theorem change {i j : Fin N} (hne : i ≠ j) (x : Word N A) :
    Z d C univ x - Z d C univ (exchange i j x) = (ξ d (x i)-ξ d (x j)) • (C i-C j) := by
  rw [expand_pair d C hne,expand_pair d C hne,unchanged,sub_smul,smul_sub,smul_sub]
  simp only [exchange,Equiv.coe_fn_mk,Equiv.swap_apply_left,Equiv.swap_apply_right]
  abel

variable {s : Set E} {F : E → ℝ} {K B D : ℝ}

theorem swap_step (g : Gradient F s K) {i j : Fin N} (hne : i ≠ j)
    (hc : ∀ k, ‖C k‖ ≤ B) (hl : ‖C i-C j‖ ≤ D)
    (ha : ∀ x, Z d C univ x ∈ s) (x : Word N A) :
    |(F (Z d C univ x) - F (Z d C univ (exchange i j x)))*ξ d (x i)| ≤
      3*K*D*(‖Z d C (rest i j) x‖^2 * weight d (x i) (x j) + B^2*mixed d (x i) (x j)) := by
  have hk := g.nonneg
  let R (w : Word N A) :=
    3*(‖Z d C (rest i j) w‖^2 + B^2*((ξ d (w i))^2 + (ξ d (w j))^2))
  have hR (w : Word N A) : ‖Z d C univ w‖^2 ≤ R w := by
    rw [expand_pair d C hne]
    apply (three_sq _ _ _).trans
    unfold R
    linarith [term_sq (hc i) (ξ d (w i)),term_sq (hc j) (ξ d (w j))]
  have e : R (exchange i j x) = R x := by
    unfold R
    rw [unchanged]
    simp only [exchange,Equiv.coe_fn_mk,Equiv.swap_apply_left,Equiv.swap_apply_right]
    ring
  have hb := g.segment (ha x) (ha (exchange i j x)) (hR x) ((hR _).trans_eq e)
  rw [change d C hne,norm_smul,Real.norm_eq_abs] at hb
  rw [abs_mul]
  calc
    _ ≤ K*R x*(|ξ d (x i)-ξ d (x j)| * D) * |ξ d (x i)| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have hr : 0 ≤ R x := (sq_nonneg _).trans (hR x)
      exact hb.trans (by gcongr)
    _ = _ := by unfold R mixed weight; ring

end
end OFDMISAC.Paper2.Ranging.Exchange

#print axioms OFDMISAC.Paper2.Ranging.Exchange.unchanged
#print axioms OFDMISAC.Paper2.Ranging.Exchange.change
#print axioms OFDMISAC.Paper2.Ranging.Exchange.swap_step
