import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! # Integrating a quadratic gradient estimate on a convex region (Paper 2) -/

namespace OFDMISAC.Paper2.Ranging.Exchange
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {F : E → ℝ} {K B : ℝ}

/-- The gradient estimate is the input from Taylor's theorem. -/
structure Gradient (F : E → ℝ) (s : Set E) (K : ℝ) : Prop where
  convex : Convex ℝ s
  nonneg : 0 ≤ K
  diff : ∀ x ∈ s, DifferentiableAt ℝ F x
  bound : ∀ x ∈ s, ‖fderiv ℝ F x‖ ≤ K * ‖x‖^2

theorem Gradient.segment (g : Gradient F s K) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) (h1 : ‖x‖^2 ≤ B) (h2 : ‖y‖^2 ≤ B) :
    |F x - F y| ≤ K*B*‖x-y‖ := by
  let r := max ‖x‖ ‖y‖
  have hr : r^2 ≤ B := by
    rcases max_choice ‖x‖ ‖y‖ with e|e
    · simpa only [r,e] using h1
    · simpa only [r,e] using h2
  have c := g.convex.inter (convex_closedBall (0:E) r)
  rw [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => g.diff z hz.1) _ c
    ⟨hy,by simp [Metric.mem_closedBall,r]⟩
    ⟨hx,by simp [Metric.mem_closedBall,r]⟩
  intro z hz
  have h : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hz.2
  exact (g.bound z hz.1).trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans hr) g.nonneg)

omit [NormedSpace ℝ E] in
theorem two_sq (a b : E) : ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

omit [NormedSpace ℝ E] in
theorem three_sq (a b c : E) : ‖a+(b+c)‖^2 ≤ 3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le a (b+c)).trans (add_le_add_right (norm_add_le b c) _)) 2
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖c‖-‖b‖)]

theorem term_sq {v : E} (hv : ‖v‖ ≤ B) (t : ℝ) :
    ‖t • v‖^2 ≤ B^2*t^2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv _) (sq_nonneg _)

end
end OFDMISAC.Paper2.Ranging.Exchange

#print axioms OFDMISAC.Paper2.Ranging.Exchange.Gradient.segment
#print axioms OFDMISAC.Paper2.Ranging.Exchange.three_sq
