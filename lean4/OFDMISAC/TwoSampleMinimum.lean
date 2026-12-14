import TwoSampleQAM
import TwoSamplePhase

/-! # The square-QAM minimum and all equality cases

The two scalar equalities are invariant under row phases. They say
that the first row is balanced and its relative phase is π/4 mod π/2.
-/
namespace OFDMISAC.Paper3.Two
open Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix idftMatrix matEntry aperiodicACF)
open OFDMISAC.Paper1.Signal (signal)
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper3.Hoeffding (WA variance variance_two)
noncomputable section
variable {A : Type} [Fintype A] (d : Law A)

def quad (M : ℝ) := C4 (mu4QAM M) (mu6QAM M) (mu8QAM M) - gamma4QAM M^2/2
def slope (M : ℝ) := C2 (mu4QAM M) (mu6QAM M) (mu8QAM M) + 2*quad M

theorem coefficients (M : ℝ) (h : 4 < M) :
    quad M = 18*(M-4)*(M+1)*(M+4)/(25*(M-1)^3) ∧
    slope M = -12*(M-4)*(23*M^2-27*M-122)/(35*(M-1)^3) := by
  have hm : 0 < M-1 := by linarith
  unfold slope quad C2 C4 mu4QAM mu6QAM mu8QAM gamma4QAM
  constructor <;> field_simp <;> ring

theorem strict_signs (M : ℝ) (h : 4 < M) :
    0 < quad M ∧ slope M < 0 ∧ 9/25 < gamma4QAM M^2 := by
  obtain ⟨h1,h2⟩ := coefficients M h
  rw [h1,h2]
  have hm : 0 < M-1 := by linarith
  have h4 : 0 < M-4 := by linarith
  have hp : 0 < M := by linarith
  have ht : 0 < 23*M^2-27*M-122 := by nlinarith
  refine ⟨by positivity,?_,?_⟩
  · apply div_neg_of_neg_of_pos _ (by positivity)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) h4) ht
  · unfold gamma4QAM
    field_simp
    nlinarith

variable {L : ℕ} [NeZero L]

lemma grid_gap (hL : 3 ≤ L) (U : Wave) (hu : IsUnitaryMatrix 2 U) :
    variance (grid L) (WA (grid L) U) - variance (grid L) (WA (grid L) rotated) =
      quad ((L:ℝ)^2)*(1-xval U)^2 + (-slope ((L:ℝ)^2))*(1-xval U) +
      16*gamma4QAM ((L:ℝ)^2)^2*(rel U^2).re^2 := by
  rw [grid_formula hL U hu,grid_formula hL rotated rotated_data.1,
    phase_lower,phase_lower,rotated_data.2.1,rotated_data.2.2]
  unfold slope quad
  ring

theorem qam_minimum (hL : 3 ≤ L) (U : Wave) (hu : IsUnitaryMatrix 2 U) :
    variance (grid L) (WA (grid L) rotated) ≤ variance (grid L) (WA (grid L) U) ∧
    (variance (grid L) (WA (grid L) U) = variance (grid L) (WA (grid L) rotated) ↔
      p U = 1/2 ∧ (rel U^2).re = 0) := by
  have hl : 3 ≤ (L:ℝ) := by exact_mod_cast hL
  obtain ⟨hq,hs,hg⟩ := strict_signs ((L:ℝ)^2) (by nlinarith)
  have hgs : 0 < 16*gamma4QAM ((L:ℝ)^2)^2 := by linarith
  have hx := sub_nonneg.mpr (x_bounds U hu).2
  have a := mul_nonneg hq.le (sq_nonneg (1-xval U))
  have b := mul_nonneg (neg_pos.mpr hs).le hx
  have c := mul_nonneg hgs.le (sq_nonneg (rel U^2).re)
  rw [← balanced_iff U hu,← sub_nonneg,← sub_eq_zero,grid_gap hL U hu]
  refine ⟨by linarith,?_⟩
  constructor
  · intro e
    have he : -slope ((L:ℝ)^2)*(1-xval U) = 0 := by linarith
    have hf : 16*gamma4QAM ((L:ℝ)^2)^2*(rel U^2).re^2 = 0 := by linarith
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (neg_pos.mpr hs).ne')).symm,
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hf).resolve_left hgs.ne')⟩
  · rintro ⟨h1,h2⟩
    simp [h1,h2]

theorem qam_plain_gap (hL : 3 ≤ L) :
    variance (grid L) (WA (grid L) (idftMatrix 2)) -
      variance (grid L) (WA (grid L) rotated) = gamma4QAM ((L:ℝ)^2)^2 ∧
    9/25 < gamma4QAM ((L:ℝ)^2)^2 := by
  have hl : 3 ≤ (L:ℝ) := by exact_mod_cast hL
  refine ⟨?_,(strict_signs _ (by nlinarith : 4 < (L:ℝ)^2)).2.2⟩
  rw [grid_gap hL _ plain_data.1,plain_data.2.1,plain_data.2.2]
  norm_num [Complex.div_re,Complex.div_im,Complex.mul_re,pow_two]
  ring

end
end OFDMISAC.Paper3.Two
#print axioms OFDMISAC.Paper3.Two.coefficients
#print axioms OFDMISAC.Paper3.Two.qam_minimum
#print axioms OFDMISAC.Paper3.Two.qam_plain_gap
