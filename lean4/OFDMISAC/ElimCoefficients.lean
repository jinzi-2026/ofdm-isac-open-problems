import ElimJensen
import Paper3_VISMLComplete

/-! # Finite-dimensional coefficients in the square-QAM comparison
The moment formulas are those in the manuscript. This file bounds the
first-component polynomial at each N, before taking any limit. -/
namespace OFDMISAC.Paper3.Elimination
open Finset
open OFDMISAC.Paper1 OFDMISAC.Paper1.Fourier
noncomputable section
variable {N : ℕ}
open OFDMISAC.Paper3
variable {M : ℝ}

def A (M : ℝ) := mu8QAM M - mu4QAM M ^ 2 - 8*(mu6QAM M - mu4QAM M) +
  16*(mu4QAM M - 1)
def D (M : ℝ) := (mu6QAM M - mu4QAM M) - 4*(mu4QAM M - 1)

theorem constants (h : 9 ≤ M) :
    0 < A M ∧ 0 < -(8*D M) - 17/6*A M ∧
    cLin M = -(8/9)*A M - 16/3*D M ∧ cQuad M = 4/9*A M := by
  have h1 : 0 < M - 1 := by linarith
  have h2 : 0 < M - 4 := by linarith
  have h3 : 0 < M := by linarith
  have p : 0 < 403*M^2 - 215*M - 10898 := by nlinarith
  have e : -(8*D M) - 17/6*A M =
      2*(M-4)*(403*M^2 - 215*M - 10898)/(525*(M-1)^3) := by
    unfold A D mu4QAM mu6QAM mu8QAM
    field_simp
    ring
  have eq : cQuad M = 4/9*A M := by
    unfold cQuad A mu4QAM mu6QAM mu8QAM
    field_simp
    ring
  have hp : 0 < cQuad M := by unfold cQuad; positivity
  refine ⟨by linarith,by rw [e]; positivity,?_,eq⟩
  unfold cLin A D mu4QAM mu6QAM mu8QAM
  field_simp
  ring

theorem peak_range (hn : 2 ≤ N) :
    (2:ℝ)/3 * N < peak N ∧ peak N ≤ 3/4 * N := by
  have hh : (2:ℝ) ≤ N := by exact_mod_cast hn
  have he : (0:ℝ) < N := by linarith
  unfold peak
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem coefficients (hn : 2 ≤ N) (hm : 9 ≤ M) :
    (N:ℝ)^2*cLin M < peak N * (-(2*A M*peak N + 8*N*D M)) ∧
    (N:ℝ)^2*cQuad M < A M * peak N ^ 2 := by
  obtain ⟨ha,hd,el,eq⟩ := constants hm
  obtain ⟨lo,hi⟩ := peak_range hn
  have h : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx : 0 < -(8*N*D M) - 2*A M*(peak N + 2/3*N) := by
    linarith only [mul_le_mul_of_nonneg_left hi ha.le,mul_pos h hd]
  rw [el,eq]
  constructor
  · linarith only [mul_pos (sub_pos.mpr lo) hx]
  · have hp : 0 < peak N + 2/3*(N:ℝ) := by linarith
    linarith only [mul_pos ha (mul_pos (sub_pos.mpr lo) hp)]

end
end OFDMISAC.Paper3.Elimination

#print axioms OFDMISAC.Paper3.Elimination.constants
#print axioms OFDMISAC.Paper3.Elimination.peak_range
#print axioms OFDMISAC.Paper3.Elimination.coefficients
