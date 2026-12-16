import WaveInputs
import WaveHessian

/-! # A real differential for the original finite-law objective

Use the real normed space of complex entries as ambient coordinates.
Differentiability follows from the finite Parseval formula, without
dividing by the amplitude of any sample. -/
namespace OFDMISAC.Paper3.Station
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper3.Hoeffding
open OFDMISAC.Paper3.Wave
open Real
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

abbrev Entries (n : ℕ) := Fin n → Fin n → ℂ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def cost (U : Entries N) : ℝ := variance d (WA d (Matrix.of U))

theorem smooth (hn : 0 < N) :
    ContDiff ℝ ⊤ (cost d : Entries N → ℝ) := by
  have h (x : Fin N → A) :
      ContDiff ℝ ⊤ (fun U : Entries N => WA d (Matrix.of U) x) := by
    simp only [aperiodic_parseval d hn, W,Matrix.mul_apply,Matrix.of_apply,
      show ∀ z : ℂ, ‖z‖^4 = (z.re^2+z.im^2)^2 by
        intro z
        rw [show 4 = 2*2 by decide,pow_mul,Complex.sq_norm,Complex.normSq_apply]
        ring]
    simp only [← Complex.reCLM_apply,← Complex.imCLM_apply]
    fun_prop
  change ContDiff ℝ ⊤ (fun U : Entries N => cost d U)
  simp only [cost,variance_two,Moments.expect]
  fun_prop

def differential (U : Entries N) := fderiv ℝ (cost d) U

theorem on_line (hn : 0 < N) (U V : Entries N) :
    HasDerivAt (fun t : ℝ => cost d (U + t • V)) (differential d U V) 0 := by
  have h : HasDerivAt (fun t : ℝ => U + t • V) V 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const V).const_add U)
  have hf := ((smooth d hn).differentiable (by simp)).differentiableAt (x := U)
  have he : HasFDerivAt (cost d) (differential d U) (U + (0:ℝ) • V) := by
    simpa [differential] using hf.hasFDerivAt
  exact he.comp_hasDerivAt 0 h

theorem even_zero (hn : 0 < N) (U V : Entries N)
    (he : ∀ t : ℝ, cost d (U + t • V) = cost d (U + (-t) • V)) :
    differential d U V = 0 := by
  have h := on_line d hn U V
  have k := on_line d hn U (-V)
  rw [show (fun t : ℝ => cost d (U + t • -V)) = (fun t : ℝ => cost d (U + t • V)) by
    funext t
    rw [he t,neg_smul,smul_neg],map_neg] at k
  linarith [h.unique k]

end
end OFDMISAC.Paper3.Station

#print axioms OFDMISAC.Paper3.Station.smooth
#print axioms OFDMISAC.Paper3.Station.on_line
#print axioms OFDMISAC.Paper3.Station.even_zero
