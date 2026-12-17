import WaveOptimum
import PhasePositive

/-! # First and second derivatives of the A-ACF variance
These are derivatives along phase directions only. At a minimizing ramp
the restriction to nonzero mean-zero directions removes global phase. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Fourier (truncated)
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
open OFDMISAC.Paper3.Hoeffding
noncomputable section
variable {A : Type} [Fintype A] {N M : ℕ} (d : Law A)

open OFDMISAC.Paper3.Phase
open Real

variable [NeZero N]

lemma transfer {F f : ℝ → ℝ} {a b c : ℝ}
    (h : ∀ t, F t = b + c * f t) (hf : ∀ t, DifferentiableAt ℝ f t)
    (h0 : HasDerivAt f 0 0) (h2 : HasDerivAt (deriv f) a 0) :
    HasDerivAt F 0 0 ∧ HasDerivAt (deriv F) (c*a) 0 := by
  have step (t : ℝ) : HasDerivAt F (c * deriv f t) t := by
    rw [funext h]
    exact ((hf t).hasDerivAt.const_mul c).const_add b
  constructor
  · simpa only [h0.deriv,mul_zero] using step 0
  rw [show deriv F = fun t => c * deriv f t from funext fun t => (step t).deriv]
  exact h2.const_mul c

def along (v : Fin N → ℝ) (t : ℝ) := vis d (fun k => t * v k)
def perturb (r : Fin N) (v : Fin N → ℝ) (t : ℝ) :=
  vis d (fun k => linearPhase r.val k - t * v k)

theorem at_plain (hd : Fourfold d) (h : 3 ≤ N) (v : Fin N → ℝ) :
    HasDerivAt (along d v) 0 0 ∧
    HasDerivAt (deriv (along d v)) (‖gamma d‖^2 * curvature ⟨2,h⟩ v) 0 :=
  transfer (fun _ => variance_phase d hd (by omega) _)
    (fun t => (path_derivative ⟨2,h⟩ rfl v t).differentiableAt)
    (stationary h v) (path_second ⟨2,h⟩ rfl v)

theorem at_ramp (hd : Fourfold d) (r : Fin N) (v : Fin N → ℝ) :
    HasDerivAt (perturb d r v) 0 0 ∧
    HasDerivAt (deriv (perturb d r v)) (‖gamma d‖^2 * curvature r v) 0 :=
  transfer (fun _ => variance_phase d hd (NeZero.pos N) _)
    (fun t => (variation_derivative r v t).differentiableAt)
    (ramp_stationary r v) (ramp_second r v)

theorem negative_direction (hd : Fourfold d) (hg : gamma d ≠ 0) (h : 9 ≤ N) :
    ∃ v : Fin N → ℝ, HasDerivAt (along d v) 0 0 ∧
      ∃ a : ℝ, a < 0 ∧ HasDerivAt (deriv (along d v)) a 0 := by
  obtain ⟨v,h0,a,ha,h2⟩ := negative_mode h
  have ht := transfer (F := along d v) (f := path v)
    (fun _ => variance_phase d hd (by omega : 0 < N) _)
    (fun t => (path_derivative ⟨2,by omega⟩ rfl v t).differentiableAt) h0 h2
  exact ⟨v,ht.1,_,mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr hg) _) ha,ht.2⟩

theorem positive_directions (hd : Fourfold d) (hg : gamma d ≠ 0) (hN : 2 ≤ N)
    (v : Fin N → ℝ) (hz : ∑ i, v i = 0) (hv : v ≠ 0) :
    HasDerivAt (perturb d (central N) v) 0 0 ∧
      ∃ a : ℝ, 0 < a ∧ HasDerivAt (deriv (perturb d (central N) v)) a 0 := by
  obtain ⟨h0,a,ha,h2⟩ := positive_variation hN v hz hv
  have ht := transfer (F := perturb d (central N) v) (f := variation (central N) v)
    (fun _ => variance_phase d hd (NeZero.pos N) _)
    (fun t => (variation_derivative (central N) v t).differentiableAt) h0 h2
  exact ⟨ht.1,_,mul_pos (pow_pos (norm_pos_iff.mpr hg) _) ha,ht.2⟩

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.at_plain
#print axioms OFDMISAC.Paper3.Wave.at_ramp
#print axioms OFDMISAC.Paper3.Wave.negative_direction
#print axioms OFDMISAC.Paper3.Wave.positive_directions
