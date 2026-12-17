import PhaseTorus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Directional derivatives of the phase sum at plain OFDM.
All paths have the form φ k = t * v k, with real v arbitrary. -/
namespace OFDMISAC.Paper3.Phase
open Real Finset
noncomputable section
variable {N : ℕ} [NeZero N]

def velocity (v : Fin N → ℝ) (d j : Fin N) := 4 * (v (d+j) - v j)
def path (v : Fin N → ℝ) (t : ℝ) := phaseSum (fun k => t * v k)
def slope (r : Fin N) (v : Fin N → ℝ) (t : ℝ) :=
  (∑ d, kernel d * ∑ j,
    -sin (t * velocity v d j - angle r d) * velocity v d j) / (N:ℝ)^2

def curvature (r : Fin N) (v : Fin N → ℝ) :=
  (∑ d, kernel d * ∑ j, -tone r d * velocity v d j ^ 2) / (N:ℝ)^2

lemma path_formula (r : Fin N) (hr : r.val = 2) (v : Fin N → ℝ) (t : ℝ) :
    path v t = (∑ d, kernel d *
      ∑ j, cos (t * velocity v d j - angle r d)) / (N:ℝ)^2 := by
  rw [path,torus_energy,energy]
  refine congrArg (fun z : ℝ => z/(N:ℝ)^2) (sum_congr rfl fun d _ => ?_)
  refine congrArg (fun z => kernel d * z) (sum_congr rfl fun j _ => ?_)
  have h (k : Fin N) : shift (fun k => t * v k) k = 4*(t*v k) - angle r k := by
    simp only [shift,angle,hr,ang,Nat.cast_ofNat]
    ring
  rw [h,h,velocity]
  rcases angle_add r d j with e|e
  · rw [e]
    congr 1
    ring
  · rw [e,show 4*(t*v (d+j)) - (angle r d+angle r j - (r.val:ℝ)*(2*π)) -
        (4*(t*v j) - angle r j) =
        t * (4 * (v (d+j)-v j)) - angle r d + (r.val:ℝ)*(2*π) by ring,
        cos_add_nat_mul_two_pi]

theorem path_derivative (r : Fin N) (hr : r.val = 2) (v : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (path v) (slope r v t) t := by
  rw [funext (path_formula r hr v)]
  unfold slope
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro d _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [id_eq,one_mul] using
    (((hasDerivAt_id t).mul_const (velocity v d j)).sub_const (angle r d)).cos

theorem stationary (hN : 3 ≤ N) (v : Fin N → ℝ) :
    HasDerivAt (path v) 0 0 := by
  let r : Fin N := ⟨2,hN⟩
  have e (d : Fin N) : ∑ j, velocity v d j = 0 := by
    simp only [velocity,← mul_sum,sum_sub_distrib]
    rw [show ∑ j, v (d+j) = ∑ j, v j from Equiv.sum_comp (Equiv.addLeft d) v]
    ring
  have h := path_derivative r rfl v 0
  simpa only [slope,zero_mul,← mul_sum,e,mul_zero,sum_const_zero,zero_div] using h

theorem path_second (r : Fin N) (hr : r.val = 2) (v : Fin N → ℝ) :
    HasDerivAt (deriv (path v)) (curvature r v) 0 := by
  rw [show deriv (path v) = slope r v from funext fun t => (path_derivative r hr v t).deriv]
  unfold slope curvature
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro d _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  have h := ((((hasDerivAt_id (0:ℝ)).mul_const (velocity v d j)).sub_const
    (angle r d)).sin.neg).mul_const (velocity v d j)
  simpa only [id_eq,one_mul,zero_mul,zero_sub,cos_neg,tone,Pi.neg_apply,neg_mul,mul_assoc,pow_two] using h

end
end OFDMISAC.Paper3.Phase

#print axioms OFDMISAC.Paper3.Phase.path_derivative
#print axioms OFDMISAC.Paper3.Phase.stationary
#print axioms OFDMISAC.Paper3.Phase.path_second
