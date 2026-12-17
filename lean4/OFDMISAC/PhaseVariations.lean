import PhaseCurvature

/-! Directional derivatives on a general ramp of the phase torus.
We use the path φ - t v so the first derivative agrees with slope.
The curvature is independent of the sign convention. -/
namespace OFDMISAC.Paper3.Phase
open Real Finset
noncomputable section
variable {N : ℕ} [NeZero N]

def variation (r : Fin N) (v : Fin N → ℝ) (t : ℝ) :=
  phaseSum (fun k => linearPhase r.val k - t*v k)

lemma variation_formula (r : Fin N) (v : Fin N → ℝ) (t : ℝ) :
    variation r v t = (∑ d, kernel d *
      ∑ j, cos (t * velocity v d j - angle r d)) / (N:ℝ)^2 := by
  rw [variation,torus_energy,energy]
  refine congrArg (fun z : ℝ => z/(N:ℝ)^2) (sum_congr rfl fun d _ => ?_)
  refine congrArg (fun z => kernel d * z) (sum_congr rfl fun j _ => ?_)
  have h (k : Fin N) : shift (fun k => linearPhase r.val k - t*v k) k =
      -(4*(t*v k) - angle r k) := by
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    unfold shift linearPhase angle ang
    field_simp
    ring
  rw [h,h,velocity,neg_sub_neg,← cos_neg,neg_sub]
  rcases angle_add r d j with e|e
  · rw [e]
    congr 1
    ring
  · rw [e,show 4*(t*v (d+j)) - (angle r d+angle r j - (r.val:ℝ)*(2*π)) -
        (4*(t*v j) - angle r j) =
        t * (4 * (v (d+j)-v j)) - angle r d + (r.val:ℝ)*(2*π) by ring,
        cos_add_nat_mul_two_pi]

theorem variation_derivative (r : Fin N) (v : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (variation r v) (slope r v t) t := by
  rw [funext (variation_formula r v)]
  unfold slope
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro d _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [id_eq,one_mul] using
    (((hasDerivAt_id t).mul_const (velocity v d j)).sub_const (angle r d)).cos

theorem ramp_stationary (r : Fin N) (v : Fin N → ℝ) :
    HasDerivAt (variation r v) 0 0 := by
  have e (d : Fin N) : ∑ j, velocity v d j = 0 := by
    simp only [velocity,← mul_sum,sum_sub_distrib]
    rw [show ∑ j, v (d+j) = ∑ j, v j from Equiv.sum_comp (Equiv.addLeft d) v]
    ring
  have h := variation_derivative r v 0
  simpa only [slope,zero_mul,← mul_sum,e,mul_zero,sum_const_zero,zero_div] using h

theorem ramp_second (r : Fin N) (v : Fin N → ℝ) :
    HasDerivAt (deriv (variation r v)) (curvature r v) 0 := by
  rw [show deriv (variation r v) = slope r v from funext fun t => (variation_derivative r v t).deriv]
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

#print axioms OFDMISAC.Paper3.Phase.ramp_stationary
#print axioms OFDMISAC.Paper3.Phase.ramp_second
