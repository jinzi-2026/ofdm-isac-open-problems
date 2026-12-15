import PhaseInversion

/-! # A global bound for arbitrary phases, via nonnegative Fourier weights -/

namespace OFDMISAC.Paper3.Phase
open Real Finset
noncomputable section
variable {N : ℕ} [NeZero N]

def correlation (ψ : Fin N → ℝ) (d : Fin N) :=
  ∑ j, cos (ψ (d+j) - ψ j)

def weight (ψ : Fin N → ℝ) (r : Fin N) :=
  ∑ d, tone r d * correlation ψ d

def energy (ψ : Fin N → ℝ) :=
  (∑ d, kernel d * correlation ψ d)/(N:ℝ)^2

theorem pairs (f : Fin N → Fin N → ℝ) :
    (∑ d, ∑ j, f (d+j) j) = ∑ i, ∑ j, f i j := by
  rw [sum_comm, sum_comm (f := f)]
  exact sum_congr rfl fun j _ => Equiv.sum_comp (Equiv.addRight j) (fun i => f i j)

omit [NeZero N] in
theorem psd (u : Fin N → ℝ) : 0 ≤ ∑ i, ∑ j, cos (u i - u j) := by
  simp only [cos_sub,sum_add_distrib,← mul_sum,← sum_mul]
  nlinarith [sq_nonneg (∑ i, cos (u i)),sq_nonneg (∑ i, sin (u i))]

theorem weight_nonneg (ψ : Fin N → ℝ) (r : Fin N) : 0 ≤ weight ψ r := by
  have h : weight ψ r =
      ∑ i, ∑ j, tone r (i-j) * cos (ψ i - ψ j) := by
    rw [← pairs (fun i j => tone r (i-j) * cos (ψ i - ψ j))]
    simp only [weight,correlation,add_sub_cancel_right,mul_sum]
  let u (i : Fin N) := ψ i + angle r i
  let v (i : Fin N) := ψ i - angle r i
  have step (i j : Fin N) : 2 * (tone r (i-j) * cos (ψ i - ψ j)) =
      cos (u i - u j) + cos (v i - v j) := by
    rw [tone_sub,show u i - u j = (ψ i - ψ j) + (angle r i - angle r j) by unfold u; ring,
      show v i - v j = (ψ i - ψ j) - (angle r i - angle r j) by unfold v; ring,
      cos_add,cos_sub (ψ i - ψ j)]
    ring
  have eq : 2 * weight ψ r = (∑ i, ∑ j, cos (u i-u j)) + ∑ i, ∑ j, cos (v i-v j) := by
    rw [h]
    simp_rw [mul_sum,step,sum_add_distrib]
  linarith [psd u,psd v]

theorem weights (ψ : Fin N → ℝ) : ∑ r, weight ψ r = (N:ℝ)^2 := by
  unfold weight
  rw [sum_comm]
  simp only [← sum_mul,orth,ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  simp [correlation,sq]

theorem spectral (ψ : Fin N → ℝ) :
    energy ψ = (∑ r : Fin N, T N r.val * weight ψ r)/(N:ℝ)^2 := by
  unfold energy weight
  congr 1
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm (f := fun r d : Fin N => T N r.val * tone r d * correlation ψ d)]
  simp only [← sum_mul,inversion]

theorem energy_min (ψ : Fin N → ℝ) : T N (N/2) ≤ energy ψ := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [spectral,le_div_iff₀ (by positivity),← weights ψ,mul_sum]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
    (minimum (NeZero.pos N) r.val r.isLt.le) (weight_nonneg ψ r)

theorem ramp (r : Fin N) : energy (angle r) = T N r.val := by
  have h (d : Fin N) : correlation (angle r) d = N * tone r d := by
    have e (j : Fin N) : cos (angle r (d+j) - angle r j) = tone r d := by
      rw [← tone_sub,add_sub_cancel_right]
    simp [correlation,e]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [energy,eigen]
  simp_rw [h,mul_left_comm (kernel _) (N:ℝ),← mul_sum]
  field_simp

end
end OFDMISAC.Paper3.Phase

#print axioms OFDMISAC.Paper3.Phase.weight_nonneg
#print axioms OFDMISAC.Paper3.Phase.weights
#print axioms OFDMISAC.Paper3.Phase.spectral
#print axioms OFDMISAC.Paper3.Phase.energy_min
#print axioms OFDMISAC.Paper3.Phase.ramp
