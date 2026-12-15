import PhaseCurvature

/-! Diagonalization of the second variation in real Fourier coordinates.
The unnormalized Fourier mass is nonnegative, with total N times the
squared Euclidean norm. The zero frequency corresponds to common phase. -/
namespace OFDMISAC.Paper3.Phase
open Real Finset
noncomputable section
variable {N : ℕ} [NeZero N]

def autocorr (v : Fin N → ℝ) (d : Fin N) := ∑ j, v (d+j)*v j

def mass (v : Fin N → ℝ) (q : Fin N) :=
  ∑ d, tone q d * autocorr v d

theorem mass_sq (v : Fin N → ℝ) (q : Fin N) :
    mass v q = (∑ i, v i * tone q i)^2 + (∑ i, v i * sine q i)^2 := by
  have h : mass v q = ∑ i, ∑ j, tone q (i-j) * (v i * v j) := by
    rw [← pairs (fun i j => tone q (i-j) * (v i * v j))]
    simp only [mass,autocorr,mul_sum,add_sub_cancel_right]
  rw [h,pow_two,pow_two]
  simp only [sum_mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [tone_sub,cos_sub]
  unfold tone sine
  ring

lemma total_mass (v : Fin N → ℝ) : ∑ q, mass v q = N * ∑ i, v i ^ 2 := by
  unfold mass
  rw [sum_comm]
  simp only [← sum_mul,orth,ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  simp [autocorr,sq]

lemma zero_mass (v : Fin N → ℝ) : mass v 0 = (∑ i, v i)^2 := by
  rw [mass_sq]
  simp [tone,sine,angle]

def symbol (r q : Fin N) := T N (r+q).val + T N (r-q).val - 2*T N r.val

lemma reflect (q : Fin N) : T N (-q).val = T N q.val := by
  rw [eigen,eigen]
  have h (d : Fin N) : tone (-q) d = tone q d := by
    rw [swap,show -q = 0-q by simp,tone_sub,swap q]
    simp [tone,angle,ang]
  simp_rw [h]

lemma shifted (r d : Fin N) :
    (∑ q, (T N (r+q).val + T N (r-q).val) * tone q d) =
      2 * kernel d * tone r d := by
  have p : (∑ q, T N (r+q).val * tone q d) =
      ∑ z, T N z.val * tone (z-r) d := by
    rw [← Equiv.sum_comp (Equiv.addLeft r) (fun z => T N z.val * tone (z-r) d)]
    simp
  have m : (∑ q, T N (r-q).val * tone q d) =
      ∑ z, T N z.val * tone (z+r) d := by
    simp_rw [show ∀ q : Fin N, T N (r-q).val = T N (q-r).val by
      intro q
      rw [← reflect (q-r),neg_sub]]
    rw [← Equiv.sum_comp (Equiv.addRight r) (fun q => T N (q-r).val * tone q d)]
    simp
  simp only [add_mul,sum_add_distrib]
  rw [p,m,add_comm,← sum_add_distrib]
  simp_rw [← mul_add,shift_product]
  rw [← inversion]
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => by ring

lemma velocity_sq (v : Fin N → ℝ) (d : Fin N) :
    ∑ j, velocity v d j ^ 2 = 32 * ((∑ j, v j ^ 2) - autocorr v d) := by
  have h (j : Fin N) : velocity v d j ^ 2 =
      16 * (v (d+j)^2 + v j^2 - 2*(v (d+j)*v j)) := by unfold velocity; ring
  simp only [h,← mul_sum,sum_sub_distrib,sum_add_distrib,autocorr]
  rw [show ∑ j, v (d+j)^2 = ∑ j, v j^2 from
    Equiv.sum_comp (Equiv.addLeft d) (fun j => v j ^ 2)]
  ring

theorem curvature_spectral (r : Fin N) (v : Fin N → ℝ) :
    curvature r v = 16 * (∑ q, symbol r q * mass v q) / (N:ℝ)^2 := by
  have h : (∑ q, (T N (r+q).val + T N (r-q).val) * mass v q) =
      ∑ d, 2 * kernel d * tone r d * autocorr v d := by
    unfold mass
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,shifted]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold symbol
  simp only [sub_mul,sum_sub_distrib,← mul_sum (a := 2 * T N r.val)]
  rw [h,total_mass,eigen]
  rw [show 2 * ((∑ d, kernel d * tone r d) / N) * (N * ∑ i, v i^2) =
      2 * (∑ d, kernel d * tone r d) * ∑ i, v i^2 by field_simp]
  unfold curvature
  rw [mul_sum (a := 2),sum_mul,← sum_sub_distrib,mul_sum (a := 16)]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sum,velocity_sq]
  ring

end
end OFDMISAC.Paper3.Phase

#print axioms OFDMISAC.Paper3.Phase.mass_sq
#print axioms OFDMISAC.Paper3.Phase.total_mass
#print axioms OFDMISAC.Paper3.Phase.shifted
#print axioms OFDMISAC.Paper3.Phase.curvature_spectral
