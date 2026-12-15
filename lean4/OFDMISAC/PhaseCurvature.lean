import PhaseTangent

/-! Paper 3. The sum of the curvatures of the cosine and sine paths
in a Fourier mode is determined by the same discrete spectrum.
A negative sum gives an actual real direction with negative curvature. -/
namespace OFDMISAC.Paper3.Phase
open Real Finset
noncomputable section
variable {N : ℕ} [NeZero N]

def sine (q i : Fin N) := sin (angle q i)

omit [NeZero N] in
lemma swap (r d : Fin N) : tone r d = tone d r := by
  unfold tone angle ang
  congr 1
  ring

lemma chord (q d j : Fin N) :
    velocity (tone q) d j ^ 2 + velocity (sine q) d j ^ 2 =
      32 * (1 - tone q d) := by
  have h : tone q d = cos (angle q (d+j) - angle q j) := by
    rw [← tone_sub,add_sub_cancel_right]
  rw [h,cos_sub]
  unfold velocity tone sine
  linear_combination 16 * sin_sq_add_cos_sq (angle q (d+j)) +
    16 * sin_sq_add_cos_sq (angle q j)

lemma shift_product (r q d : Fin N) :
    tone (r+q) d + tone (r-q) d = 2 * (tone r d * tone q d) := by
  rw [swap (r+q),swap (r-q),tone_add,tone_sub,cos_add,cos_sub,swap r,swap q]
  unfold tone
  ring

theorem curvature_pair (r q : Fin N) :
    curvature r (tone q) + curvature r (sine q) =
      16 * (T N (r+q).val + T N (r-q).val - 2*T N r.val) := by
  have step (d : Fin N) :
      kernel d * (∑ j, -tone r d * velocity (tone q) d j ^ 2) +
      kernel d * (∑ j, -tone r d * velocity (sine q) d j ^ 2) =
      16*N * (kernel d*tone (r+q) d + kernel d*tone (r-q) d -
        2 * (kernel d*tone r d)) := by
    rw [← mul_add,← sum_add_distrib]
    simp_rw [← mul_add (-tone r d),chord]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_add (kernel d),shift_product]
    ring
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [curvature,curvature,← add_div,← sum_add_distrib,
    sum_congr rfl (fun d _ => step d),← mul_sum,sum_sub_distrib,sum_add_distrib,← mul_sum,
    eigen,eigen,eigen]
  field_simp

theorem negative_mode (h : 9 ≤ N) :
    ∃ v : Fin N → ℝ, HasDerivAt (path v) 0 0 ∧
      ∃ a : ℝ, a < 0 ∧ HasDerivAt (deriv (path v)) a 0 := by
  let r : Fin N := ⟨2,by omega⟩
  let q : Fin N := ⟨3,by omega⟩
  let u : Fin N := ⟨1,by omega⟩
  have a : (r+q).val = 5 := by
    rw [Fin.val_add_eq_ite]
    simp [r,q,show ¬ N ≤ 2+3 by omega]
  have e : q = r+u := by
    apply Fin.ext
    rw [Fin.val_add_eq_ite]
    simp [q,r,u,show ¬ N ≤ 2+1 by omega]
  have hu : u ≠ 0 := fun hu => by
    have hx := congrArg Fin.val hu
    simp [u] at hx
  have b : (r-q).val = N-1 := by
    rw [e,show r-(r+u) = -u by abel]
    simp [Fin.val_neg,hu,show u.val = 1 from rfl]
  have hc := curvature_pair r q
  rw [a,b,show r.val = 2 from rfl] at hc
  have neg : curvature r (tone q) < 0 ∨ curvature r (sine q) < 0 := by
    by_contra! bad
    linarith [(mode_three h).2,bad.1,bad.2]
  rcases neg with he|he
  · exact ⟨_,stationary (by omega) _,_,he,path_second r rfl _⟩
  · exact ⟨_,stationary (by omega) _,_,he,path_second r rfl _⟩

end
end OFDMISAC.Paper3.Phase

#print axioms OFDMISAC.Paper3.Phase.curvature_pair
#print axioms OFDMISAC.Paper3.Phase.negative_mode
