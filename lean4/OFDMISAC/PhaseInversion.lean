import PhaseGap

/-! # Real Fourier inversion of the fourth-power kernel on Fin N

The zero diagonal uses Lean's convention for division by zero. The
nonzero entries agree with the ordinary reciprocal fourth powers.
-/
namespace OFDMISAC.Paper3.Phase
open Real Finset
noncomputable section
variable {N : ℕ} [NeZero N]

def angle (r d : Fin N) : ℝ := 2 * (r.val:ℝ) * ang N d.val
def tone (r d : Fin N) : ℝ := cos (angle r d)
def kernel (d : Fin N) : ℝ := 1 / sin (ang N d.val)^4

theorem angle_add (r i j : Fin N) :
    angle r (i+j) = angle r i + angle r j ∨
    angle r (i+j) = angle r i + angle r j - (r.val:ℝ)*(2*π) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold angle ang
  rw [Fin.val_add_eq_ite]
  split
  · rename_i h
    right
    rw [Nat.cast_sub h,Nat.cast_add]
    field_simp
  · left
    rw [Nat.cast_add]
    ring

theorem tone_add (r i j : Fin N) :
    tone r (i+j) = cos (angle r i + angle r j) := by
  unfold tone
  rcases angle_add r i j with e|e
  · rw [e]
  · rw [e,cos_sub_nat_mul_two_pi]

theorem tone_sub (r i j : Fin N) :
    tone r (i-j) = cos (angle r i - angle r j) := by
  have h := angle_add r (i-j) j
  rw [sub_add_cancel] at h
  unfold tone
  rcases h with e|e
  · rw [e,add_sub_cancel_right]
  · rw [e,sub_right_comm,add_sub_cancel_right,cos_sub_nat_mul_two_pi]

theorem orth (i : Fin N) :
    ∑ r, tone r i = if i = 0 then (N:ℝ) else 0 := by
  split
  · rename_i e
    simp [e,tone,angle,ang]
  · rename_i e
    have hi : 0 < i.val := Nat.pos_of_ne_zero (fun h => e (Fin.ext h))
    change ∑ r : Fin N, wave N i.val r.val = 0
    rw [Fin.sum_univ_eq_sum_range]
    exact sum_wave _ hi i.isLt

theorem product (i j : Fin N) :
    2 * ∑ r, tone r i * tone r j =
      (if i = j then (N:ℝ) else 0) + (if i = -j then (N:ℝ) else 0) := by
  have h (r : Fin N) :
      2 * (tone r i * tone r j) = tone r (i-j) + tone r (i+j) := by
    rw [tone_sub,tone_add,cos_sub,cos_add]
    unfold tone
    ring
  simp_rw [mul_sum,h,sum_add_distrib,orth,sub_eq_zero,eq_neg_iff_add_eq_zero]

theorem kernel_even (d : Fin N) : kernel (-d) = kernel d := by
  by_cases e : d = 0
  · simp [e]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have he : (-d).val = N - d.val := by
    simp [Fin.val_neg,e]
  have h : ang N (-d).val = π - ang N d.val := by
    unfold ang
    rw [he,Nat.cast_sub d.isLt.le]
    field_simp
  rw [kernel,kernel,h,sin_pi_sub]

theorem eigen (r : Fin N) :
    T N r.val = (∑ d, kernel d * tone r d) / N := by
  have e : spec 4 N r.val = T N r.val := by
    have aux (d : ℕ) : wave N d r.val = cos (2*π*r.val*d/N) := by
      unfold wave ang
      congr 1
      ring
    rw [← csc_four (NeZero.pos N) _ r.isLt.le,spec,
      sum_erase_eq_sub (mem_range.mpr (NeZero.pos N))]
    simp [aux,ang]
  rw [← e,spec,← Fin.sum_univ_eq_sum_range]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change _ / _ = (1 / _) * wave N i.val r.val
  ring

theorem inversion (i : Fin N) : ∑ r, T N r.val * tone r i = kernel i := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e : (2*N:ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ e
  calc
    _ = ∑ r, ∑ d, kernel d * (2 * (tone r i * tone r d)) := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [eigen,div_mul_eq_mul_div,← mul_div_assoc]
      simp only [sum_mul,mul_sum,div_eq_mul_inv]
      refine sum_congr rfl fun d _ => ?_
      field_simp
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum,product,mul_add,mul_ite,mul_zero,sum_add_distrib,
        show ∀ d : Fin N, i = -d ↔ -i = d from fun d => by rw [← neg_inj,neg_neg],
        sum_ite_eq,mem_univ,↓reduceIte,kernel_even]
      ring

end
end OFDMISAC.Paper3.Phase

#print axioms OFDMISAC.Paper3.Phase.orth
#print axioms OFDMISAC.Paper3.Phase.eigen
#print axioms OFDMISAC.Paper3.Phase.inversion
