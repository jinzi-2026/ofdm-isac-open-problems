import GuardSlope
import GuardRotation

/-! # Strict improvement over the IDFT throughout N < M < 2N-1

The support inequality for the fourth power of the norm is global.
A real rotation of rows 0 and M-N improves this affine lower bound
on the objective, so no remainder estimate is needed.
-/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

private lemma real_part (u : ℝ) (v : ℂ) : ((u:ℂ)*v).re = u*v.re := by
  simp [Complex.mul_re]

private lemma support (z w : ℂ) :
    ‖z‖^4 + 4*(z*conj z*z*conj w).re ≤ ‖z+w‖^4 := by
  have h : ‖z+w‖^2 = ‖z‖^2 + 2*(z*conj w).re + ‖w‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_assoc,real_part]
  nlinarith [sq_nonneg (‖z+w‖^2-‖z‖^2),congrArg (fun t : ℝ => t * ‖z‖^2) h,
    mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖w‖)]

private def delta (z g : Fin N) (c s : ℝ) (d : Fin M) (j : Fin N) :=
  (((c-1 : ℝ) : ℂ) * (atom d j z z + atom d j g g) +
    (s : ℂ) * (atom d j z g - atom d j g z))

private lemma inc (z g : Fin N) (c s : ℝ) :
    (∑ j : Fin N, ∑ d : Fin M, ‖plane d j‖^4) +
        4*((c-1)*(slope M z z + slope M g g) + s*(slope M z g - slope M g z)) ≤
      ∑ j, ∑ d : Fin M, ‖plane d j + delta z g c s d j‖^4 := by
  have h := sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun d _ =>
    support (plane (d : Fin M) j) (delta z g c s d j)
  have step (x a b e f : ℂ) :
      (x * conj (((c-1 : ℝ) : ℂ) * (a+b) + (s : ℂ) * (e-f))).re =
      (c-1)*((x*conj a).re + (x*conj b).re) + s*((x*conj e).re - (x*conj f).re) := by
    rw [map_add,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,mul_add,
      mul_left_comm x,mul_left_comm x (s:ℂ),Complex.add_re,real_part,
      real_part,map_add,map_sub,mul_add,mul_sub,Complex.add_re,Complex.sub_re]
  simp only [delta,step,sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  exact h

private lemma product_entry (h : N ≤ M) (d : Fin M) (j p q : Fin N) :
    rect h d p * idftMatrix N q j = (scale M * scale N) * atom d j p q := by
  have he := congrArg (conj : ℂ → ℂ) (entry j q)
  have hq : idftMatrix N q j = scale N * conj (character j q.val) := by
    simpa [Matrix.conjTranspose_apply,Complex.star_def,scale] using he
  rw [rect,entry,Fin.val_castLE,hq,atom]
  ring

private lemma at_idft (h : N ≤ M) (d : Fin M) (j : Fin N) :
    (rect h * idftMatrix N) d j = (scale M * scale N) * plane d j := by
  simp only [Matrix.mul_apply,product_entry,plane,mul_sum]

private lemma at_turn (h : N ≤ M) (z g : Fin N) (c s : ℝ) (d : Fin M) (j : Fin N) :
    (rect h * turn z g c s (idftMatrix N)) d j =
      (scale M * scale N) * (plane d j + delta z g c s d j) := by
  rw [turn_spectrum,at_idft,mul_add (rect h d z),mul_sub (rect h d g),
    mul_left_comm (rect h d z),mul_left_comm (rect h d z),mul_left_comm (rect h d g),
    mul_left_comm (rect h d g),product_entry,product_entry,product_entry,product_entry]
  unfold delta
  push_cast
  ring

theorem insufficient_guard (h : N < M) (hl : M < 2*N-1) :
    ∃ U, IsUnitaryMatrix N U ∧ objective h.le (idftMatrix N) < objective h.le U := by
  have hn : 0 < N := by omega
  let z : Fin N := ⟨0,hn⟩
  let g : Fin N := ⟨M-N,by omega⟩
  have hne : z ≠ g := by simp [z,g]; omega
  obtain ⟨ha,hb⟩ := row_asymmetry h hl z g rfl rfl
  obtain ⟨c,s,hc,hgain⟩ := ascend_circle (slope M z z+slope M g g) (slope M z g) hb
  refine ⟨turn z g c s (idftMatrix N),
    turn_unitary z g hne c s hc _ (L1_2_idft_is_unitary N hn),?_⟩
  simp only [objective,at_turn,at_idft,norm_mul,mul_pow,← mul_sum]
  have hm : 0 < M := by omega
  have hp : 0 < ‖scale M‖^4 * ‖scale N‖^4 := by
    simp only [scale,Complex.norm_real,Real.norm_eq_abs]
    positivity
  apply mul_lt_mul_of_pos_left _ hp
  have e := inc (M := M) z g c s
  rw [ha,sub_zero] at e
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by linarith : 0 <
    4*((c-1)*(slope M z z + slope M g g) + s*slope M z g))) e


end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.insufficient_guard
