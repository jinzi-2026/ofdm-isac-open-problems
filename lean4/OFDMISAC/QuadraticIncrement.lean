import LinearFourth

/-! # Centering the increments of a Hermitian quadratic form

The new row contributes a centered diagonal and twice the real part
of its interaction with the previously exposed coordinates.
-/
namespace OFDMISAC.Paper2.Ranging.Fourth
open Finset hiding expect
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Moments (expect)
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

variable (M : Matrix (Fin N) (Fin N) ℂ)

def entry (i j : Fin N) (a b : A) :=
  (M i j * (d.sym b * conj (d.sym a))).re

def row (i : Fin N) (s : Finset (Fin N)) (a : A) :=
  linear (fun j => entry d M i j a) s

def part (i : Fin N) (s : Finset (Fin N)) (a : A) (x : Word N A) :=
  (M i i).re * (‖d.sym a‖^2 - 1) + 2 * row d M i s a x

def inc (i : Fin N) (s : Finset (Fin N)) (x : Word N A) :=
  part d M i s (x i) x

lemma entry_diag (i : Fin N) (a : A) :
    entry d M i i a a = (M i i).re * ‖d.sym a‖^2 := by
  rw [entry,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

lemma entry_swap (hm : Mᴴ = M) (i j : Fin N) (a b : A) :
    entry d M i j a b = entry d M j i b a := by
  have h : conj (M j i) = M i j := congrArg (fun B : Matrix (Fin N) (Fin N) ℂ => B i j) hm
  unfold entry
  conv_rhs => rw [← Complex.conj_re,map_mul,map_mul,h,starRingEnd_self_apply,mul_comm (conj _)]

lemma entry_mean (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0) (i j : Fin N) (a : A) :
    ∑ b, d.p b * entry d M i j a b = 0 := by
  have h := congrArg (fun z : ℂ => (M i j * (z * conj (d.sym a))).re) h0
  simp only [zero_mul,mul_zero,Complex.zero_re,sum_mul,mul_sum,Complex.re_sum] at h
  rw [← h]
  refine sum_congr rfl fun b _ => ?_
  simp [entry,Complex.mul_re,Complex.mul_im]
  ring

lemma part_update {i : Fin N} {s : Finset (Fin N)} (hi : i ∉ s)
    (x : Word N A) (a : A) :
    inc d M i s (Function.update x i a) = part d M i s a x := by
  have h : row d M i s a (Function.update x i a) = row d M i s a x := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
  simp only [inc,Function.update_self,part,h]

lemma part_mean (hm : Mᴴ = M) (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1) (i : Fin N) (s : Finset (Fin N)) (x : Word N A) :
    ∑ a, d.p a * part d M i s a x = 0 := by
  have h : ∑ a, d.p a * row d M i s a x = 0 := by
    simp only [row,linear,mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => by
      simp_rw [entry_swap d M hm i j]
      exact entry_mean d M h0 j i (x j)
  have z : ∑ a, d.p a * (‖d.sym a‖^2 - 1) = 0 := by
    simp [mul_sub,sum_sub_distrib,h2,d.sum_one]
  simp only [part,mul_add,sum_add_distrib,mul_left_comm (d.p _),← mul_sum,z,h,mul_zero,zero_add]

theorem orthogonal (hm : Mᴴ = M) (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1) {i : Fin N} {s : Finset (Fin N)} (hi : i ∉ s)
    (u : Word N A → ℝ) (hu : ∀ x a, u (Function.update x i a) = u x) :
    expect d (fun x => u x * inc d M i s x) = 0 := by
  rw [resample d i]
  simp only [expect,hu,part_update d M hi,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  simp only [mul_left_comm (d.p _),← mul_sum,part_mean d M hm h0 h2,mul_zero]

end
end OFDMISAC.Paper2.Ranging.Fourth

#print axioms OFDMISAC.Paper2.Ranging.Fourth.orthogonal
