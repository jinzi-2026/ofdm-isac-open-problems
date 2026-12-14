import PrincipalFourth

/-! # Centered quadratic forms in the fourth-moment lemma

The induction gives 1536 R^8 in place of the manuscript's coefficient,
which is at least 1696 R^8. No phase symmetry or zero pseudo-covariance
is needed. The squared Frobenius norm is called frob in QuadraticForms.
-/
namespace OFDMISAC.Paper2.Ranging.Fourth
open Finset hiding expect
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Moments (expect)
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

variable (M : Matrix (Fin N) (Fin N) ℂ)

open OFDMISAC.Paper1.Ambiguity (quad frob)
open OFDMISAC.Paper1.Moments (kurtosis)

def form (x : Word N A) := quad M (fun i => d.sym (x i))
def value (x : Word N A) := (form d M x).re
def centered (x : Word N A) := value d M x - expect d (value d M)
def coefficient (R : ℝ) :=
  8 * max (∑ a, d.p a * (‖d.sym a‖^2 - 1)^4) (max (3*(kurtosis d - 1)^2) (212*R^8))

theorem form_real (hm : Mᴴ = M) (x : Word N A) :
    form d M x = (value d M x : ℂ) := by
  have h : conj (form d M x) = form d M x := by
    unfold form quad
    simp only [map_sum,map_mul,starRingEnd_self_apply]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have e : conj (M i j) = M j i :=
      congrArg (fun B : Matrix (Fin N) (Fin N) ℂ => B j i) hm
    rw [e,mul_comm (conj _)]
  have e := congrArg Complex.im h
  rw [Complex.conj_im] at e
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    linarith

lemma block_full (x : Word N A) :
    blockSum d M univ x = value d M x - ∑ i, (M i i).re := by
  simp only [blockSum,value,form,quad,entry,Complex.re_sum]
  rw [sum_comm]

variable {R : ℝ}

theorem trace_mean (hm : Mᴴ = M) (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1) (hr : ∀ a, ‖d.sym a‖ ≤ R) :
    expect d (value d M) = ∑ i, (M i i).re := by
  have h := (block_bound d M hm h0 h2 hr univ).1
  have e : value d M = fun x => blockSum d M univ x + ∑ i, (M i i).re := by
    funext x
    rw [block_full,sub_add_cancel]
  rw [e,plus,constant,h,zero_add]

theorem fourth_moment (hm : Mᴴ = M) (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1) (hr : ∀ a, ‖d.sym a‖ ≤ R) :
    expect d (fun x => centered d M x ^ 4) ≤ 1536 * R^8 * frob M ^ 2 := by
  have e : centered d M = blockSum d M univ := by
    funext x
    rw [centered,trace_mean d M hm h0 h2 hr,block_full]
  rw [e,show (1536:ℝ)*R^8 = 16*(96*R^8) by ring]
  exact (block_bound d M hm h0 h2 hr univ).2

lemma coefficient_lower (R : ℝ) : 1536*R^8 ≤ coefficient d R := by
  have h : 1536*R^8 ≤ 8*(212*R^8) := by linarith [show 0 ≤ R^8 by positivity]
  exact h.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans
    (le_max_right _ _)) (by norm_num))

theorem qf4 (hm : Mᴴ = M) (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1) (hr : ∀ a, ‖d.sym a‖ ≤ R) :
    expect d (fun x => centered d M x ^ 4) ≤ coefficient d R * frob M ^ 2 :=
  (fourth_moment d M hm h0 h2 hr).trans
    (mul_le_mul_of_nonneg_right (coefficient_lower d R) (sq_nonneg _))

end
end OFDMISAC.Paper2.Ranging.Fourth

#print axioms OFDMISAC.Paper2.Ranging.Fourth.form_real
#print axioms OFDMISAC.Paper2.Ranging.Fourth.trace_mean
#print axioms OFDMISAC.Paper2.Ranging.Fourth.fourth_moment
#print axioms OFDMISAC.Paper2.Ranging.Fourth.qf4
