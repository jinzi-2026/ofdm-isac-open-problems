import Resample
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Two-coordinate resampling and centered symbol powers (Paper 2, F6 L4) -/

namespace OFDMISAC.Paper2.Ranging.Exchange
open Finset hiding expect
open OFDMISAC.Paper1.Moments (expect kurtosis)
open OFDMISAC.Paper2.Ranging.Fourth
open scoped RealInnerProductSpace
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

def ξ (a : A) : ℝ := ‖d.sym a‖^2 - 1
def V : ℝ := ∑ a, d.p a * (ξ d a)^2
def fourth : ℝ := ∑ a, d.p a * (ξ d a)^4
def pair (g : A → A → ℝ) := ∑ a, d.p a * ∑ b, d.p b * g a b

theorem centered (hd : Admissible d) : ∑ a, d.p a * ξ d a = 0 := by
  simp only [ξ,mul_sub,mul_one,sum_sub_distrib,hd.power,d.sum_one,sub_self]

theorem variance (hd : Admissible d) : V d = kurtosis d - 1 := by
  have step (a : A) : d.p a * (ξ d a)^2 =
      d.p a * ‖d.sym a‖^4 - 2*(d.p a * ‖d.sym a‖^2) + d.p a := by
    unfold ξ
    ring
  simp only [V,step,sum_add_distrib,sum_sub_distrib,← mul_sum,kurtosis,hd.power,d.sum_one]
  ring

theorem V_nonneg : 0 ≤ V d :=
  sum_nonneg fun _ _ => mul_nonneg (d.nonneg _) (sq_nonneg _)

theorem fresh₂ {i j : Fin N} (hne : i ≠ j) (f : Word N A → ℝ) (g : A → A → ℝ)
    (hi : ∀ x a, f (Function.update x i a) = f x)
    (hj : ∀ x a, f (Function.update x j a) = f x) :
    expect d (fun x => f x * g (x i) (x j)) = expect d f * pair d g := by
  rw [resample d i,pair,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [hi,Function.update_self,Function.update_of_ne hne.symm]
  rw [fresh d j f (g a) hj]
  ring

def exchange (i j : Fin N) : Equiv.Perm (Word N A) where
  toFun x k := x (Equiv.swap i j k)
  invFun x k := x (Equiv.swap i j k)
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp

theorem invariant (i j : Fin N) (f : Word N A → ℝ) :
    expect d f = expect d (fun x => f (exchange i j x)) := by
  unfold expect
  conv_lhs => rw [← Equiv.sum_comp (exchange i j) (fun x => wordMass d x * f x)]
  refine sum_congr rfl fun x _ => ?_
  rw [show wordMass d (exchange i j x) = wordMass d x from
    Equiv.prod_comp (Equiv.swap i j) (fun k => d.p (x k))]

theorem abs_expect (f : Word N A → ℝ) :
    |expect d f| ≤ expect d (fun x => |f x|) := by
  unfold expect
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [abs_mul,abs_of_nonneg (word_nonneg d x)]

theorem diff (f g : Word N A → ℝ) :
    expect d f - expect d g = expect d (fun x => f x - g x) := by
  simp [expect,mul_sub,sum_sub_distrib]

end
end OFDMISAC.Paper2.Ranging.Exchange

#print axioms OFDMISAC.Paper2.Ranging.Exchange.variance
#print axioms OFDMISAC.Paper2.Ranging.Exchange.fresh₂
#print axioms OFDMISAC.Paper2.Ranging.Exchange.invariant
#print axioms OFDMISAC.Paper2.Ranging.Exchange.abs_expect
