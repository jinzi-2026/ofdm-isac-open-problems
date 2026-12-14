import QuadraticForms

/-! # Resampling one coordinate of a finite product law -/

namespace OFDMISAC.Paper2.Ranging.Fourth
open Finset hiding expect
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Moments (expect)
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

abbrev Word (N : ℕ) (A : Type) := Fin N → A

def swap (i : Fin N) : Equiv.Perm (Word N A × A) where
  toFun u := (Function.update u.1 i u.2,u.1 i)
  invFun u := (Function.update u.1 i u.2,u.1 i)
  left_inv _ := by simp
  right_inv _ := by simp

lemma mass (i : Fin N) (x : Word N A) (a : A) :
    wordMass d (Function.update x i a) * d.p (x i) = wordMass d x * d.p a := by
  unfold wordMass
  have h : (∏ j ∈ univ.erase i, d.p (Function.update x i a j)) =
      ∏ j ∈ univ.erase i, d.p (x j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => d.p (x j)) (mem_univ i),
    h,Function.update_self]
  ring

theorem resample (i : Fin N) (f : Word N A → ℝ) :
    expect d f = ∑ a, d.p a * expect d (fun x => f (Function.update x i a)) := by
  let g : Word N A × A → ℝ := fun u => wordMass d u.1 * d.p u.2 * f u.1
  calc
    _ = ∑ u, g u := by
      rw [Fintype.sum_prod_type]
      simp only [g,← sum_mul,← mul_sum,d.sum_one,mul_one,expect]
    _ = ∑ u, g (swap i u) := (Equiv.sum_comp (swap i) g).symm
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_comm]
      simp only [g,swap,Equiv.coe_fn_mk,mass,expect,mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by ring

theorem fresh (i : Fin N) (f : Word N A → ℝ) (g : A → ℝ)
    (hf : ∀ x a, f (Function.update x i a) = f x) :
    expect d (fun x => f x * g (x i)) = expect d f * ∑ a, d.p a * g a := by
  rw [resample d i,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [hf,Function.update_self,expect,← mul_assoc,← sum_mul]
  ring

lemma monotone {f g : Word N A → ℝ} (h : ∀ x, f x ≤ g x) :
    expect d f ≤ expect d g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (word_nonneg d x)

lemma constant (N : ℕ) (r : ℝ) : expect d (fun _ : Word N A => r) = r := by
  rw [expect,← sum_mul,word_sum_one,one_mul]

lemma plus (f g : Word N A → ℝ) :
    expect d (fun x => f x + g x) = expect d f + expect d g := by
  simp [expect,mul_add,sum_add_distrib]

lemma times (r : ℝ) (f : Word N A → ℝ) :
    expect d (fun x => r * f x) = r * expect d f := by
  simp only [expect,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end OFDMISAC.Paper2.Ranging.Fourth

#print axioms OFDMISAC.Paper2.Ranging.Fourth.resample
#print axioms OFDMISAC.Paper2.Ranging.Fourth.fresh
