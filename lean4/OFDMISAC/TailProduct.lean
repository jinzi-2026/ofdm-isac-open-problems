import TailScalar

/-! # Conditional exponential bounds via one-coordinate resampling

Each row may depend on all unselected coordinates. The penalty is
unchanged by resampling a selected coordinate.
-/
namespace OFDMISAC.Paper2.Ranging.Tail
open Finset hiding expect
open OFDMISAC.Paper1.Moments (expect)
open OFDMISAC.Paper2.Ranging.Fourth
open scoped ComplexConjugate
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

open Real

theorem product_bound (I : Finset (Fin N)) (f : Fin N → Word N A → ℝ)
    (hrow : ∀ i ∈ I, ∀ x, (∑ a, d.p a * exp (f i (Function.update x i a))) ≤ 1)
    (hfix : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → ∀ x a, f j (Function.update x i a) = f j x) :
    expect d (fun x => exp (∑ i ∈ I, f i x)) ≤ 1 := by
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty,exp_zero,constant,le_refl]
  | @insert i I hi ih =>
    apply le_trans _ (ih (fun j hj => hrow j (mem_insert_of_mem hj))
      (fun j hj k hk => hfix j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)))
    rw [resample d i]
    have step (x : Word N A) (a : A) :
        (∑ j ∈ insert i I, f j (Function.update x i a)) =
          f i (Function.update x i a) + ∑ j ∈ I, f j x := by
      rw [sum_insert hi]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      exact hfix i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (by rintro rfl; contradiction) x a
    simp only [step,exp_add,expect,mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    calc
      _ = (∑ a, d.p a * exp (f i (Function.update x i a))) *
          (wordMass d x * exp (∑ j ∈ I, f j x)) := by
        rw [sum_mul]
        exact sum_congr rfl fun a _ => by ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (word_nonneg d x) (exp_pos _).le)
        (hrow i (mem_insert_self _ _) x)

theorem conditional_bound (I : Finset (Fin N)) (g : Fin N → Word N A → A → ℝ)
    (b : Fin N → Word N A → ℝ) (V : ℝ)
    (hc : ∀ i ∈ I, ∀ x, ∑ a, d.p a * g i x a = 0)
    (hb : ∀ i ∈ I, ∀ x, 0 ≤ b i x ∧ ∀ a, |g i x a| ≤ b i x)
    (hs : ∀ x, ∑ i ∈ I, (b i x)^2 ≤ V)
    (hfix : ∀ i ∈ I, ∀ j ∈ I, ∀ x a,
      g j (Function.update x i a) = g j x ∧ b j (Function.update x i a) = b j x)
    (t : ℝ) :
    expect d (fun x => exp (t*∑ i ∈ I, g i x (x i))) ≤ exp (2*V*t^2) := by
  let f (i : Fin N) (x : Word N A) := t*g i x (x i) - 2*(|t| * b i x)^2
  have hrow (i : Fin N) (hi : i ∈ I) (x : Word N A) :
      (∑ a, d.p a * exp (f i (Function.update x i a))) ≤ 1 := by
    have c : ∑ a, d.p a * (t*g i x a) = 0 := by
      simp only [mul_left_comm (d.p _) t,← mul_sum,hc i hi,mul_zero]
    have h := bounded d _ (mul_nonneg (abs_nonneg t) (hb i hi x).1)
      (fun a => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hb i hi x).2 a) (abs_nonneg t)) c
    have e (a : A) :
        f i (Function.update x i a) = t*g i x a - 2*(|t| * b i x)^2 := by
      unfold f
      rw [(hfix i hi i hi x a).1,(hfix i hi i hi x a).2,Function.update_self]
    simp_rw [e,exp_sub,← mul_div_assoc]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    exact h
  have hf (i : Fin N) (hi : i ∈ I) (j : Fin N) (hj : j ∈ I) (hne : j ≠ i)
      (x : Word N A) (a : A) : f j (Function.update x i a) = f j x := by
    unfold f
    rw [(hfix i hi j hj x a).1,(hfix i hi j hj x a).2,Function.update_of_ne hne]
  have hp := product_bound d I f hrow hf
  calc
    _ ≤ expect d (fun x => exp (2*V*t^2) * exp (∑ i ∈ I, f i x)) := by
      apply monotone
      intro x
      rw [← exp_add,exp_le_exp]
      simp only [f,sum_sub_distrib,← mul_sum,mul_pow,sq_abs]
      linarith [mul_le_mul_of_nonneg_left (hs x) (sq_nonneg t)]
    _ ≤ _ := by
      rw [times]
      exact mul_le_of_le_one_right (exp_pos _).le hp

end
end OFDMISAC.Paper2.Ranging.Tail

#print axioms OFDMISAC.Paper2.Ranging.Tail.product_bound
#print axioms OFDMISAC.Paper2.Ranging.Tail.conditional_bound
