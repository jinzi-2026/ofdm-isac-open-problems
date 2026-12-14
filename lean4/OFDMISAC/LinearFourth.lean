import Resample

/-! # Fourth moment of a sum of independent, real, centered coordinates -/

namespace OFDMISAC.Paper2.Ranging.Fourth
open Finset hiding expect
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Moments (expect)
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

def linear (g : Fin N → A → ℝ) (s : Finset (Fin N)) (x : Word N A) :=
  ∑ i ∈ s, g i (x i)

set_option maxHeartbeats 600000 in
theorem linear_bound (g : Fin N → A → ℝ) (b : Fin N → ℝ)
    (hg : ∀ i, ∑ a, d.p a * g i a = 0)
    (hb : ∀ i a, g i a ^ 2 ≤ b i) (s : Finset (Fin N)) :
    expect d (linear g s) = 0 ∧
    expect d (fun x => linear g s x ^ 2) ≤ ∑ i ∈ s, b i ∧
    expect d (fun x => linear g s x ^ 4) ≤ 3 * (∑ i ∈ s, b i)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [linear,expect]
  | @insert i s hi ih =>
    let u := linear g s
    let v := fun x : Word N A => g i (x i)
    have hu (x : Word N A) (a : A) : u (Function.update x i a) = u x := by
      unfold u linear
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    have he : linear g (insert i s) = fun x => u x + v x := by
      funext x
      simp [u,v,linear,hi,add_comm]
    have hv : expect d v = 0 := by
      simpa only [v,one_mul,hg,mul_zero] using fresh d i (fun _ => 1) (g i) (by simp)
    have h11 : expect d (fun x => u x * v x) = 0 := by
      rw [show expect d (fun x => u x * v x) = _ from fresh d i u (g i) hu,hg,mul_zero]
    have h31 : expect d (fun x => u x^3 * v x) = 0 := by
      have e := fresh d i (fun x => u x^3) (g i) (by simp [hu])
      rw [hg,mul_zero] at e
      exact e
    have h13 : expect d (fun x => u x * v x^3) = 0 := by
      have e := fresh d i u (fun a => g i a ^ 3) hu
      rw [show expect d u = 0 from ih.1,zero_mul] at e
      exact e
    have hn : 0 ≤ b i := by
      have ht : (∑ a, d.p a * (g i a)^2) ≤ ∑ a, d.p a * b i :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hb i a) (d.nonneg a)
      rw [← sum_mul,d.sum_one,one_mul] at ht
      exact le_trans (sum_nonneg fun a _ => mul_nonneg (d.nonneg a) (sq_nonneg _)) ht
    have hv2 (x : Word N A) : v x ^ 2 ≤ b i := hb i (x i)
    rw [he,sum_insert hi]
    obtain ⟨h0,h2,h4⟩ := ih
    change expect d u = 0 at h0
    change expect d (fun x => u x^2) ≤ _ at h2
    change expect d (fun x => u x^4) ≤ _ at h4
    refine ⟨by rw [plus,hv,h0,add_zero],?_,?_⟩
    · have e := monotone d (f:=fun x => (u x + v x)^2)
        (g:=fun x => u x^2 + 2*(u x * v x) + b i) (fun x => by linarith [hv2 x])
      rw [plus,plus,times,h11,constant] at e
      linarith
    · have e := monotone d (f:=fun x => (u x + v x)^4)
        (g:=fun x => u x^4 + 4*(u x^3 * v x) + (6*b i)*u x^2 +
          4*(u x * v x^3) + b i ^ 2) (fun x => by
          have h := mul_le_mul_of_nonneg_left (hv2 x) (sq_nonneg (u x))
          have h' := pow_le_pow_left₀ (sq_nonneg _) (hv2 x) 2
          linarith)
      rw [plus,plus,plus,plus,times,times,times,h31,h13,constant] at e
      linarith [mul_le_mul_of_nonneg_left h2 hn,sq_nonneg (b i)]

end
end OFDMISAC.Paper2.Ranging.Fourth

#print axioms OFDMISAC.Paper2.Ranging.Fourth.linear_bound
