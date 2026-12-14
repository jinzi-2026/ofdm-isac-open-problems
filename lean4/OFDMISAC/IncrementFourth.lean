import QuadraticIncrement

/-! # Fourth moment of one row increment -/
namespace OFDMISAC.Paper2.Ranging.Fourth
open Finset hiding expect
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Moments (expect)
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

variable (M : Matrix (Fin N) (Fin N) ℂ)

variable {R : ℝ}

def size (i : Fin N) (s : Finset (Fin N)) :=
  ‖M i i‖^2 + 2 * ∑ j ∈ s, ‖M i j‖^2

lemma size_nonneg (i : Fin N) (s : Finset (Fin N)) : 0 ≤ size M i s := by
  unfold size
  positivity

lemma radius (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1) (hr : ∀ a, ‖d.sym a‖ ≤ R) :
    1 ≤ R^2 := by
  have e : ∑ a, d.p a * ‖d.sym a‖^2 ≤ ∑ a, d.p a * R^2 :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hr a) 2) (d.nonneg a)
  rwa [h2,← sum_mul,d.sum_one,one_mul] at e

lemma entry_bound (hr : ∀ a, ‖d.sym a‖ ≤ R) (i j : Fin N) (a b : A) :
    entry d M i j a b ^ 2 ≤ ‖M i j‖^2 * R^4 := by
  have h : |entry d M i j a b| ≤ ‖M i j‖ * R^2 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_mul,Complex.norm_conj,pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hr b) (hr a) (norm_nonneg _) ((norm_nonneg _).trans (hr b))) (norm_nonneg _)
  have k := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs,mul_pow,← pow_mul] at k

lemma fourth_add (a b : ℝ) : (a+2*b)^4 ≤ 8*(a^4 + 16*b^4) := by
  have h : (a+2*b)^2 ≤ 2*(a^2 + 4*b^2) := by linarith [sq_nonneg (a-2*b)]
  have e := pow_le_pow_left₀ (sq_nonneg _) h 2
  linarith [sq_nonneg (a^2-4*b^2)]

lemma diagonal_bound (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1) (hr : ∀ a, ‖d.sym a‖ ≤ R)
    (i : Fin N) (a : A) :
    ((M i i).re * (‖d.sym a‖^2 - 1))^4 ≤ ‖M i i‖^4 * R^8 := by
  have h : |‖d.sym a‖^2 - 1| ≤ R^2 := by
    rw [abs_le]
    constructor
    · linarith [radius d h2 hr,sq_nonneg ‖d.sym a‖]
    · linarith [pow_le_pow_left₀ (norm_nonneg _) (hr a) 2]
  have e := mul_le_mul (Complex.abs_re_le_norm (M i i)) h (abs_nonneg _) (norm_nonneg _)
  rw [← abs_mul] at e
  have k := pow_le_pow_left₀ (abs_nonneg _) e 4
  rwa [Even.pow_abs (by decide : Even 4),mul_pow ‖M i i‖,← pow_mul] at k

set_option maxHeartbeats 600000 in
theorem inc_bound (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1) (hr : ∀ a, ‖d.sym a‖ ≤ R)
    {i : Fin N} {s : Finset (Fin N)} (hi : i ∉ s) :
    expect d (fun x => inc d M i s x ^ 4) ≤ (96 * R^8) * (size M i s)^2 := by
  rw [resample d i]
  simp only [part_update d M hi]
  let B := 96 * R^8 * size M i s ^ 2
  have hb (a : A) : expect d (fun x => part d M i s a x ^ 4) ≤ B := by
    let u := (M i i).re * (‖d.sym a‖^2 - 1)
    let v := row d M i s a
    let t := ∑ j ∈ s, ‖M i j‖^2
    have ht : 0 ≤ t := sum_nonneg fun j _ => sq_nonneg _
    have e : expect d (fun x => v x^4) ≤ 3 * (t * R^4)^2 := by
      unfold t
      rw [sum_mul]
      exact (linear_bound d (fun j => entry d M i j a) (fun j => ‖M i j‖^2 * R^4)
        (fun j => entry_mean d M h0 i j a) (fun j b => entry_bound d M hr i j a b) s).2.2
    have g := monotone d (f:=fun x => (u+2*v x)^4) (g:=fun x => 8*(u^4 + 16*v x^4))
      (fun x => fourth_add u (v x))
    rw [times,plus,constant,times] at g
    have hd : u^4 ≤ ‖M i i‖^4 * R^8 := diagonal_bound d M h2 hr i a
    change expect d (fun x => (u+2*v x)^4) ≤ 96*R^8*(‖M i i‖^2 + 2*t)^2
    linarith [show 0 ≤ R^8 * ‖M i i‖^2 * t by positivity,
      show 0 ≤ R^8 * ‖M i i‖^4 by positivity]
  calc
    _ ≤ ∑ a, d.p a * B := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hb a) (d.nonneg a)
    _ = _ := by rw [← sum_mul,d.sum_one,one_mul]

end
end OFDMISAC.Paper2.Ranging.Fourth

#print axioms OFDMISAC.Paper2.Ranging.Fourth.inc_bound
