import QuadraticFourth

/-! # Frobenius fourth moments for families driven by one common word -/
namespace OFDMISAC.Paper2.Ranging.Fourth
open Finset hiding expect
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Moments (expect)
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

open OFDMISAC.Paper1.Ambiguity (frob)
variable {J : Type} [Fintype J] {R : ℝ}

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
def energy4 (z : J → Word N A → ℝ) (x : Word N A) := (∑ j, (z j x)^2)^2

lemma coefficient_pos (R : ℝ) : 0 ≤ coefficient d R :=
  (show 0 ≤ 1536*R^8 by positivity).trans (coefficient_lower d R)

lemma pair (M T : Mat N) (hm : Mᴴ = M) (ht : Tᴴ = T)
    (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0) (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1)
    (hr : ∀ a, ‖d.sym a‖ ≤ R) :
    expect d (fun x => (centered d M x)^2 * (centered d T x)^2) ≤
    coefficient d R * (frob M * frob T) := by
  have hc := coefficient_pos d R
  have e := cauchy d (centered d M) (centered d T)
  have hn : 0 ≤ expect d (fun x => centered d T x ^ 4) :=
    sum_nonneg fun x _ => mul_nonneg (word_nonneg d x) (by positivity)
  apply le_of_sq_le_sq _ (by unfold frob; positivity)
  exact e.trans ((mul_le_mul (qf4 d M hm h0 h2 hr) (qf4 d T ht h0 h2 hr) hn
    (by positivity)).trans (le_of_eq (by ring)))

lemma average_sum (g : J → Word N A → ℝ) :
    expect d (fun x => ∑ i, g i x) = ∑ i, expect d (g i) := by
  simp only [expect,mul_sum]
  rw [sum_comm]

theorem family (B : J → Mat N) (hb : ∀ i, (B i)ᴴ = B i)
    (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0) (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1)
    (hr : ∀ a, ‖d.sym a‖ ≤ R) :
    expect d (energy4 (fun j x => centered d (B j) x / N)) ≤
    coefficient d R * (∑ j, frob (B j))^2 / (N:ℝ)^4 := by
  have h : expect d (energy4 (fun j => centered d (B j))) ≤
      coefficient d R * (∑ j, frob (B j))^2 := by
    unfold energy4
    simp only [pow_two (∑ _ : J, _),sum_mul,mul_sum]
    rw [average_sum d (fun i x => ∑ j, centered d (B j) x ^ 2 * centered d (B i) x ^ 2)]
    refine sum_le_sum fun i _ => ?_
    rw [average_sum d (fun j x => centered d (B j) x ^ 2 * centered d (B i) x ^ 2)]
    exact sum_le_sum fun j _ => pair d (B j) (B i) (hb j) (hb i) h0 h2 hr
  have e : energy4 (fun j x => centered d (B j) x / N) =
      fun x => ((N:ℝ)^4)⁻¹ * energy4 (fun j => centered d (B j)) x := by
    funext x
    simp only [energy4,div_eq_mul_inv,← sum_mul,mul_pow,inv_pow,← pow_mul]
    ring
  rw [e,times,div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right h (by positivity)

end
end OFDMISAC.Paper2.Ranging.Fourth

#print axioms OFDMISAC.Paper2.Ranging.Fourth.family
