import MatrixFourth

/-! # F6_L3 for sampled curves on the frequency grid

Flatten the (3L) by (3L) matrix into a pair of indices. The two
sample hypotheses are the pointwise squared Frobenius bound and
entrywise Lipschitz control. The earlier continuum estimates for the
specific normalized Fisher curve are a separate issue.
-/
namespace OFDMISAC.Paper2.Ranging.Fourth
open Finset hiding expect
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Moments (expect)
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper1.Ambiguity (quad frob rotate frob_rotation trace_rotation)
open OFDMISAC.Paper2.Coupling
open Matrix
variable {R : ℝ} (Q : Matrix (Fin N) (Fin N) ℂ)

abbrev Coordinates (L : ℕ) := Fin (3*L) × Fin (3*L)

theorem F6_L3 {L : ℕ} (hL : 1 ≤ L) (hN : 2 ≤ N) (hq : IsUnitaryMatrix N Q)
    (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0) (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1)
    (hr : ∀ a, ‖d.sym a‖ ≤ R) (f : ℕ → ℝ) (c : Coordinates L → ℕ → ℝ)
    (B D E : ℝ) (hf : Increasing N f) (hm : Increasing N (meanFreq N (prob Q) f))
    (hb : ∀ i < N, ∑ j, (c j i)^2 ≤ B^2) (hl : ∀ j, GridLip N f (c j) D) :
    let S := sRmsDispersion N (prob Q) f
    let Z := fun j => fluct d Q (c j)
    let Z0 := fun j => fluct d (1 : Mat N) (c j)
    expect d (fun x => energy4 Z x + energy4 Z0 x) ≤
      2 * (3*(L:ℝ))^2 * coefficient d R * B^4 / (N:ℝ)^2 ∧
    expect d (energy4 (fun j x => Z j x - Z0 j x)) ≤
      (3*(L:ℝ))^4 * coefficient d R * (3*D^2 + E^2/8)^2 * S^2 / (N:ℝ)^4 := by
  dsimp only
  have hc := coefficient_pos d R
  constructor
  · have hu : IsUnitaryMatrix N 1 := by simp [IsUnitaryMatrix]
    rw [plus]
    refine (add_le_add (base_bound d Q hN hq h0 h2 hr c B hb)
      (base_bound d _ hN hu h0 h2 hr c B hb)).trans ?_
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have ht : (1:ℝ) ≤ L := by exact_mod_cast hL
    have he : (1:ℝ) ≤ (3*(L:ℝ))^2 := one_le_pow₀ (by linarith)
    linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ coefficient d R * B^4 by positivity)]
  · refine (difference_bound d Q hN hq h0 h2 hr f c D hf hm hl).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [Coordinates,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    have e : (2*D^2)^2 ≤ (3*D^2 + E^2/8)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg D,sq_nonneg E]) 2
    have ht := mul_le_mul_of_nonneg_left e (show 0 ≤ (3*(L:ℝ))^4 * coefficient d R *
      (sRmsDispersion N (prob Q) f)^2 by positivity)
    linarith

end
end OFDMISAC.Paper2.Ranging.Fourth

#print axioms OFDMISAC.Paper2.Ranging.Fourth.F6_L3
