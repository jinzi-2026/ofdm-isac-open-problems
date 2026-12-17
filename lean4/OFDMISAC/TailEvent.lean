import TailDesign

/-! Paper 2, F7. The original conditioning event and the half-radius
collar, for an arbitrary Fisher design satisfying the stated uniform
bounds. The existence of such bounds for asymptotic target grids
is a separate spectral question. -/
namespace OFDMISAC.Paper2.Ranging.Tail
open Finset hiding expect
open OFDMISAC.Paper1.Moments (expect)
open OFDMISAC.Paper2.Ranging.Fourth
open scoped ComplexConjugate
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)
open Matrix Real
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper2.Coupling (conjugated diagonalSample)

open scoped Matrix.Norms.L2Operator
variable {L : ℕ} (D : Design N (Coord L)) (P : Matrix (Coord L) (Coord L) ℝ)
    (U : Matrix (Fin N) (Fin N) ℂ)

variable {ρ R B K : ℝ}

def escape (ρ : ℝ) :=
  OFDMISAC.Paper2.Ranging.average d U fun w =>
    if size (whiten D P w) ≤ 1/2 ∧ accepted D ρ w = true then (0:ℝ) else 1

theorem rejected (ρ : ℝ) :
    1 - probability D d ρ U ≤ escape d D P U ρ := by
  rw [sub_le_iff_le_add]
  unfold probability escape OFDMISAC.Paper2.Ranging.average
  rw [← sum_add_distrib]
  conv_lhs => rw [← word_sum_one d N]
  dsimp only
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  refine le_mul_of_one_le_right (word_nonneg d x) ?_
  by_cases hw : accepted D ρ (powers d.sym U x) = true
  · simp only [hw,and_true,↓reduceIte]
    split <;> norm_num
  · simp [hw]

theorem escape_le (hN : 0 < N) (H : Matrix (Coord L) (Coord L) ℝ)
    (hp : P * P = (reference D)⁻¹) (hi : P * H = 1)
    (hk : ‖P‖*‖H‖ ≤ K) (hK : 0 < K) :
    escape d D P U ρ ≤
      tail d (frobenius d (transform U)ᴴ (coeff D P)) (min (1/2) (ρ/K)) := by
  change expect d (fun x => if size (whiten D P (powers d.sym U x)) ≤ 1/2 ∧
    accepted D ρ (powers d.sym U x) = true then (0:ℝ) else 1) ≤ _
  apply monotone
  intro x
  rw [← whiten_size d D P U hN]
  by_cases h : min (1/2) (ρ/K) ≤ size (whiten D P (powers d.sym U x))
  · rw [ite_eq_left h]
    split <;> norm_num
  have h2 := lt_min_iff.mp (lt_of_not_ge h)
  have hw : accepted D ρ (powers d.sym U x) = true := by
    apply (accepted_iff _ _ _).mpr
    exact lt_of_le_of_lt (similarity D P H hp hi hk _) (by
      rw [mul_comm]
      exact (lt_div_iff₀ hK).mp h2.2)
  rw [ite_eq_right h,ite_eq_left ⟨h2.1.le,hw⟩]

/-- Here K can be taken to be the square root of the condition bound.
B controls the entries of N times the whitened frequency blocks. -/
theorem f7_event (hL : 0 < L) (hN : 2 ≤ N) (hu : IsUnitaryMatrix N U)
    (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0) (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1)
    (hr : ∀ a, ‖d.sym a‖ ≤ R) (hB : 0 < B)
    (hc : ∀ i : Fin N, ∀ j k, |(N:ℝ) * (P * D.C i * P) j k| ≤ B)
    (H : Matrix (Coord L) (Coord L) ℝ) (hp : P * P = (reference D)⁻¹)
    (hi : P * H = 1) (hk : ‖P‖*‖H‖ ≤ K) (hK : 0 < K) (hρ : 0 < ρ) :
    1 - probability D d ρ U ≤ escape d D P U ρ ∧
    escape d D P U ρ ≤ Ctail L * exp (-rate L B R * (min (1/2) (ρ/K))^2 * N) := by
  have h : 0 < min (1/2) (ρ/K) := by positivity
  have hb (j : Entry L) (i : ℕ) (hi : i < N) : |coeff D P j i| ≤ B := by
    rw [coeff,dite_eq_left hi]
    exact hc _ _ _
  exact ⟨rejected d D P U ρ,
    (escape_le d D P U (by omega) H hp hi hk hK).trans
      (f7_tail d (transform U)ᴴ hL (by omega) (adj _ (transform_unitary hN U hu))
        h0 h2 hr hB _ hb h).2⟩

end
end OFDMISAC.Paper2.Ranging.Tail

#print axioms OFDMISAC.Paper2.Ranging.Tail.rejected
#print axioms OFDMISAC.Paper2.Ranging.Tail.escape_le
#print axioms OFDMISAC.Paper2.Ranging.Tail.f7_event
