import TailEvent
import ConditionalBridge

/-! # F7 to R7 at an explicit finite-size threshold
The F7 event bound supplies both the missing-event estimate and the
half-probability condition in the finite-law comparison. The design
bounds are inputs and are uniform in the unitary matrix. -/
namespace OFDMISAC.Paper2.Ranging.Tail
open Finset Matrix Real
open scoped ComplexConjugate Matrix.Norms.L2Operator
open OFDMISAC.Paper1 (IsUnitaryMatrix)
noncomputable section
variable {A : Type} [Fintype A] {N L : ℕ} (d : Law A)

def exponent (L : ℕ) (B R ρ K : ℝ) :=
  rate L B R * (min (1/2) (ρ/K))^2

def cutoff (L : ℕ) (B R ρ K : ℝ) :=
  ⌈log (2*Ctail L) / exponent L B R ρ K⌉₊

lemma exp_small {C c : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hn : ⌈log (2*C) / c⌉₊ ≤ N) :
    C * exp (-c*N) ≤ 1/2 := by
  have he : log (2*C) / c ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h : 2*C ≤ exp (c*N) := by
    rw [← log_le_iff_le_exp (by positivity),mul_comm c]
    exact (div_le_iff₀ hc).mp he
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith

variable (D : Design N (Coord L)) (P : Matrix (Coord L) (Coord L) ℝ)
    (U : Matrix (Fin N) (Fin N) ℂ)
variable {ρ R B K : ℝ}

def collar (ρ : ℝ) (w : Fin N → ℝ) :=
  decide (size (whiten D P w) ≤ 1/2 ∧ accepted D ρ w = true)

lemma tail_eq (ρ : ℝ) :
    Bridge.tail d U (collar D P ρ) = escape d D P U ρ := by
  simp only [Bridge.tail,collar,decide_eq_true_eq,escape]

theorem finite_threshold (hL : 0 < L) (hN : 2 ≤ N) (hu : IsUnitaryMatrix N U)
    (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0) (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1)
    (hr : ∀ a, ‖d.sym a‖ ≤ R) (hB : 0 < B)
    (hc : ∀ i : Fin N, ∀ j k, |(N:ℝ) * (P * D.C i * P) j k| ≤ B)
    (H : Matrix (Coord L) (Coord L) ℝ) (hp : P * P = (reference D)⁻¹)
    (hi : P * H = 1) (hk : ‖P‖*‖H‖ ≤ K) (hK : 0 < K) (hρ : 0 < ρ)
    (hn : cutoff L B R ρ K ≤ N) :
    1/2 ≤ probability D d ρ U ∧
    Bridge.tail d U (collar D P ρ) ≤ Ctail L * exp (-exponent L B R ρ K * N) ∧
    Ctail L * exp (-exponent L B R ρ K * N) ≤ 1/2 := by
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (radius_one d h2 hr)
  have hC : 0 < Ctail L := by unfold Ctail; positivity
  have he : 0 < exponent L B R ρ K := by unfold exponent rate; positivity
  have hs := exp_small he hC hn
  obtain ⟨ha,hb⟩ := f7_event d D P U hL hN hu h0 h2 hr hB hc H hp hi hk hK hρ
  have hx : escape d D P U ρ ≤ Ctail L * exp (-exponent L B R ρ K * N) := by
    simpa only [exponent,neg_mul,mul_assoc] using hb
  rw [tail_eq]
  exact ⟨by linarith [ha.trans (hx.trans hs)],hx,hs⟩

end
end OFDMISAC.Paper2.Ranging.Tail

#print axioms OFDMISAC.Paper2.Ranging.Tail.exp_small
#print axioms OFDMISAC.Paper2.Ranging.Tail.tail_eq
#print axioms OFDMISAC.Paper2.Ranging.Tail.finite_threshold
