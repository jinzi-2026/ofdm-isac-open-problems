import TailInverse
import TailThreshold

/-! # R7 with explicit remaining assumptions on the regularization

For the multi-target Jacobian the following theorem derives the good
event, probability, positive definiteness and accepted cost bound. The
regularized score must still be supplied with its collar identity and
global bound. The spectral and whitening bounds remain hypotheses. -/
namespace OFDMISAC.Paper2.Ranging.Tail
open Finset Matrix Real
open scoped ComplexConjugate Matrix.Norms.L2Operator
open OFDMISAC.Paper1 (IsUnitaryMatrix)
noncomputable section
variable {A : Type} [Fintype A] {N L : ℕ} (d : Law A)

variable (τ : Fin L → ℝ) (β : Fin L → ℂ) {σ ρ R B K lam : ℝ}
variable (P : Matrix (Coord L) (Coord L) ℝ) (U : Matrix (Fin N) (Fin N) ℂ)
local notation "D₀" => targets N τ β σ

def acceptedBound (L : ℕ) (lam ρ : ℝ) := 2 * (L:ℝ) / (lam * (1-ρ))
def regularBound (L : ℕ) (lam : ℝ) := 2 * (2+√2) * (L:ℝ) / lam

theorem r7_physical (hL : 0 < L) (hN : 2 ≤ N) (hu : IsUnitaryMatrix N U)
    (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0) (h2 : ∑ a, d.p a * ‖d.sym a‖^2 = 1)
    (hr : ∀ a, ‖d.sym a‖ ≤ R) (hB : 0 < B)
    (hc : ∀ i : Fin N, ∀ j k, |(N:ℝ) * (P * (D₀).C i * P) j k| ≤ B)
    (H : Matrix (Coord L) (Coord L) ℝ) (hp : P * P = (reference D₀)⁻¹)
    (hi : P * H = 1) (hk : ‖P‖*‖H‖ ≤ K) (hK : 0 < K) (hρ : 0 < ρ)
    (hn : cutoff L B R ρ K ≤ N) (hσ : 0 < σ) (huρ : ρ < 1)
    (href : IsUnit (reference D₀)) (hinv : ‖(reference D₀)⁻¹‖ ≤ 2/(lam*N))
    (g : (Fin N → ℝ) → ℝ)
    (hagree : ∀ x, size (whiten D₀ P (powers d.sym U x)) ≤ 1/2 →
      cost D₀ (powers d.sym U x) = g (powers d.sym U x))
    (hg : ∀ x, g (powers d.sym U x) ∈ Set.Icc 0 (regularBound L lam / N)) :
    1/2 ≤ probability D₀ d ρ U ∧
    (∀ x, accepted D₀ ρ (powers d.sym U x) = true →
      (fisher D₀ (powers d.sym U x)).PosDef) ∧
    |objective D₀ d ρ U - OFDMISAC.Paper2.Ranging.average d U g| ≤
      (max (acceptedBound L lam ρ) (regularBound L lam) * Ctail L) *
        (N:ℝ)⁻¹ * exp (-exponent L B R ρ K * N) := by
  obtain ⟨hprob,ht,hs⟩ :=
    finite_threshold d D₀ P U hL hN hu h0 h2 hr hB hc H hp hi hk hK hρ hn
  refine ⟨hprob,fun x ha => accepted_posdef d τ β hσ href huρ U x ha,?_⟩
  have control : Bridge.Control D₀ d ρ U (collar D₀ P ρ) g (acceptedBound L lam ρ / N)
      (regularBound L lam / N) (Ctail L * exp (-exponent L B R ρ K * N)) := by
    refine ⟨ht,hs,?_,?_,?_,hg⟩
    · intro x hx
      exact (of_decide_eq_true hx).2
    · intro x hx
      exact hagree x (of_decide_eq_true hx).1
    · intro x ha
      obtain ⟨lo,up⟩ := score_bounds τ β hσ href huρ (powers d.sym U x)
        (fun i => by unfold powers; positivity) ha
      refine ⟨lo,up.trans ?_⟩
      calc
        _ ≤ (L:ℝ) * ((2 / (lam*N)) / (1-ρ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hinv (by linarith)) (by positivity)
        _ = acceptedBound L lam ρ / N := by
          simp only [acceptedBound,div_eq_mul_inv,_root_.mul_inv_rev]
          ring
  exact (Bridge.exponential_bridge D₀ d ρ U _ _ _ _ control).2

end
end OFDMISAC.Paper2.Ranging.Tail

#print axioms OFDMISAC.Paper2.Ranging.Tail.r7_physical
