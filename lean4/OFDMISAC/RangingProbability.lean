import SymbolLaw
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Finite probability model for the original ranging objective

The conditioning event uses the induced Euclidean operator norm of the
left-normalized perturbation. Conditional means are used only on events
of positive mass. See `comparison` for the proposed inequality.
-/

namespace OFDMISAC.Paper2.Ranging
open Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
noncomputable section

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] {N L : ℕ}

structure Design (N : ℕ) (I : Type) where
  C : Fin N → Matrix I I ℝ
  delays : Finset I

def grid (n : Fin N) : ℝ := (n.val : ℝ) / (N : ℝ)

/-- The three components index delay, real gain and imaginary gain.
The other index identifies the target. -/
def jacobian (τ : Fin L → ℝ) (β : Fin L → ℂ) (x : ℝ) (i : Fin 3 × Fin L) : ℂ :=
  let phase := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (τ i.2 : ℂ))
  match i.1 with
  | 0 => Complex.I * 2 * (Real.pi : ℂ) * (x : ℂ) * conj (β i.2) * phase
  | 1 => phase
  | 2 => -Complex.I * phase

/-- The physical multi-target design, with sigmaSq the noise variance. -/
def targets (N : ℕ) (τ : Fin L → ℝ) (β : Fin L → ℂ) (sigmaSq : ℝ) :
    Design N (Fin 3 × Fin L) where
  C n i j := (2 / sigmaSq) *
    (jacobian τ β (grid n) i * conj (jacobian τ β (grid n) j)).re
  delays := univ.filter (fun i => i.1 = 0)

/-- The one-target model in the real and imaginary gradient coordinates of L2_1. -/
def single (N : ℕ) (sigmaSq τ a b : ℝ) : Design N (Fin 3) where
  C n i j := (2 / sigmaSq) *
    (gradReSignal τ a b (grid n) i * gradReSignal τ a b (grid n) j +
     gradImSignal τ a b (grid n) i * gradImSignal τ a b (grid n) j)
  delays := {0}

variable (D : Design N I) (d : Law A)

def fisher (w : Fin N → ℝ) : Matrix I I ℝ := fun i j => ∑ n, w n * D.C n i j

def reference := fisher D (fun _ => 1)

def perturbation (w : Fin N → ℝ) : Matrix I I ℝ :=
  (reference D)⁻¹ * (fisher D w - reference D)

def selector : Matrix I I ℝ := Matrix.diagonal (fun i => if i ∈ D.delays then 1 else 0)

def cost (w : Fin N → ℝ) := Matrix.trace (selector D * (fisher D w)⁻¹)

def accepted (ρ : ℝ) (w : Fin N → ℝ) : Bool :=
  decide (‖perturbation D w‖ < ρ)

def probability (ρ : ℝ) (U : Matrix (Fin N) (Fin N) ℂ) :=
  average d U (fun w => if accepted D ρ w then 1 else 0)

def numerator (ρ : ℝ) (U : Matrix (Fin N) (Fin N) ℂ) :=
  average d U (fun w => if accepted D ρ w then cost D w else 0)

def objective (ρ : ℝ) (U : Matrix (Fin N) (Fin N) ℂ) :=
  numerator D d ρ U / probability D d ρ U

/-- The proposed pointwise comparison, with nonempty conditioning events.
For a fixed design and law the unrestricted conjecture quantifies over U.
It is a proposition to test, with a finite counterexample in the manuscript. -/
def comparison (ρ : ℝ) (U : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  0 < probability D d ρ U → 0 < probability D d ρ (Paper1.idftMatrix N) →
    objective D d ρ (Paper1.idftMatrix N) ≤ objective D d ρ U

theorem accepted_iff (ρ : ℝ) (w : Fin N → ℝ) :
    accepted D ρ w = true ↔ ‖(reference D)⁻¹ * (fisher D w - reference D)‖ < ρ := by
  exact decide_eq_true_iff

omit [Fintype I] [DecidableEq I] in
theorem mean_fisher (hd : Admissible d) (hN : 2 ≤ N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : Paper1.IsUnitaryMatrix N U) (i j : I) :
    average d U (fun w => fisher D w i j) = reference D i j := by
  unfold average reference fisher
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_mul, mean_power d hd.centered hd.power hN U hU n]

theorem probability_bounds (ρ : ℝ) (U : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ probability D d ρ U ∧ probability D d ρ U ≤ 1 := by
  unfold probability average
  dsimp only
  constructor
  · exact sum_nonneg fun x _ => mul_nonneg (word_nonneg d x) (by split <;> norm_num)
  · refine le_trans (sum_le_sum ?_) (word_sum_one d N).le
    intro x _
    split
    · simp
    · simpa using word_nonneg d x

theorem accepted_invertible (href : IsUnit (reference D)) {ρ : ℝ} (hρ : ρ < 1)
    {w : Fin N → ℝ} (hw : accepted D ρ w = true) : IsUnit (fisher D w) := by
  have hz : ‖-perturbation D w‖ < 1 := by
    rw [norm_neg]
    exact lt_trans ((accepted_iff D ρ w).mp hw) hρ
  have hu : IsUnit (1 - -perturbation D w) := (Units.oneSub _ hz).isUnit
  have he : reference D * (1 - -perturbation D w) = fisher D w := by
    rw [sub_neg_eq_add, mul_add, mul_one, perturbation, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp href),
      Matrix.one_mul, add_sub_cancel]
  rw [← he]
  exact href.mul hu

/-- Equality for the actual spectral event and inverse-trace cost at zero spread. -/
theorem conditional_crb_at_zero (hN : 2 ≤ N) (ρ : ℝ)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : Paper1.IsUnitaryMatrix N U)
    (hz : dispersion U (fun n => (n : ℝ) / (N : ℝ)) = 0)
    (hp : 0 < probability D d ρ (Paper1.idftMatrix N)) :
    0 < probability D d ρ U ∧
    probability D d ρ U = probability D d ρ (Paper1.idftMatrix N) ∧
    objective D d ρ U = objective D d ρ (Paper1.idftMatrix N) := by
  have hf : ∀ i < N, ∀ j < N, (i : ℝ) / N = (j : ℝ) / N → i = j := by
    have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    intro i _ j _ h
    exact_mod_cast (div_left_inj' hpos).mp h
  obtain ⟨P, hP, rfl⟩ := (zero_iff_ofdm hN U hU _ hf).mp hz
  have h : probability D d ρ (Paper1.idftMatrix N * P) =
      probability D d ρ (Paper1.idftMatrix N) := average_on_orbit d hN P hP _
  refine ⟨h.symm ▸ hp, h, ?_⟩
  unfold objective numerator
  rw [h, average_on_orbit d hN P hP]

theorem single_fisher (N : ℕ) (sigmaSq τ a b : ℝ) (w : ℕ → ℝ) (i j : Fin 3) :
    fisher (single N sigmaSq τ a b) (fun n => w n.val) i j =
      fimEntry N sigmaSq τ a b w (fun n => (n : ℝ) / N) i j := by
  unfold fisher fimEntry
  rw [← Fin.sum_univ_eq_sum_range _ N, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [single, grid]
  ring

theorem single_cost (N : ℕ) (sigmaSq τ a b : ℝ) (w : Fin N → ℝ) :
    cost (single N sigmaSq τ a b) w = (fisher (single N sigmaSq τ a b) w)⁻¹ 0 0 := by
  simp [cost, Matrix.trace, selector, Matrix.diag, Matrix.diagonal_mul, single]

/-- On invertible Fisher matrices the delay entry of the inverse equals
the Schur-complement expression from the one-target calculation. -/
theorem single_crb_formula (N : ℕ) (sigmaSq τ a b : ℝ) (w : ℕ → ℝ)
    (hs : 0 < sigmaSq) (hb : a ^ 2 + b ^ 2 ≠ 0)
    (hw : ∀ n ∈ range N, 0 ≤ w n) (hW : 0 < ∑ n ∈ range N, w n)
    (hD : crbDenomD N w (fun n => (n : ℝ) / N) ≠ 0)
    (hinv : IsUnit (fisher (single N sigmaSq τ a b) (fun n => w n.val))) :
    cost (single N sigmaSq τ a b) (fun n => w n.val) =
      sigmaSq / (8 * Real.pi^2 * (a^2 + b^2) * crbDenomD N w (fun n => (n : ℝ) / N)) := by
  let f := fun n : ℕ => (n : ℝ) / N
  let J := fisher (single N sigmaSq τ a b) (fun n => w n.val)
  let c := sigmaSq / (8 * Real.pi^2 * (a^2 + b^2) * crbDenomD N w f)
  let t := 2 * Real.pi * (∑ n ∈ range N, w n * f n) / (∑ n ∈ range N, w n)
  let v : Fin 3 → ℝ := ![c, -(b*t)*c, (a*t)*c]
  have e := L2_1_multi_subcarrier_fim_schur_crb N sigmaSq τ a b w f hs hb hw hW hD
  dsimp only at e
  have q (i : Fin 3) : J i 0 * v 0 + J i 1 * v 1 + J i 2 * v 2 =
      if i = 0 then 1 else 0 := by
    dsimp [J, v, t, c]
    simp_rw [single_fisher]
    have r (z : ℝ) : z * (2 * Real.pi * (∑ n ∈ range N, w n * f n) /
        (∑ n ∈ range N, w n)) = 2 * Real.pi * z * (∑ n ∈ range N, w n * f n) /
          (∑ n ∈ range N, w n) := by ring
    rw [r, r]
    fin_cases i
    · exact e.2.2.1
    · exact e.2.2.2.1
    · exact e.2.2.2.2
  have ht := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℝ => (B *ᵥ v) 0)
    (Matrix.nonsing_inv_mul J ((Matrix.isUnit_iff_isUnit_det J).mp hinv))
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at ht
  have hv : J *ᵥ v = (fun i => if i = 0 then 1 else 0) := by
    funext i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc] using q i
  rw [hv] at ht
  rw [single_cost]
  change J⁻¹ 0 0 = v 0
  simpa [Matrix.mulVec, dotProduct] using ht

end
end OFDMISAC.Paper2.Ranging

#print axioms OFDMISAC.Paper2.Ranging.accepted_iff
#print axioms OFDMISAC.Paper2.Ranging.mean_fisher
#print axioms OFDMISAC.Paper2.Ranging.probability_bounds
#print axioms OFDMISAC.Paper2.Ranging.accepted_invertible
#print axioms OFDMISAC.Paper2.Ranging.conditional_crb_at_zero
#print axioms OFDMISAC.Paper2.Ranging.single_fisher
#print axioms OFDMISAC.Paper2.Ranging.single_cost
#print axioms OFDMISAC.Paper2.Ranging.single_crb_formula
