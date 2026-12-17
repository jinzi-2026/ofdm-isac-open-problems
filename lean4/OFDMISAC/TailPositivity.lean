import TailEvent
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Paper 2, positivity of the physical Fisher matrix on the accepted event

The real and imaginary parts of each Jacobian row give two real rank-one
positive semidefinite matrices. The event gives invertibility under the
nonsingularity assumption on the reference information matrix. -/
namespace OFDMISAC.Paper2.Ranging.Tail
open Finset Matrix Real
open scoped ComplexConjugate Matrix.Norms.L2Operator
open OFDMISAC.Paper1 (IsUnitaryMatrix)
noncomputable section
variable {A : Type} [Fintype A] {N L : ℕ} (d : Law A)

-- Supply the real instance locally using nonnegative square roots.
local instance realOrder : StarOrderedRing ℝ :=
  StarOrderedRing.of_nonneg_iff' add_le_add_right fun x =>
    ⟨fun hx => ⟨√x, (Real.mul_self_sqrt hx).symm⟩,
      fun ⟨y, hy⟩ => hy.symm ▸ mul_self_nonneg y⟩

variable (τ : Fin L → ℝ) (β : Fin L → ℂ) {σ ρ : ℝ}

lemma gram_row (f : Coord L → ℂ) :
    PosSemidef (Matrix.of fun i j => (f i * conj (f j)).re) := by
  let a := fun i => (f i).re
  let b := fun i => (f i).im
  have h := (posSemidef_vecMulVec_self_star a).add (posSemidef_vecMulVec_self_star b)
  have e : Matrix.of (fun i j => (f i * conj (f j)).re) =
      vecMulVec a (star a) + vecMulVec b (star b) := by
    ext i j
    simp [vecMulVec,a,b,Complex.mul_re]
  rw [e]
  exact h

theorem physical_psd (hσ : 0 < σ) (w : Fin N → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (fisher (targets N τ β σ) w).PosSemidef := by
  let C := fun n : Fin N => (targets N τ β σ).C n
  have h (n : Fin N) : (C n).PosSemidef := by
    exact (gram_row (jacobian τ β (grid n))).smul (show 0 ≤ 2/σ by positivity)
  have e : fisher (targets N τ β σ) w = ∑ n, w n • C n := by
    ext i j
    simp only [fisher,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,C]
  rw [e]
  exact posSemidef_sum _ fun n _ => (h n).smul (hw n)

theorem accepted_posdef (hσ : 0 < σ) (href : IsUnit (reference (targets N τ β σ)))
    (hρ : ρ < 1) (U : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → A)
    (ha : accepted (targets N τ β σ) ρ (powers d.sym U x) = true) :
    (fisher (targets N τ β σ) (powers d.sym U x)).PosDef := by
  have hw (i : Fin N) : 0 ≤ powers d.sym U x i := by unfold powers; positivity
  exact (physical_psd τ β hσ _ hw).posDef_iff_isUnit.mpr (accepted_invertible _ href hρ ha)

end
end OFDMISAC.Paper2.Ranging.Tail

#print axioms OFDMISAC.Paper2.Ranging.Tail.gram_row
#print axioms OFDMISAC.Paper2.Ranging.Tail.physical_psd
#print axioms OFDMISAC.Paper2.Ranging.Tail.accepted_posdef
