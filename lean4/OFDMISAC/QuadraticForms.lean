import SymbolMoments
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Unitary contraction of a complex quadratic form

Use B[j,i] as the coefficient of x[i] times the conjugate of x[j].
The trace and the squared Frobenius norm do not depend on the choice
of modulation. This calculation also applies to non-Hermitian shifts.
-/

namespace OFDMISAC.Paper1.Ambiguity
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper1.Moments
noncomputable section

variable {N : ℕ} {A : Type} [Fintype A]

def quad (T : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → ℂ) :=
  ∑ i, ∑ j, T j i * (u i * conj (u j))

def frob {n m : Type} [Fintype n] [Fintype m] (T : Matrix n m ℂ) :=
  ∑ i, ∑ j, ‖T i j‖^2

lemma trace_square {n m : Type} [Fintype n] [Fintype m] (T : Matrix n m ℂ) :
    (frob T : ℂ) = Matrix.trace (T * Tᴴ) := by
  simp [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem frob_rotation (U T : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) :
    frob (Uᴴ * T * U) = frob T := by
  apply Complex.ofReal_injective
  rw [trace_square, trace_square, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U, hu.2, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc T, Matrix.trace_mul_comm,
    Matrix.mul_assoc, hu.2, Matrix.mul_one]

lemma trace_rotation (U T : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) :
    Matrix.trace (Uᴴ * T * U) = Matrix.trace T := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu.2, Matrix.one_mul]

lemma rotated_entry (U T : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (Uᴴ * T * U) j i = ∑ n, ∑ m, T m n * (U n i * conj (U m j)) := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun n _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  exact sum_congr rfl fun m _ => by rw [Matrix.conjTranspose_apply, Complex.star_def]; ring

lemma exchange {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (g : I → J → K → L → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, g i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, g i j k l := by
  rw [show (∑ i, ∑ j, ∑ k, ∑ l, g i j k l) =
      ∑ i, ∑ k, ∑ j, ∑ l, g i j k l from sum_congr rfl fun i _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [show (∑ i, ∑ j, ∑ l, g i j k l) =
      ∑ i, ∑ l, ∑ j, g i j k l from sum_congr rfl fun i _ => sum_comm]
  rw [sum_comm]

lemma rotate (U T : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → ℂ) :
    quad T (U *ᵥ u) = quad (Uᴴ * T * U) u := by
  unfold quad
  simp only [mulVec, dotProduct, map_sum, sum_mul, mul_sum, rotated_entry, map_mul]
  rw [exchange, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The invariant is independent of U, and the only remaining
modulation dependence is the power of each column form. -/
theorem expected_quadratic (d : Law A) (hd : Standard d)
    (U T : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) :
    expect d (fun x : Fin N → A => ‖quad T (U *ᵥ (fun i => d.sym (x i)))‖^2) =
      ‖Matrix.trace T‖^2 + frob T +
        (kurtosis d - 2) * ∑ j, ‖quad T (fun i => U i j)‖^2 := by
  let B := Uᴴ * T * U
  have ht : ∑ i, B i i = Matrix.trace T := trace_rotation U T hu
  have hf : ∑ i, ∑ j, ‖B j i‖^2 = frob T := by rw [sum_comm]; exact frob_rotation U T hu
  have he (j : Fin N) : B j j = quad T (fun i => U i j) := rotated_entry U T j j
  have h := quadratic_second d hd (fun i j => B j i)
  rw [ht,hf] at h
  simp_rw [rotate]
  rw [show (∑ j, ‖quad T (fun i => U i j)‖^2) = ∑ j, ‖B j j‖^2 by simp_rw [he]]
  exact h

end
end OFDMISAC.Paper1.Ambiguity

#print axioms OFDMISAC.Paper1.Ambiguity.frob_rotation
#print axioms OFDMISAC.Paper1.Ambiguity.expected_quadratic
