import Paper3_VISMLComplete

/-! # Ordered-index regression

For the normalized Hadamard matrix, scaledW is 16 times the sum of fourth
powers of output magnitudes. For the reflection, scaled3 uses a factor of 81.
The tests enumerate all 256 and 64 equiprobable QPSK words, respectively. -/

namespace OFDMISAC.Paper3.HadamardTest

open Finset
open scoped Matrix

private def pairFourth (a b : ℤ) := (a^2 + b^2)^2
private def scaledW (a b c d : Fin 4) : ℤ :=
  let x := qpskReZ a
  let y := qpskReZ b
  let z := qpskReZ c
  let w := qpskReZ d
  let u := qpskImZ a
  let v := qpskImZ b
  let r := qpskImZ c
  let t := qpskImZ d
  pairFourth (x+y+z+w) (u+v+r+t) + pairFourth (x+y-z-w) (u+v-r-t) +
    pairFourth (x-y+z-w) (u-v+r-t) + pairFourth (x-y-z+w) (u-v-r+t)

private def total (f : ℤ → ℤ) : ℤ :=
  sumFin4 fun a => sumQPSK3 fun b c d => f (scaledW a b c d)

set_option maxHeartbeats 1500000 in
theorem enumerated : total id = 256 * 16 * 7 ∧
    total (fun x => (x - 16 * 7)^2) = 256 * 16^2 * 15 / 2 := by
  constructor <;> decide

noncomputable def H : Matrix (Fin 4) (Fin 4) ℂ :=
  fun n k => if n = 0 ∨ k = 0 ∨ n = k then 1/2 else -(1/2)

private lemma conj_two : (starRingEnd ℂ) 2 = 2 := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]

private lemma H_orthogonal : IsUnitaryMatrix 4 H := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num +decide [conj_two, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, H, Fin.sum_univ_succ]

set_option maxHeartbeats 2600000 in
private lemma higher : pacfVarW3 4 1 H = 0 ∧ pacfVarW4 4 H = 6 := by
  constructor
  · norm_num +decide [conj_two, pacfVarW3, Fin.sum_univ_succ, invB, H, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  · norm_num +decide [conj_two, pacfVarW4, Fin.sum_univ_succ, invD, H, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

set_option maxHeartbeats 2000000 in
theorem hadamard_qpsk :
    IsUnitaryMatrix 4 H ∧
    pacfVarTotal 4 1 1 1 1 H = 15 / 2 ∧
    pacfVarTotal 4 1 1 1 1 H =
      (total (fun x => (x - 16 * 7)^2) : ℝ) / (256 * 16^2) := by
  have hw1 : pacfVarW1 4 1 1 1 H = 0 := by simp [pacfVarW1]
  have hw2 : pacfVarW2 4 1 1 1 H = 3 / 2 := by
    norm_num +decide [conj_two, pacfVarW2, Fin.sum_univ_succ, invS, invA, H, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  refine ⟨H_orthogonal, ?_⟩
  rw [pacfVarTotal, hw1, hw2, higher.1, higher.2, enumerated.2]
  norm_num

/- The three-dimensional reflection has nonzero third-order energy and no
fourth-order term. Its denominator is 3, hence 81 for fourth powers. -/
private def scaled3 (a b c : Fin 4) : ℤ :=
  let x := qpskReZ a
  let y := qpskReZ b
  let z := qpskReZ c
  let u := qpskImZ a
  let v := qpskImZ b
  let w := qpskImZ c
  pairFourth (-x+2*y+2*z) (-u+2*v+2*w) +
    pairFourth (2*x-y+2*z) (2*u-v+2*w) + pairFourth (2*x+2*y-z) (2*u+2*v-w)

noncomputable def R : Matrix (Fin 3) (Fin 3) ℂ :=
  fun n k => if n = k then -(1/3) else 2/3

private lemma conj_three : (starRingEnd ℂ) 3 = 3 := by
  rw [show (3 : ℂ) = 2 + 1 by norm_num, map_add, map_one, conj_two]

set_option maxHeartbeats 2200000 in
theorem reflection_qpsk :
    IsUnitaryMatrix 3 R ∧
    sumQPSK3 scaled3 = 64 * 387 ∧
    pacfVarTotal 3 1 1 1 1 R = 512 / 243 ∧
    pacfVarTotal 3 1 1 1 1 R =
      (sumQPSK3 (fun a b c => (scaled3 a b c - 387)^2) : ℝ) / (64 * 81^2) := by
  have h : sumQPSK3 (fun a b c => (scaled3 a b c - 387)^2) = 884736 := by decide
  refine ⟨?_, by decide, ?_⟩
  · constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num +decide [conj_two, conj_three, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, R, Fin.sum_univ_succ]
  · have hw1 : pacfVarW1 3 1 1 1 R = 0 := by simp [pacfVarW1]
    have hw2 : pacfVarW2 3 1 1 1 R = 128 / 81 := by
      norm_num +decide [map_ofNat, pacfVarW2, Fin.sum_univ_succ, invS, invA, R,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hw3 : pacfVarW3 3 1 R = 128 / 243 := by
      norm_num +decide [conj_two, conj_three, pacfVarW3, Fin.sum_univ_succ, invB, R,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hw4 : pacfVarW4 3 R = 0 := by norm_num +decide [pacfVarW4, Fin.sum_univ_succ]
    rw [pacfVarTotal, hw1, hw2, hw3, hw4, h]
    norm_num

end OFDMISAC.Paper3.HadamardTest

#print axioms OFDMISAC.Paper3.HadamardTest.enumerated
#print axioms OFDMISAC.Paper3.HadamardTest.hadamard_qpsk
#print axioms OFDMISAC.Paper3.HadamardTest.reflection_qpsk
