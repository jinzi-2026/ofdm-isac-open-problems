import MatrixCoupling

/-! # Exact variance gap for weighted subcarrier powers

The powers are evaluated at the physical frequency transform of each
word. Subtracting the IDFT baseline cancels the first moment and the
two invariant terms of the quadratic second moment.
-/
namespace OFDMISAC.Paper2.Ranging
open Finset Matrix Coupling
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix matEntry idftMatrix L1_2_idft_is_unitary)
open OFDMISAC.Paper1.Moments (Standard kurtosis)
open OFDMISAC.Paper1.Ambiguity (quad expected_quadratic frob)
noncomputable section

variable {N : ℕ} {A : Type} [Fintype A] (d : Law A)
local notation "E" => OFDMISAC.Paper1.Moments.expect

def weightedPower (U : Matrix (Fin N) (Fin N) ℂ) (c : ℕ → ℝ) (x : Fin N → A) :=
  ∑ n, c n.val * powers d.sym U x n

def fluctuation (U : Matrix (Fin N) (Fin N) ℂ) (c : ℕ → ℝ) (x : Fin N → A) :=
  ∑ n : Fin N, (powers d.sym U x n - 1) * c n.val

lemma fluctuation_eq (U : Matrix (Fin N) (Fin N) ℂ) (c : ℕ → ℝ) (x : Fin N → A) :
    fluctuation d U c x = weightedPower d U c x - ∑ n : Fin N, c n.val := by
  simp only [fluctuation,weightedPower,sub_mul,one_mul,sum_sub_distrib]
  simp only [mul_comm]

lemma transform_unitary (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnitaryMatrix N U) : IsUnitaryMatrix N (transform U) := by
  have hD := L1_2_idft_is_unitary N (by omega)
  unfold transform IsUnitaryMatrix
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (idftMatrix N), hD.2, one_mul, hu.1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hu.2, one_mul, hD.1]

lemma weighted_mean (hd : Standard d) (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnitaryMatrix N U) (c : ℕ → ℝ) :
    E d (weightedPower d U c) = ∑ n : Fin N, c n.val := by
  change (∑ x : Fin N → A, wordMass d x * ∑ n, c n.val * powers d.sym U x n) = _
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [mul_left_comm (wordMass d _) (c n.val),← mul_sum,mean_power d hd.centered hd.power hN U hu,mul_one]

lemma centered_square (hd : Standard d) (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnitaryMatrix N U) (c : ℕ → ℝ) :
    E d (fun x => fluctuation d U c x ^2) =
    E d (fun x => weightedPower d U c x ^2) - (∑ n : Fin N, c n.val)^2 := by
  have e := weighted_mean d hd hN U hu c
  let m := ∑ n : Fin N, c n.val
  have h (x : Fin N → A) : fluctuation d U c x ^2 =
      weightedPower d U c x ^2 - 2*m*weightedPower d U c x + m^2 := by
    rw [fluctuation_eq]
    unfold m
    ring
  simp_rw [h]
  change (∑ x, wordMass d x * (weightedPower d U c x ^ 2 - _ + _)) = (∑ x,
    wordMass d x * weightedPower d U c x ^ 2) - m^2
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    mul_left_comm (wordMass d _) (2*m), ← mul_sum (a := 2*m), ← sum_mul, word_sum_one]
  change _ - 2*m * E d (weightedPower d U c) + _ = _
  rw [e]
  unfold m
  ring

private lemma diag_quad (u : Fin N → ℂ) (c : ℕ → ℝ) :
    ‖quad (diagonalSample N c) u‖^2 = (∑ n : Fin N, c n.val * ‖u n‖^2)^2 := by
  have h : quad (diagonalSample N c) u = ((∑ n : Fin N, c n.val * ‖u n‖^2 : ℝ) : ℂ) := by
    rw [quad,Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [diagonalSample,diagonal_apply_eq,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]
    · intro j _ h
      simp [diagonalSample,diagonal_apply_ne _ h]
  rw [h,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma second_power (hd : Standard d) (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnitaryMatrix N U) (c : ℕ → ℝ) :
    E d (fun x => weightedPower d U c x ^ 2) =
      ‖Matrix.trace (diagonalSample N c)‖^2 + frob (diagonalSample N c) +
      (kurtosis d - 2) * ∑ i ∈ range N, (meanFreq N (weights U) c i)^2 := by
  have h := expected_quadratic d hd (transform U) (diagonalSample N c) (transform_unitary hN U hu)
  simp_rw [diag_quad] at h
  have e (i : Fin N) : meanFreq N (weights U) c i.val =
      ∑ n : Fin N, c n.val * ‖transform U n i‖^2 := by
    rw [meanFreq,← Fin.sum_univ_eq_sum_range]
    simp [weights,matEntry,mul_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [e]
  exact h

lemma power_balance (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U)
    (c : ℕ → ℝ) :
    (∑ j ∈ range N, c j^2) = dispersion U c + ∑ i ∈ range N, (meanFreq N (weights U) c i)^2 := by
  have hb := weights_doubly_stochastic hN U hu
  have h := transport hb c (fun _ => 0)
  simp only [sub_zero] at h
  rw [sum_comm] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_mul,hb.2.2 _ (mem_range.mp hj),one_mul]

theorem fluctuation_gap (hd : Standard d) (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnitaryMatrix N U) (c : ℕ → ℝ) :
    E d (fun x => fluctuation d U c x^2) -
    E d (fun x => fluctuation d (idftMatrix N) c x^2) =
      (2 - kurtosis d) * dispersion U c := by
  have hi := L1_2_idft_is_unitary N (by omega)
  have he (i : Fin N) : meanFreq N (weights (idftMatrix N)) c i.val = c i.val := by
    rw [meanFreq,← Fin.sum_univ_eq_sum_range]
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [weights,matEntry,transform,hi.1]
    · intro j _ hj
      simp [weights,matEntry,transform,hi.1,hj]
  have h : (∑ i ∈ range N, (meanFreq N (weights (idftMatrix N)) c i)^2) =
      ∑ j ∈ range N, c j^2 := by
    rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    simp_rw [he]
  rw [centered_square d hd hN U hu,centered_square d hd hN _ hi,second_power d hd hN U hu,
    second_power d hd hN _ hi,h,power_balance hN U hu c]
  ring

end
end OFDMISAC.Paper2.Ranging

#print axioms OFDMISAC.Paper2.Ranging.fluctuation_gap
