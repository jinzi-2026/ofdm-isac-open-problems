import FourierBridge
import SymbolMoments

/-! # Expected aperiodic sidelobe energy from the symbol law

The objective is the expectation of the sum over positive nonzero lags
of the squared aperiodic correlation of the transmitted word.
-/

namespace OFDMISAC.Paper1.Signal
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass word_sum_one)
open OFDMISAC.Paper1.Moments
open OFDMISAC.Paper1.Fourier
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

def signal (U : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → A) (n : ℕ) :=
  ∑ j : Fin N, matEntry N U j.val n * d.sym (x j)

def sidelobes (U : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → A) :=
  ∑ t ∈ Icc 1 (N-1), ‖aperiodicACF N (signal d U x) t‖ ^ 2

def expectedEISL (U : Matrix (Fin N) (Fin N) ℂ) :=
  Moments.expect d (sidelobes d U)

private lemma transform_signal (U : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → A)
    (k : Fin (2*N)) :
    transform N (signal d U x) k = ∑ j, (truncated N * U) k j * d.sym (x j) := by
  unfold transform signal
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun n _ => ?_
  simp [matEntry, n.isLt, j.isLt, mul_assoc]

private lemma dot_energy {M : ℕ} (x : Fin M → ℂ) :
    (x ⬝ᵥ star x).re = ∑ k, ‖x k‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma zero_lag (U : Matrix (Fin N) (Fin N) ℂ) (hU : IsUnitaryMatrix N U)
    (x : Fin N → A) : ‖aperiodicACF N (signal d U x) 0‖ ^ 2 =
      (∑ j, ‖d.sym (x j)‖ ^ 2)^2 := by
  let v := fun j => d.sym (x j)
  have hs (n : Fin N) : signal d U x n.val = (U *ᵥ v) n := by
    rw [signal, Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun j _ => by simp [matEntry, j.isLt, n.isLt, v]
  have he : (∑ n, ‖(U *ᵥ v) n‖ ^ 2) = ∑ j, ‖d.sym (x j)‖ ^ 2 := by
    change _ = ∑ j, ‖v j‖ ^ 2
    rw [← dot_energy, ← dot_energy, dotProduct_comm (U *ᵥ v), Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec, dotProduct_comm]
  have hc : aperiodicACF N (signal d U x) 0 =
      ((∑ n, ‖(U *ᵥ v) n‖ ^ 2 : ℝ) : ℂ) := by
    rw [aperiodicACF, Nat.sub_zero, ← Fin.sum_univ_eq_sum_range _ N, Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.add_zero, hs, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, he]

private lemma truncated_entry {N : ℕ} (hN : 0 < N) (k : Fin (2*N)) (j : Fin N) :
    ‖truncated N k j‖ ^ 2 = 1 / (2 * (N : ℝ)) := by
  rw [truncated, conjTranspose_apply, norm_star]
  unfold idftMatrix
  have hm : (0 : ℝ) < (↑(2*N) : ℝ) := by exact_mod_cast (show 0 < 2*N by omega)
  have he : (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (j.val : ℂ) / ((2*N : ℕ) : ℂ)) =
      ((2 * Real.pi * k.val * j.val / (↑(2*N) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  simp only [Fin.val_castLE]
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt hm.le]
  push_cast
  rfl

theorem row_power (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnitaryMatrix N U) (k : Fin (2*N)) :
    (∑ j, ‖(truncated N * U) k j‖ ^ 2) = 1/2 := by
  let v := truncated N k
  change (∑ j, ‖(v ᵥ* U) j‖ ^ 2) = 1/2
  rw [← dot_energy, Matrix.star_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hU.2, Matrix.one_mulVec, dot_energy]
  unfold v
  simp_rw [truncated_entry hN]
  have hp : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma expected_spectrum (hd : Standard d) (hN : 0 < N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : IsUnitaryMatrix N U) :
    Moments.expect d (fun x => ∑ k, ‖transform N (signal d U x) k‖ ^ 4) =
      (N : ℝ) + (kurtosis d - 2) * fourth N U := by
  have h (k : Fin (2*N)) :
      Moments.expect d (fun x => ‖transform N (signal d U x) k‖ ^ 4) =
      1/2 + (kurtosis d - 2) * ∑ j, ‖(truncated N * U) k j‖ ^ 4 := by
    simp_rw [transform_signal]
    rw [fourth_moment d hd (fun j => (truncated N * U) k j), row_power hN U hU]
    ring
  have hs := sum_congr (s₁ := (univ : Finset (Fin (2*N)))) rfl fun k _ => h k
  unfold Moments.expect at hs ⊢
  simp only [mul_sum]
  rw [sum_comm, hs, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_comm, fourth]
  push_cast
  ring

/-- Equation (eisl), derived from the actual uniform or weighted product law. -/
theorem expected_eisl_eq (hd : Standard d) (hN : 0 < N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : IsUnitaryMatrix N U) :
    expectedEISL d U = eislMat N (kurtosis d) U := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have e (x : Fin N → A) :
      2 * (N : ℝ) * (∑ k, ‖transform N (signal d U x) k‖ ^ 4) =
        (∑ j, ‖d.sym (x j)‖ ^ 2)^2 + 2 * sidelobes d U x := by
    rw [column_fourth_eq hN, zero_lag d U hU x, ← mul_sum, sidelobes]
    field_simp
  have main := expected_spectrum d hd hN U hU
  have bridge :
      2 * (N : ℝ) * Moments.expect d (fun x => ∑ k, ‖transform N (signal d U x) k‖ ^ 4) =
        Moments.expect d (fun x : Fin N → A => (∑ j, ‖d.sym (x j)‖ ^ 2)^2) + 2 * expectedEISL d U := by
    unfold expectedEISL Moments.expect
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, e]
    ring
  rw [main, energy_square d hd, fourth_eq_cpFreeL4Mat N hN] at bridge
  unfold eislMat
  linarith

theorem idft_minimizes_expected_eisl (hd : Standard d) (hk : kurtosis d ≤ 2) (hN : 2 ≤ N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : IsUnitaryMatrix N U) :
    expectedEISL d (idftMatrix N) ≤ expectedEISL d U := by
  have ht := TS1_cp_free_ofdm_eisl_complete_resolution N hN
  have hp : 0 < N := by omega
  rw [expected_eisl_eq d hd hp _ ht.1, expected_eisl_eq d hd hp U hU]
  exact ht.2.2.2.1 _ _ hk hU

end
end OFDMISAC.Paper1.Signal

#print axioms OFDMISAC.Paper1.Signal.row_power
#print axioms OFDMISAC.Paper1.Signal.expected_eisl_eq
#print axioms OFDMISAC.Paper1.Signal.idft_minimizes_expected_eisl
