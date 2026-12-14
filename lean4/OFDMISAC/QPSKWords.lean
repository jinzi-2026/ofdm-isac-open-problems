import SymbolLaw

/-! # Five-subcarrier QPSK experiment from the ranging manuscript

The Walsh block acts on coordinates 0, 1, 2 and 4. Coordinate 3 is
untouched and accounts for a factor of four in the sample space.
-/

namespace OFDMISAC.Paper2.Ranging.Example
open Finset
open scoped Matrix ComplexConjugate
noncomputable section

def symbol (a : Fin 4) : ℂ := ⟨qpskRe a, qpskIm a⟩

def law : Law (Fin 4) where
  sym := symbol
  p _ := 1 / 4
  nonneg _ := by norm_num
  sum_one := by norm_num

theorem norm_symbol (k : Fin 4) : ‖symbol k‖ ^ 2 = 1 := by
  fin_cases k <;> norm_num [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, symbol, qpskRe, qpskIm]

theorem qpsk_admissible : Admissible law := by
  have q4 (g : Fin 4 → ℂ) : (∑ i, g i) = g 0 + (g 1 + (g 2 + g 3)) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  constructor
  · intro a h
    have hn := norm_symbol a
    change symbol a = 0 at h
    simp [h] at hn
  · norm_num [law, norm_symbol]
  · apply Complex.ext <;>
      norm_num [law, q4, symbol, qpskRe, qpskIm]
  · apply Complex.ext <;>
      norm_num [law, q4, symbol, qpskRe, qpskIm, pow_two]
  · let e : Equiv.Perm (Fin 4) := ⟨fun i => i + 2, fun i => i + 2, by decide, by decide⟩
    refine ⟨e, fun a => ⟨?_, rfl⟩⟩
    change symbol (a+2) = -symbol a
    have hRe : ∀ k, qpskRe (k+2) = -qpskRe k := by decide
    have hIm : ∀ k, qpskIm (k+2) = -qpskIm k := by decide
    apply Complex.ext <;> simp [symbol, hRe, hIm]
  · simp only [law, show (4 : ℕ) = 2*2 by decide, pow_mul, norm_symbol]
    norm_num

def block : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1/2, -(1/2), 1/2, 0, -(1/2);
     1/2, 1/2, -(1/2), 0, -(1/2);
     1/2, 1/2, 1/2, 0, 1/2;
     0, 0, 0, 1, 0;
     1/2, -(1/2), -(1/2), 0, 1/2]

def U := Paper1.idftMatrix 5 * block

theorem U_unitary : Paper1.IsUnitaryMatrix 5 U := by
  have hb : Paper1.IsUnitaryMatrix 5 block := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num +decide [block, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fin.sum_univ_succ, map_ofNat]
  have hd := Paper1.L1_2_idft_is_unitary 5 (by decide)
  unfold U Paper1.IsUnitaryMatrix
  rw [Matrix.conjTranspose_mul]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Paper1.idftMatrix 5)ᴴ, hd.1, Matrix.one_mul, hb.1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc block, hb.2, Matrix.one_mul, hd.2]

def words : (Fin 5 → Fin 4) ≃ (QPSK4 × Fin 4) where
  toFun x := ((x 0, x 1, x 2, x 4), x 3)
  invFun y := ![y.1.1, y.1.2.1, y.1.2.2.1, y.2, y.1.2.2.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

def profile (s : QPSK4) (n : Fin 5) := (w4Vec s n : ℝ) / 4

theorem block_powers (x : Fin 5 → Fin 4) :
    powers law.sym U x = profile (words x).1 := by
  have hd := Paper1.L1_2_idft_is_unitary 5 (by decide)
  change powers law.sym U x = profile (x 0, x 1, x 2, x 4)
  funext n
  unfold powers U transform
  rw [← Matrix.mul_assoc, hd.1, Matrix.one_mul]
  fin_cases n
  all_goals simp [block, Fin.sum_univ_succ, law, profile, w4Vec, rowPow4, H4Int,
    norm_symbol]
  all_goals
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [symbol]
    ring

theorem ofdm_powers (x : Fin 5 → Fin 4) :
    powers law.sym (Paper1.idftMatrix 5) x = fun _ => 1 := by
  have hd := Paper1.L1_2_idft_is_unitary 5 (by decide)
  funext n
  unfold powers transform
  rw [hd.1]
  simp [Matrix.one_apply, law, norm_symbol]

theorem ofdm_average (g : (Fin 5 → ℝ) → ℝ) :
    average law (Paper1.idftMatrix 5) g = g (fun _ => 1) := by
  unfold average
  simp_rw [ofdm_powers]
  rw [← sum_mul, word_sum_one, one_mul]

theorem block_average (g : (Fin 5 → ℝ) → ℝ) :
    average law U g = (∑ s : QPSK4, g (profile s)) / 256 := by
  have h (x : Fin 5 → Fin 4) : wordMass law x = 1/1024 := by norm_num [wordMass, law]
  unfold average
  simp_rw [h, block_powers]
  rw [Equiv.sum_comp words (fun y => 1/1024 * g (profile y.1)), Fintype.sum_prod_type]
  conv_rhs => rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  simp
  ring

theorem counts :
    (∑ s : QPSK4, if isUnperturbed s then (1 : ℝ) else 0) = 64 ∧
    (∑ s : QPSK4, if isW1 s then (1 : ℝ) else 0) = 32 := by
  have eq (b : QPSK4 → Bool) :
      (∑ s : QPSK4, if b s then (1 : ℝ) else 0) =
        (sumQPSK4 (fun s => if b s then 1 else 0) : ℝ) := by
    have h (f : Fin 4 → ℕ) : (∑ a, f a) = sumFin4 f := by
      simp [Fin.sum_univ_succ, sumFin4, add_assoc]
    have t : (∑ s : QPSK4, if b s then 1 else 0) =
        sumQPSK4 (fun s => if b s then 1 else 0) := by
      simp only [Fintype.sum_prod_type, h, sumQPSK4]
    rw [← t]
    push_cast
    rfl
  rw [eq, eq, L2_3_qpsk_N5_truncation_paradox.2.1,
    L2_3_qpsk_N5_truncation_paradox.2.2.1]
  norm_num

end
end OFDMISAC.Paper2.Ranging.Example

#print axioms OFDMISAC.Paper2.Ranging.Example.qpsk_admissible
#print axioms OFDMISAC.Paper2.Ranging.Example.U_unitary
#print axioms OFDMISAC.Paper2.Ranging.Example.block_powers
#print axioms OFDMISAC.Paper2.Ranging.Example.block_average
#print axioms OFDMISAC.Paper2.Ranging.Example.ofdm_average
#print axioms OFDMISAC.Paper2.Ranging.Example.counts
