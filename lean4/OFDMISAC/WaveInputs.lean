import WaveLocal
import WaveEight
import TwoSampleQAM
import TwoSamplePSK

/-! # Instantiating the hypotheses on actual finite alphabets
The PSK alphabet uses negative exponentials. The positive quarter-turn
therefore decrements its index. The grid result includes odd side lengths. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Fourier (truncated)
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
open OFDMISAC.Paper3.Hoeffding
noncomputable section
variable {A : Type} [Fintype A] {N M : ℕ} (d : Law A)

open OFDMISAC.Paper3.Phase
open Real

open OFDMISAC.Paper1.Ambiguity (character)

theorem square_grid (L : ℕ) [NeZero L] (h : 3 ≤ L) :
    Fourfold (Two.grid L) ∧ gamma (Two.grid L) ≠ 0 := by
  refine ⟨fourfold_of_perm _ (FinitePACF.quarter L) (FinitePACF.grid_rot L)
    (fun _ => rfl),?_⟩
  change Two.gamma (Two.grid L) ≠ 0
  rw [Two.grid_gamma h,Complex.ofReal_ne_zero]
  have hl : (3:ℝ) ≤ L := by exact_mod_cast h
  unfold gamma4QAM
  exact div_ne_zero (by nlinarith) (by nlinarith)

lemma fourth_root (j : Fin 4) : character j 1 = (-Complex.I) ^ j.val := by
  have hi : Complex.exp (-((π:ℂ)/2 * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg,Complex.exp_pi_div_two_mul_I,Complex.inv_I]
  rw [character,← hi,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem four_psk :
    Fourfold (psk 4 (by decide)) ∧ gamma (psk 4 (by decide)) = 1 := by
  refine ⟨fourfold_of_perm _ (Equiv.addRight (-1)) ?_ (fun _ => rfl),Two.qpsk_gamma⟩
  intro j
  simp only [psk,Equiv.coe_addRight,fourth_root,Fin.val_add_eq_ite]
  have h3 : (-Complex.I)^3 = Complex.I := by
    rw [pow_succ,neg_sq,Complex.I_sq]
    ring
  have h4 : (-Complex.I)^4 = 1 := by
    rw [pow_succ,h3,mul_neg,Complex.I_mul_I,neg_neg]
  rw [show (-1:Fin 4).val = 3 by decide]
  split
  · rename_i hj
    have e := pow_add (-Complex.I) (j.val+3-4) 4
    rw [Nat.sub_add_cancel hj,pow_add _ j.val 3,h3,h4,mul_one,mul_comm] at e
    exact e.symm
  · rw [pow_add,h3,mul_comm]

theorem qpsk_gap (hN : 2 ≤ N) [NeZero N] :
    variance (psk 4 (by decide)) (WA (psk 4 (by decide)) (idftMatrix N)) -
      vis (psk 4 (by decide)) (linearPhase (N/2) : Fin N → ℝ) =
        T N 2 - T N (N/2) := by
  rw [exact_gap _ four_psk.1 hN _ (.inl rfl),four_psk.2,norm_one,one_pow,one_mul]

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.square_grid
#print axioms OFDMISAC.Paper3.Wave.four_psk
#print axioms OFDMISAC.Paper3.Wave.qpsk_gap
