import ThreeTables

/-! # Aperiodic QPSK at N = 3, from the unitary waveforms to both variances -/

namespace OFDMISAC.Paper3.Three
open Finset hiding expect
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (aperiodicACF matEntry idftMatrix)
open OFDMISAC.Paper1.Signal (signal)
open OFDMISAC.Paper2.Ranging (wordMass)
open OFDMISAC.Paper2.Ranging.Example (law symbol)
open OFDMISAC.Paper3.Hoeffding (WA variance)
open OFDMISAC.Paper1.Moments (expect)
noncomputable section

private theorem scaled_moments (f : Word → ℝ) (k m : ℝ)
    (g : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hg : ∀ a b c, k * f ![a,b,c] = g a b c)
    (hm : (∑ a, ∑ b, ∑ c, g a b c) = 64*m) :
    k * expect law f = m ∧
    k^2 * variance law f = (∑ a, ∑ b, ∑ c, (g a b c - m)^2) / 64 := by
  have e : k * expect law f = m := by
    rw [sum_table,← mul_div_assoc]
    simp only [mul_sum,hg,hm]
    ring
  refine ⟨e,?_⟩
  rw [variance, sum_table, ← mul_div_assoc]
  simp only [mul_sum,← mul_pow,mul_sub,e,hg]

theorem candidate_variance :
    expect law (WA law candidate) = 14 ∧ variance law (WA law candidate) = 1 := by
  obtain ⟨_,h,h',_⟩ :=
    L3_3_aacf_qpsk_N2_N3_both_sides_matrix_refutation.2.1
  have e := sum_int WA_U3Star_scaled4
  have v := sum_int (fun a b c => (WA_U3Star_scaled4 a b c - 56)^2)
  rw [h] at e
  rw [h'] at v
  push_cast at e v
  obtain ⟨hm,hv⟩ := scaled_moments (WA law candidate) 4 56
    (fun a b c => (WA_U3Star_scaled4 a b c : ℝ)) candidate_table (by rw [← e]; norm_num)
  rw [← v] at hv
  constructor <;> linarith

theorem fourier_variance :
    expect law (WA law (idftMatrix 3)) = 35/3 ∧
    variance law (WA law (idftMatrix 3)) = 80/27 := by
  obtain ⟨_,_,_,h,h',_⟩ :=
    L3_3_aacf_qpsk_N2_N3_both_sides_matrix_refutation.2.1
  have e := sum_surd WA_F3H_scaled144
  have v := sum_surd (fun a b c =>
    mulZ3 (subZ3 (WA_F3H_scaled144 a b c) (1680,0))
      (subZ3 (WA_F3H_scaled144 a b c) (1680,0)))
  rw [h] at e
  rw [h'] at v
  have hm : toRealZ3 (64 * 1680,0) = 64 * 1680 := by norm_num [toRealZ3]
  have hn : toRealZ3 (1680,0) = 1680 := by norm_num [toRealZ3]
  have hv : toRealZ3 (3932160,0) = 3932160 := by norm_num [toRealZ3]
  rw [hm] at e
  have sub (u v) := (toRealZ3_hom u v).2.1
  have mul (u v) := (toRealZ3_hom u v).2.2
  simp only [hv,mul,sub,hn,← pow_two] at v
  obtain ⟨hmean,hvar⟩ := scaled_moments (WA law (idftMatrix 3)) 144 1680
    (fun a b c => toRealZ3 (WA_F3H_scaled144 a b c)) fourier_table e.symm
  rw [← v] at hvar
  constructor <;> linarith

theorem refutation :
    Paper1.IsUnitaryMatrix 3 candidate ∧
    Paper1.IsUnitaryMatrix 3 (idftMatrix 3) ∧
    variance law (WA law candidate) = 1 ∧
    variance law (WA law (idftMatrix 3)) = 80/27 ∧
    variance law (WA law candidate) < variance law (WA law (idftMatrix 3)) := by
  refine ⟨candidate_unitary,Paper1.L1_2_idft_is_unitary _ (by decide),
    candidate_variance.2,fourier_variance.2,?_⟩
  rw [candidate_variance.2,fourier_variance.2]
  norm_num

end
end OFDMISAC.Paper3.Three

#print axioms OFDMISAC.Paper3.Three.candidate_variance
#print axioms OFDMISAC.Paper3.Three.fourier_variance
#print axioms OFDMISAC.Paper3.Three.refutation
