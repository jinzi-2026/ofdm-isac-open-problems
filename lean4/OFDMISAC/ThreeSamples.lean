import QPSKWords
import QuarticLayers
import Paper3_VISMLComplete

/-! # Exact three-sample aperiodic energy and QPSK expectation -/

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

abbrev Wave := Matrix (Fin 3) (Fin 3) ℂ
abbrev Word := Fin 3 → Fin 4

def energy (a b c : ℂ) :=
  (‖a‖^2 + ‖b‖^2 + ‖c‖^2)^2 +
    2 * (‖b * conj a + c * conj b‖^2 + ‖c * conj a‖^2)

theorem energy_eq (U : Wave) (x : Word) :
    WA law U x =
      energy (signal law U x 0) (signal law U x 1) (signal law U x 2) := by
  have h : Icc 1 (3-1 : ℕ) = {1,2} := by decide
  have h0 (u : ℕ → ℂ) :
      aperiodicACF 3 u 0 = ((‖u 0‖^2 + ‖u 1‖^2 + ‖u 2‖^2 : ℝ) : ℂ) := by
    simp [aperiodicACF, sum_range_succ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [WA,h,h0,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  norm_num [energy,aperiodicACF,sum_range_succ]
  ring

lemma scale_energy (t : ℝ) (a b c : ℂ) :
    energy (t*a) (t*b) (t*c) = t^4 * energy a b c := by
  have h (u v : ℂ) : (t : ℂ)*u * conj (t*v) = (t:ℂ)^2 * (u * conj v) := by
    rw [map_mul,Complex.conj_ofReal]
    ring
  simp only [energy,h,← mul_add,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    mul_pow, sq_abs, ← pow_mul]
  ring

lemma sample (U : Wave) (x : Word) (i : Fin 3) :
    signal law U x i.val =
      U i 0 * symbol (x 0) + U i 1 * symbol (x 1) + U i 2 * symbol (x 2) := by
  rw [signal,Fin.sum_univ_three]
  simp [matEntry,law]

lemma symbol_re (a : Fin 4) : (symbol a).re = qpskReZ a := by
  fin_cases a <;> norm_num [symbol,Paper2.qpskRe,qpskReZ]

lemma symbol_im (a : Fin 4) : (symbol a).im = qpskImZ a := by
  fin_cases a <;> norm_num [symbol,Paper2.qpskIm,qpskImZ]

def triples : Word ≃ (Fin 4 × Fin 4 × Fin 4) where
  toFun x := (x 0,x 1,x 2)
  invFun y := ![y.1,y.2.1,y.2.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

lemma sum_table (f : Word → ℝ) :
    expect law f = (∑ a, ∑ b, ∑ c, f ![a,b,c]) / 64 := by
  have h (x : Word) : wordMass law x = 1/64 := by norm_num [wordMass,law]
  unfold expect
  simp_rw [h]
  rw [← mul_sum,← Equiv.sum_comp triples.symm f,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change 1/64 * (∑ a, ∑ b, ∑ c, f ![a,b,c]) = _
  ring

lemma sum_int (f : Fin 4 → Fin 4 → Fin 4 → ℤ) :
    (sumQPSK3 f : ℝ) = ∑ a, ∑ b, ∑ c, (f a b c : ℝ) := by
  have h (g : Fin 4 → ℤ) : (sumFin4 g : ℝ) = ∑ i, (g i : ℝ) := by
    simp [sumFin4,Fin.sum_univ_succ]
    ring
  simp only [sumQPSK3,h]

lemma sum_surd (f : Fin 4 → Fin 4 → Fin 4 → ℤ × ℤ) :
    toRealZ3 (sumQPSK3_Z3 f) = ∑ a, ∑ b, ∑ c, toRealZ3 (f a b c) := by
  simp only [toRealZ3,sumQPSK3_Z3,sum_int,sum_add_distrib,sum_mul]

#print axioms OFDMISAC.Paper3.Three.energy_eq
#print axioms OFDMISAC.Paper3.Three.sum_table

end
end OFDMISAC.Paper3.Three
