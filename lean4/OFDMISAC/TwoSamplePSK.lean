import TwoSamplePhase

/-! # All finite PSK orders from four onwards, with exact extrema -/
namespace OFDMISAC.Paper3.Two
open Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix idftMatrix matEntry aperiodicACF)
open OFDMISAC.Paper1.Signal (signal)
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper3.Hoeffding (WA variance variance_two)
noncomputable section
variable {A : Type} [Fintype A] (d : Law A)

open OFDMISAC.Paper1.Ambiguity (character kernel grid_kernel delays)
open OFDMISAC.Paper3.Hoeffding (psk char_pow)
variable {M : ℕ}

lemma unit_radius (h : 0 < M) (i : Fin M) : radius (psk M h) i = 1 := by
  change ‖character i 1‖^2 = 1
  rw [character,Complex.norm_exp]
  simp [Complex.div_re,Complex.mul_re,Complex.mul_im]

lemma unit_moments (h : 0 < M) (k : ℕ) : moment (psk M h) k = 1 := by
  simp only [moment,unit_radius,one_pow,mul_one,(psk M h).sum_one]

lemma vanish (h : 0 < M) (k : ℕ) (hk : 1 ≤ k) (hl : k < M) :
    ∑ a, ((psk M h).p a : ℂ) * (psk M h).sym a ^ k = 0 := by
  have he : (k:ℤ) ∈ delays M := by rw [delays,mem_Ioo]; omega
  have e := grid_kernel le_rfl _ he
  simp only [kernel,one_mul,show (k:ℤ) ≠ 0 from by omega,↓reduceIte] at e
  simp only [psk,char_pow,← mul_sum,e,mul_zero]

lemma psk_silent (h : 4 ≤ M) : Silent (psk M (by omega)) := by
  intro k hk hl f
  simp only [unit_radius,mul_left_comm ((psk M _).p _ : ℂ) (f 1),← mul_sum,
    vanish (by omega : 0 < M) k hk (by omega),mul_zero]

lemma qpsk_gamma : gamma (psk 4 (by decide)) = 1 := by
  have h (a : Fin 4) : (psk 4 (by decide)).sym a ^ 4 = 1 := by
    change character a 1 ^ 4 = 1
    rw [char_pow,character]
    convert Complex.exp_int_mul_two_pi_mul_I (-(a.val:ℤ)) using 2
    push_cast
    ring
  simp only [gamma,h,mul_one,← Complex.ofReal_sum,(psk 4 _).sum_one,Complex.ofReal_one]

def score (M : ℕ) (h : 0 < M) (U : Wave) := variance (psk M h) (WA (psk M h) U)

theorem psk_value (h : 5 ≤ M) (U : Wave) (hu : IsUnitaryMatrix 2 U) :
    score M (by omega) U = xval U ^2 / 2 := by
  have he : gamma (psk M (by omega)) = 0 := vanish _ _ (by decide) (by omega)
  rw [score,formula _ (psk_silent (by omega)) (unit_moments _ _) U hu]
  simp only [unit_moments,he,norm_zero,C0,C2,C4]
  ring

theorem qpsk_value (U : Wave) (hu : IsUnitaryMatrix 2 U) :
    score 4 (by decide) U = 16 * (rel U ^ 2).re^2 := by
  rw [score,formula _ (psk_silent (by decide)) (unit_moments _ _) U hu,phase_lower]
  simp only [unit_moments,qpsk_gamma,norm_one,C0,C2,C4]
  ring

theorem qpsk_extrema :
    score 4 (by decide) 1 = 0 ∧ score 4 (by decide) rotated = 0 ∧
    score 4 (by decide) (idftMatrix 2) = 1 ∧
    ∀ U, IsUnitaryMatrix 2 U → 0 ≤ score 4 (by decide) U ∧ score 4 (by decide) U ≤ 1 := by
  have hi : IsUnitaryMatrix 2 1 := by simp [IsUnitaryMatrix]
  refine ⟨?_,?_,?_,?_⟩
  · rw [qpsk_value _ hi]
    simp [rel]
  · rw [qpsk_value _ rotated_data.1,rotated_data.2.2]
    norm_num
  · rw [qpsk_value _ plain_data.1,plain_data.2.2]
    norm_num [pow_two,Complex.mul_re,Complex.div_re,Complex.div_im]
  intro U hu
  rw [qpsk_value U hu]
  have hx := x_bounds U hu
  have he := (phase_lower U).symm.trans (phase_upper U)
  constructor
  · positivity
  · nlinarith [sq_nonneg (rel U ^ 2).im]

lemma single_carrier (U : Wave) (hu : IsUnitaryMatrix 2 U) :
    xval U = 0 ↔ IsPhasePermutation 2 U := by
  have hp := row_one U hu
  have c (j : Fin 2) : ‖U 0 j‖^2 + ‖U 1 j‖^2 = 1 := by
    have e := congrArg (fun V : Wave => (V j j).re) hu.1
    simpa only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Complex.star_def,
      mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.add_re,
      Complex.ofReal_re,Matrix.one_apply_eq,Complex.one_re] using e
  simp only [xval,mix,p,q,mul_eq_zero,OfNat.ofNat_ne_zero,false_or,
    sq_eq_zero_iff,norm_eq_zero] at hp ⊢
  have one (z : ℂ) (h : ‖z‖^2 = 1) : ‖z‖=1 := by nlinarith [norm_nonneg z]
  constructor
  · rintro (h|h)
    · have e1 : ‖U 0 1‖ = 1 := one _ (by rw [h,norm_zero] at hp; linarith)
      have e2 : ‖U 1 0‖ = 1 := one _ (by simpa [h] using c 0)
      have e3 : U 1 1 = 0 := by
        have e := c 1
        rw [e1] at e
        exact norm_eq_zero.mp (by nlinarith)
      refine ⟨Equiv.swap 0 1,fun j => ?_⟩
      fin_cases j <;> simp [h,e1,e2,e3]
    · have e1 : ‖U 0 0‖ = 1 := one _ (by rw [h,norm_zero] at hp; linarith)
      have e2 : ‖U 1 1‖ = 1 := one _ (by simpa [h] using c 1)
      have e3 : U 1 0 = 0 := by
        have e := c 0
        rw [e1] at e
        exact norm_eq_zero.mp (by nlinarith)
      refine ⟨Equiv.refl _,fun j => ?_⟩
      fin_cases j <;> simp [h,e1,e2,e3]
  rintro ⟨σ,hσ⟩
  by_cases he : 0=σ 0
  · exact Or.inr ((hσ 1).2 _ (by rw [he]; exact σ.injective.ne (by decide)))
  · exact Or.inl ((hσ 0).2 _ he)

theorem psk_extrema (h : 5 ≤ M) (U : Wave) (hu : IsUnitaryMatrix 2 U) :
    (0 ≤ score M (by omega) U ∧ score M (by omega) U ≤ 1/2) ∧
    (score M (by omega) U = 0 ↔ IsPhasePermutation 2 U) ∧
    (score M (by omega) U = 1/2 ↔ p U = 1/2) := by
  rw [psk_value h U hu,← single_carrier U hu,← balanced_iff U hu]
  have hx := x_bounds U hu
  refine ⟨⟨by positivity,by nlinarith⟩,?_,?_⟩
  · constructor <;> intro he <;> nlinarith
  · constructor <;> intro he <;> nlinarith

end
end OFDMISAC.Paper3.Two
#print axioms OFDMISAC.Paper3.Two.psk_value
#print axioms OFDMISAC.Paper3.Two.qpsk_value
#print axioms OFDMISAC.Paper3.Two.qpsk_extrema
#print axioms OFDMISAC.Paper3.Two.psk_extrema
