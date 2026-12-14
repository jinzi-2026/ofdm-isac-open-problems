import RangingTarget

/-! # Uniform two-ring QPSK

Words have a fixed finite sample space even as the small radius tends
to zero. The Boolean coordinate distinguishes the two rings.
-/

namespace OFDMISAC.Paper2.Ranging.Rings
open Finset
noncomputable section

abbrev Letter := Bool × Fin 4
abbrev Word (N : ℕ) := Fin N → Letter

def radius (e : ℝ) (b : Bool) := if b then (1 : ℝ) else e

def raw (e : ℝ) (i : Letter) : ℂ := (radius e i.1 : ℂ) * Example.symbol i.2

def scale (e : ℝ) := Real.sqrt (2 / (1 + e^2))

lemma scale_pos (e : ℝ) : 0 < scale e := by unfold scale; positivity

lemma scale_sq (e : ℝ) : scale e ^ 2 = 2 / (1 + e^2) :=
  Real.sq_sqrt (by positivity)

def law (e : ℝ) : Law Letter where
  sym i := (scale e : ℂ) * raw e i
  p _ := 1/8
  nonneg _ := by norm_num
  sum_one := by norm_num [Letter]

lemma phase_norm (j : Fin 4) : ‖Example.symbol j‖ = 1 := by
  nlinarith [Example.norm_symbol j, norm_nonneg (Example.symbol j)]

lemma raw_norm {e : ℝ} (he : 0 ≤ e) (i : Letter) : ‖raw e i‖ = radius e i.1 := by
  have h : 0 ≤ radius e i.1 := by unfold radius; split <;> positivity
  rw [raw, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]

lemma raw_ne {e : ℝ} (he : 0 < e) (i : Letter) : raw e i ≠ 0 := by
  apply norm_pos_iff.mp
  rw [raw_norm he.le]
  unfold radius
  split <;> positivity

lemma sym_norm {e : ℝ} (he : 0 ≤ e) (i : Letter) :
    ‖(law e).sym i‖ = scale e * radius e i.1 := by
  rw [law, norm_mul, raw_norm he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (scale_pos e)]

theorem eight_points {e : ℝ} (he : 0 < e) (hu : e < 1) :
    Function.Injective (law e).sym ∧ Fintype.card Letter = 8 ∧ ∀ i, (law e).p i = 1/8 := by
  refine ⟨?_, by norm_num [Letter], fun i => rfl⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have h1 := congrArg norm h
  rw [sym_norm he.le, sym_norm he.le] at h1
  have hr := mul_left_cancel₀ (scale_pos e).ne' h1
  have hij : i = j := by
    cases i <;> cases j <;> simp [radius] at hr ⊢ <;> linarith
  subst j
  have h2 : (scale e : ℂ) ≠ 0 := by exact_mod_cast (scale_pos e).ne'
  have h3 : (radius e i : ℂ) ≠ 0 := by
    have ht : 0 < radius e i := by unfold radius; split <;> positivity
    exact_mod_cast ht.ne'
  have h4 : Example.symbol u = Example.symbol v :=
    mul_left_cancel₀ h3 (mul_left_cancel₀ h2 h)
  rw [Example.uniform_qpsk.1 h4]

theorem fourth_moment {e : ℝ} (he : 0 < e) :
    ∑ i, (law e).p i * ‖(law e).sym i‖^4 = twoRingKurtosis e := by
  simp_rw [sym_norm he.le]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have h4 : scale e ^ 4 = (2 / (1 + e^2)) ^ 2 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, scale_sq]
  norm_num [law, radius, mul_pow, h4, twoRingKurtosis]
  field_simp
  ring

theorem admissible {e : ℝ} (he : 0 < e) : Admissible (law e) := by
  have hp := Example.qpsk_admissible
  constructor
  · intro i
    exact mul_ne_zero (by exact_mod_cast (scale_pos e).ne' : (scale e : ℂ) ≠ 0) (raw_ne he i)
  · simp_rw [sym_norm he.le]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [law, radius, mul_pow, scale_sq]
    field_simp
    ring
  · rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun b _ => ?_
    have h := hp.centered
    simp only [Example.law, ← mul_sum] at h
    have hz : ∑ j, Example.symbol j = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
    simp only [law, raw, ← mul_sum, hz, mul_zero]
  · rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun b _ => ?_
    have h := hp.second
    simp only [Example.law, ← mul_sum] at h
    have hz : ∑ j, Example.symbol j^2 = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
    simp only [law, raw, mul_pow, ← mul_sum, hz, mul_zero]
  · obtain ⟨p,hp'⟩ := hp.central
    refine ⟨Equiv.prodCongr (Equiv.refl _) p, ?_⟩
    rintro ⟨b,i⟩
    have h : Example.symbol (p i) = - Example.symbol i := (hp' i).1
    exact ⟨by simp [law, raw, h],rfl⟩
  · rw [fourth_moment he]
    unfold twoRingKurtosis
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos he]

end
end OFDMISAC.Paper2.Ranging.Rings

#print axioms OFDMISAC.Paper2.Ranging.Rings.eight_points
#print axioms OFDMISAC.Paper2.Ranging.Rings.fourth_moment
#print axioms OFDMISAC.Paper2.Ranging.Rings.admissible
