import QPSKSpectrum
import QPSKWords

/-! # The Fisher matrix and acceptance test for the Walsh example -/

namespace OFDMISAC.Paper2.Ranging.Example
open Finset
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section

def design := single 5 2 0 1 0

private def J (W a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4*Real.pi^2*b, 0, -2*Real.pi*a;
     0, W, 0;
     -2*Real.pi*a, 0, W]

set_option maxHeartbeats 1400000 in
private lemma representation (w : Fin 5 → ℝ) :
    fisher design w = J (∑ n, w n) (∑ n, w n * grid n) (∑ n, w n * grid n ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fisher, design, single, gradReSignal, gradImSignal, J, Fin.sum_univ_succ]
  all_goals ring

private lemma ref_eq : reference design = J 5 2 (6/5) := by
  rw [reference, representation]
  norm_num +decide [grid, Fin.sum_univ_succ]

private def refInv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![5/(8*Real.pi^2), 0, 1/(2*Real.pi);
     0, 1/5, 0;
     1/(2*Real.pi), 0, 3/5]

private lemma ref_inv_left : refInv * reference design = 1 := by
  have hp := Real.pi_pos
  rw [ref_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num +decide [Matrix.mul_apply, Matrix.one_apply, J, refInv, Fin.sum_univ_succ]
  all_goals field_simp
  all_goals ring

theorem reference_unit : IsUnit (reference design) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have e := congrArg Matrix.det ref_inv_left
  rw [Matrix.det_mul, Matrix.det_one] at e
  rw [isUnit_iff_ne_zero]
  intro h
  rw [h, mul_zero] at e
  exact zero_ne_one e

theorem base_cost : cost design (fun _ => 1) = 5/(8*Real.pi^2) := by
  rw [design, single_cost]
  change (reference design)⁻¹ 0 0 = _
  rw [Matrix.inv_eq_left_inv ref_inv_left]
  rfl

def w1 : Fin 5 → ℝ := ![5/2, 1/2, 1/2, 1, 1/2]

private lemma inv_special : (fisher design w1)⁻¹ =
    !![125/(221*Real.pi^2), 0, 65/(221*Real.pi);
       0, 1/5, 0;
       65/(221*Real.pi), 0, 78/221] := by
  apply Matrix.inv_eq_left_inv
  have hp := Real.pi_pos
  rw [representation]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num +decide [Matrix.mul_apply, Matrix.one_apply, J, grid, w1, Fin.sum_univ_succ]
  all_goals field_simp
  all_goals ring

theorem special_cost : cost design w1 = (200/221) * cost design (fun _ => 1) := by
  rw [base_cost, design, single_cost]
  change (fisher design w1)⁻¹ 0 0 = _
  rw [inv_special]
  simp
  ring

private lemma specialize_Z (w : Fin 5 → ℝ) (x y : ℝ)
    (hW : ∑ n, w n = 5)
    (ha : ∑ n, w n * grid n = 2 + x)
    (hb : ∑ n, w n * grid n ^ 2 = 6/5 + y) :
    perturbation design w = Z x y := by
  unfold perturbation
  rw [Matrix.inv_eq_left_inv ref_inv_left, ref_eq, representation, hW, ha, hb]
  have hp := Real.pi_pos
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num +decide [refInv, Matrix.mul_apply, Matrix.sub_apply, J, Z, Fin.sum_univ_succ]
  all_goals field_simp
  all_goals ring

theorem special_Z : perturbation design w1 = Z (-(7/10)) (-(21/50)) := by
  apply specialize_Z <;> norm_num +decide [w1, grid, Fin.sum_univ_succ]

private def stateOK (s : QPSK4) : Bool :=
  decide (w4Vec s 0 + w4Vec s 1 + w4Vec s 2 + w4Vec s 3 + w4Vec s 4 = 20) &&
  (!(isUnperturbed s) || !(isW1 s)) &&
  (isUnperturbed s || isW1 s || colNormGtOneCert s)

set_option maxHeartbeats 1500000 in
private lemma all_ok (s : QPSK4) : stateOK s = true := by
  have h (f : Fin 4 → ℕ) : (∑ a, f a) = sumFin4 f := by
    simp [Fin.sum_univ_succ, sumFin4, add_assoc]
  have q : sumQPSK4 (fun x => if stateOK x then 0 else 1) = 0 := by decide
  have t : (∑ x : QPSK4, if stateOK x then (0 : ℕ) else 1) = 0 := by
    simp only [Fintype.sum_prod_type, h]
    exact q
  have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp t s (mem_univ _)
  by_contra hn
  simp [hn] at e

private lemma total_four (s : QPSK4) :
    w4Vec s 0 + w4Vec s 1 + w4Vec s 2 + w4Vec s 3 + w4Vec s 4 = 20 := by
  have h := all_ok s
  simp only [stateOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

private lemma sum5 (f : Fin 5 → ℝ) :
    (∑ n, f n) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  rfl

theorem perturbation_table (s : QPSK4) :
    perturbation design (profile s) = Z ((dS1_20 s : ℝ)/20) ((dS2_100 s : ℝ)/100) := by
  apply specialize_Z
  · have h : (w4Vec s 0 : ℝ) + w4Vec s 1 + w4Vec s 2 + w4Vec s 3 + w4Vec s 4 = 20 := by
      exact_mod_cast total_four s
    rw [sum5]
    unfold profile
    linarith
  · rw [sum5]
    norm_num [profile, grid, dS1_20]
    ring
  · rw [sum5]
    norm_num [profile, grid, dS2_100]
    ring

private lemma flat_profile {s : QPSK4} (hs : isUnperturbed s = true) :
    profile s = fun _ => 1 := by
  simp only [isUnperturbed, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := hs
  funext i
  have h : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  rcases h i with rfl | rfl | rfl | rfl | rfl <;> norm_num [profile, h0, h1, h2, h3, h4]

private lemma second_profile {s : QPSK4} (hs : isW1 s = true) :
    profile s = w1 := by
  simp only [isW1, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := hs
  funext i
  have h : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  have g0 : w1 0 = 5 / 2 := rfl
  have g1 : w1 1 = 1 / 2 := rfl
  have g2 : w1 2 = 1 / 2 := rfl
  have g3 : w1 3 = 1 := rfl
  have g4 : w1 4 = 1 / 2 := rfl
  rcases h i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [profile, h0, h1, h2, h3, h4, g0, g1, g2, g3, g4]

private lemma classify : ∀ s : QPSK4,
    (isUnperturbed s = true → isW1 s = false) ∧
    (isUnperturbed s = false → isW1 s = false → colNormGtOneCert s = true) := by
  intro s
  have h := all_ok s
  constructor
  · intro hu
    simp [stateOK, hu] at h
    exact h.2
  · intro h0 h1
    simp [stateOK, h0, h1] at h
    exact h.2

theorem flat_accepted {ρ : ℝ} (hρ : 0 < ρ) :
    accepted design ρ (fun _ => 1) = true := by
  rw [accepted_iff]
  change ‖(reference design)⁻¹ * (reference design - reference design)‖ < ρ
  simpa using hρ

theorem accept_profile {ρ : ℝ} (hr : z1 < ρ) (hu : ρ < 1) (s : QPSK4) :
    accepted design ρ (profile s) = (isUnperturbed s || isW1 s) := by
  by_cases h : isUnperturbed s = true
  · rw [flat_profile h, flat_accepted (z1_range.1.trans hr), h]
    rfl
  by_cases h' : isW1 s = true
  · rw [second_profile h', h', Bool.or_true, accepted_iff]
    change ‖perturbation design w1‖ < ρ
    rw [special_Z]
    exact lt_of_le_of_lt inside hr
  have hc := (classify s).2 (Bool.eq_false_iff.mpr h) (Bool.eq_false_iff.mpr h')
  have hh := L2_3_qpsk_N5_truncation_paradox.2.2.2.2.2.2.2.2 s hc
  have hn : 1 < ‖perturbation design (profile s)‖ := by
    rw [perturbation_table]
    exact outside _ _ hh
  rw [Bool.eq_false_iff.mpr h, Bool.eq_false_iff.mpr h', Bool.false_or, Bool.eq_false_iff, ne_eq, accepted_iff]
  exact not_lt_of_ge (hu.trans hn).le
/-- The conditioning set has 384 words and the conditional numerator includes
the corresponding 256 flat and 128 non-flat contributions, each with weight 1/1024. -/
theorem accepted_average {ρ : ℝ} (hr : z1 < ρ) (hu : ρ < 1)
    (g : (Fin 5 → ℝ) → ℝ) :
    average law U (fun w => if accepted design ρ w then g w else 0) =
      (64 * g (fun _ => 1) + 32 * g w1) / 256 := by
  rw [block_average]
  have eq (s : QPSK4) :
      (if accepted design ρ (profile s) then g (profile s) else 0) =
      (if isUnperturbed s then (1 : ℝ) else 0) * g (fun _ => 1) +
      (if isW1 s then (1 : ℝ) else 0) * g w1 := by
    rw [accept_profile hr hu]
    by_cases h : isUnperturbed s = true
    · have hx := (classify s).1 h
      simp [h, hx, flat_profile h]
    · by_cases he : isW1 s = true
      · simp [h, he, second_profile he]
      · simp [h, he]
  simp_rw [eq]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, counts.1, counts.2]

/-- The exact conditional probability and conditional means in Theorem R1b. -/
theorem truncation_paradox {ρ : ℝ} (hr : z1 < ρ) (hu : ρ < 1) :
    Admissible law ∧ Paper1.IsUnitaryMatrix 5 U ∧
    probability design law ρ (Paper1.idftMatrix 5) = 1 ∧
    probability design law ρ U = 3/8 ∧
    objective design law ρ (Paper1.idftMatrix 5) = 5/(8*Real.pi^2) ∧
    objective design law ρ U = (214/221) * objective design law ρ (Paper1.idftMatrix 5) ∧
    objective design law ρ U < objective design law ρ (Paper1.idftMatrix 5) := by
  have ha := flat_accepted (z1_range.1.trans hr)
  have h0 : probability design law ρ (Paper1.idftMatrix 5) = 1 := by
    rw [probability, ofdm_average]
    simp [ha]
  have h1 : probability design law ρ U = 3/8 := by
    unfold probability
    rw [accepted_average hr hu (fun _ => 1)]
    norm_num
  have hv : objective design law ρ (Paper1.idftMatrix 5) = 5/(8*Real.pi^2) := by
    rw [objective, h0, div_one, numerator, ofdm_average]
    simp [ha, base_cost]
  have he : objective design law ρ U =
      (214/221) * objective design law ρ (Paper1.idftMatrix 5) := by
    rw [hv, objective, h1, numerator, accepted_average hr hu, special_cost, base_cost]
    ring
  refine ⟨qpsk_admissible, U_unitary, h0, h1, hv, he, ?_⟩
  rw [he, hv]
  exact mul_lt_of_lt_one_left (by positivity) (by norm_num)

theorem refutes_comparison {ρ : ℝ} (hr : z1 < ρ) (hu : ρ < 1) :
    ¬ comparison design law ρ U := by
  obtain ⟨_, _, h0, h1, _, _, hlt⟩ := truncation_paradox hr hu
  intro h
  exact (not_le.mpr hlt) (h (by rw [h1]; norm_num)
    (by rw [h0]; norm_num))

theorem counterexample_exists :
    ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ Admissible law ∧ Paper1.IsUnitaryMatrix 5 U ∧
      ¬ comparison design law ρ U := by
  obtain ⟨ρ, h, h'⟩ := exists_between z1_range.2
  exact ⟨ρ, z1_range.1.trans h, h', qpsk_admissible, U_unitary, refutes_comparison h h'⟩

end
end OFDMISAC.Paper2.Ranging.Example

#print axioms OFDMISAC.Paper2.Ranging.Example.accepted_average
#print axioms OFDMISAC.Paper2.Ranging.Example.truncation_paradox
#print axioms OFDMISAC.Paper2.Ranging.Example.refutes_comparison
#print axioms OFDMISAC.Paper2.Ranging.Example.counterexample_exists
#print axioms OFDMISAC.Paper2.Ranging.Example.reference_unit
#print axioms OFDMISAC.Paper2.Ranging.Example.base_cost
#print axioms OFDMISAC.Paper2.Ranging.Example.special_cost
#print axioms OFDMISAC.Paper2.Ranging.Example.perturbation_table
#print axioms OFDMISAC.Paper2.Ranging.Example.accept_profile
