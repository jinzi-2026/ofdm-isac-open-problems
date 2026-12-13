import Paper1_CPFreeComplete
import Paper3_VISMLComplete

/-!
# Actual finite-sample P-ACF moment criterion

The sample space is the full Cartesian product of a finite constellation, with
equal weight on each word. A symbol table may repeat values. The proof takes
a first-order projection directly, without using pacfVarTotal.
-/

namespace OFDMISAC.Paper3.FinitePACF

open Finset
open scoped Matrix
noncomputable section

variable {A : Type} [Fintype A] [Nonempty A] {N : ℕ}

def avg {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card X : ℝ)

def variance {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  avg (fun x => (f x - avg f) ^ 2)

private lemma avg_const {X : Type} [Fintype X] [Nonempty X] (c : ℝ) :
    avg (fun _ : X => c) = c := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [avg, h, mul_comm]

private lemma avg_add {X : Type} [Fintype X] (f g : X → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

private lemma avg_sub {X : Type} [Fintype X] (f g : X → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

private lemma avg_mul {X : Type} [Fintype X] (r : ℝ) (f : X → ℝ) :
    avg (fun x => r * f x) = r * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

private lemma avg_sum {X I : Type} [Fintype X] [Fintype I] (f : I → X → ℝ) :
    avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, ← sum_mul]

private lemma avg_perm {X : Type} [Fintype X] (e : Equiv.Perm X) (f : X → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp e f]

private def swapSymbol (k : Fin N) : Equiv.Perm ((Fin N → A) × A) :=
  Equiv.mk (fun p => (Function.update p.1 k p.2, p.1 k))
    (fun p => (Function.update p.1 k p.2, p.1 k))
    (by intro p; simp)
    (by intro p; simp)

/-- Averaging over an independently resampled coordinate preserves the uniform law. -/
private lemma resample (k : Fin N) (f : (Fin N → A) → ℝ) :
    avg f = avg (fun x : Fin N → A => avg (fun a => f (Function.update x k a))) := by
  have h := Equiv.sum_comp (swapSymbol (A := A) k) (fun p => f p.1)
  simp only [Fintype.sum_prod_type, swapSymbol, Equiv.coe_fn_mk, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum] at h
  have hA : (Fintype.card A : ℝ) ≠ 0 := by positivity
  unfold avg
  simp only [div_eq_mul_inv, ← sum_mul, h]
  field_simp

private lemma avg_at (k : Fin N) (f : A → ℝ) :
    avg (fun x : Fin N → A => f (x k)) = avg f := by
  rw [resample k]
  simp only [Function.update_self, avg_const]

def radius (s : A → ℂ) (a : A) : ℝ := ‖s a‖ ^ 2
def moment (s : A → ℂ) (p : ℕ) := avg (fun a => radius s a ^ p)

def output (s : A → ℂ) (V : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → A) :=
  ∑ i, ‖∑ k, V i k * s (x k)‖ ^ 4

private lemma cnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma four_phase (r z : ℂ) :
    ‖r + z‖ ^ 4 + ‖r + Complex.I * z‖ ^ 4 + ‖r + -z‖ ^ 4 + ‖r + -(Complex.I * z)‖ ^ 4 =
    4 * (‖r‖ ^ 4 + 4 * ‖r‖ ^ 2 * ‖z‖ ^ 2 + ‖z‖ ^ 4) := by
  simp only [show (4 : ℕ) = 2 * 2 by decide, pow_mul, cnorm, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_mul_re, Complex.I_mul_im]
  ring

private lemma two_phase (r z : ℂ) :
    ‖r + z‖ ^ 2 + ‖r + -z‖ ^ 2 = 2 * (‖r‖ ^ 2 + ‖z‖ ^ 2) := by
  simp only [cnorm, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
  ring

variable (s : A → ℂ) (ρ : Equiv.Perm A)
    (rot : ∀ a, s (ρ a) = Complex.I * s a)
    (power : avg (radius s) = 1)

include rot power in
private lemma average_two (r c : ℂ) :
    avg (fun a => ‖r + c * s a‖ ^ 2) = ‖r‖ ^ 2 + ‖c‖ ^ 2 := by
  have h := avg_perm (ρ.trans ρ) (fun a => ‖r + c * s a‖ ^ 2)
  simp only [Equiv.trans_apply, rot, ← mul_assoc Complex.I, Complex.I_mul_I, neg_one_mul,
    mul_neg] at h
  have h2 : avg (fun a => ‖r + c * s a‖ ^ 2 + ‖r + -(c * s a)‖ ^ 2) =
      avg (fun a => 2 * (‖r‖ ^ 2 + ‖c‖ ^ 2 * radius s a)) := by
    congr 1
    funext a
    rw [two_phase, norm_mul, mul_pow]
    rfl
  rw [avg_add, h, avg_mul, avg_add, avg_const, avg_mul, power] at h2
  linarith

omit [Fintype A] [Nonempty A] in
private lemma split_sum (v : Fin N → ℂ) (B : Finset (Fin N)) (k : Fin N) (hk : k ∈ B)
    (x : Fin N → A) (a : A) :
    (∑ j ∈ B, v j * s (Function.update x k a j)) =
      (∑ j ∈ B.erase k, v j * s (x j)) + v k * s a := by
  rw [← sum_erase_add _ _ hk, Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

include rot power in
private lemma residual_energy (v : Fin N → ℂ) (B : Finset (Fin N)) :
    avg (fun x : Fin N → A => ‖∑ j ∈ B, v j * s (x j)‖ ^ 2) =
      ∑ j ∈ B, ‖v j‖ ^ 2 := by
  induction B using Finset.induction_on with
  | empty => simp [avg]
  | @insert k B hk ih =>
    rw [resample k]
    simp only [split_sum s v _ k (mem_insert_self k B), erase_insert hk,
      average_two s ρ rot power, avg_add, ih, avg_const, sum_insert hk]
    exact add_comm _ _

omit [Nonempty A] in
include rot in
private lemma average_four (r c : ℂ) (t : A → ℝ) (ht : avg t = 0)
    (hi : ∀ a, t (ρ a) = t a) :
    avg (fun a => t a * ‖r + c * s a‖ ^ 4) =
      4 * ‖c‖ ^ 2 * avg (fun a => t a * radius s a) * ‖r‖ ^ 2 +
      ‖c‖ ^ 4 * avg (fun a => t a * radius s a ^ 2) := by
  let F := fun a => t a * ‖r + c * s a‖ ^ 4
  have h : avg (fun a => F a + F (ρ a) + F (ρ (ρ a)) + F (ρ (ρ (ρ a)))) = 4 * avg F := by
    simp only [avg_add]
    have h₂ : (avg fun a => F (ρ (ρ a))) = avg F := avg_perm (ρ.trans ρ) F
    have h₃ : (avg fun a => F (ρ (ρ (ρ a)))) = avg F := avg_perm ((ρ.trans ρ).trans ρ) F
    rw [avg_perm ρ F, h₂, h₃]
    ring
  have he : (fun a => F a + F (ρ a) + F (ρ (ρ a)) + F (ρ (ρ (ρ a)))) =
      fun a => (4 * ‖r‖ ^ 4) * t a + (16 * ‖c‖ ^ 2 * ‖r‖ ^ 2) * (t a * radius s a) +
        (4 * ‖c‖ ^ 4) * (t a * radius s a ^ 2) := by
    funext a
    have hz := four_phase r (c * s a)
    have heq : c * (Complex.I * s a) = Complex.I * (c * s a) := by ring
    simp only [F, hi, rot, ← mul_assoc Complex.I, Complex.I_mul_I, neg_one_mul,
      mul_neg, heq, radius]
    rw [norm_mul, ← mul_assoc Complex.I c] at hz
    linear_combination (t a) * hz
  rw [he, avg_add, avg_add, avg_mul, avg_mul, avg_mul, ht] at h
  unfold F at h
  linarith

include rot power in
private lemma row_projection (v : Fin N → ℂ) (hv : ∑ j, ‖v j‖ ^ 2 = 1)
    (k : Fin N) (t : A → ℝ) (ht : avg t = 0) (hi : ∀ a, t (ρ a) = t a) :
    avg (fun x : Fin N → A => t (x k) * ‖∑ j, v j * s (x j)‖ ^ 4) =
      4 * ‖v k‖ ^ 2 * avg (fun a => t a * radius s a) * (1 - ‖v k‖ ^ 2) +
      ‖v k‖ ^ 4 * avg (fun a => t a * radius s a ^ 2) := by
  rw [resample k]
  simp only [Function.update_self, split_sum s v _ k (mem_univ k),
    average_four s ρ rot _ _ t ht hi, avg_add, avg_const, avg_mul,
    residual_energy s ρ rot power]
  rw [sum_erase_eq_sub (mem_univ k), hv]

private lemma row_energy (V : Matrix (Fin N) (Fin N) ℂ) (hV : IsUnitaryMatrix N V)
    (i : Fin N) : ∑ k, ‖V i k‖ ^ 2 = 1 := by
  have hd := congrArg Complex.re (congr_fun (congr_fun hV.2 i) i)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.re_sum] at hd
  refine Eq.trans (Finset.sum_congr rfl ?_) hd
  intro n _
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma column_energy (V : Matrix (Fin N) (Fin N) ℂ) (hV : IsUnitaryMatrix N V)
    (i : Fin N) : ∑ k, ‖V k i‖ ^ 2 = 1 := by
  have hd := congrArg Complex.re (congr_fun (congr_fun hV.1 i) i)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.re_sum] at hd
  refine Eq.trans (Finset.sum_congr rfl ?_) hd
  intro n _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

def score (q : ℝ) (a : A) : ℝ :=
  q * (radius s a ^ 2 - moment s 2) + (4 * (1 - q)) * (radius s a - 1)

include power in
private lemma score_centered (q : ℝ) : avg (score s q) = 0 := by
  unfold score moment
  rw [avg_add, avg_mul, avg_mul, avg_sub, avg_sub, avg_const, avg_const, power]
  ring

include rot power in
private lemma projection (V : Matrix (Fin N) (Fin N) ℂ) (hV : IsUnitaryMatrix N V)
    (k : Fin N) :
    let t := score s (invQ N V k)
    avg (fun x : Fin N → A => t (x k) * output s V x) = avg (fun a => (t a)^2) := by
  let t := score s (invQ N V k)
  have ht : avg t = 0 := score_centered s power _
  have hi : ∀ a, t (ρ a) = t a := by
    intro a
    simp [t, score, radius, rot]
  let u := avg (fun a => t a * radius s a)
  let w := avg (fun a => t a * radius s a ^ 2)
  have he : (fun a => (t a)^2) = fun a => invQ N V k * (t a * radius s a ^ 2) +
      (4 * (1 - invQ N V k)) * (t a * radius s a) -
      (invQ N V k * moment s 2 + 4 * (1 - invQ N V k)) * t a := by
    funext a
    unfold t score
    ring
  change avg (fun x : Fin N → A => t (x k) * output s V x) = avg (fun a => (t a)^2)
  rw [he, avg_sub, avg_add, avg_mul, avg_mul, avg_mul, ht]
  unfold output
  simp only [mul_sum]
  rw [avg_sum (fun i (x : Fin N → A) => t (x k) * ‖∑ j, V i j * s (x j)‖ ^ 4)]
  have hr : (∑ i, avg (fun x : Fin N → A => t (x k) * ‖∑ j, V i j * s (x j)‖ ^ 4)) =
      ∑ i, (‖V i k‖ ^ 2 * (4 * u) + ‖V i k‖ ^ 4 * (w - 4 * u)) := by
    refine sum_congr rfl fun i _ => ?_
    rw [row_projection s ρ rot power (fun j => V i j) (row_energy V hV i) k t ht hi]
    unfold u w
    ring
  rw [hr, sum_add_distrib, ← sum_mul, ← sum_mul, column_energy _ hV, ← invQ]
  unfold u w
  ring

private lemma orthogonal {i j : Fin N} (hne : i ≠ j)
    (f g : A → ℝ) (hf : avg f = 0) :
    avg (fun x : Fin N → A => f (x i) * g (x j)) = 0 := by
  rw [resample i]
  simp only [Function.update_self, Function.update_of_ne hne.symm]
  have h (b : A) : avg (fun a => f a * g b) = 0 := by
    simp_rw [mul_comm (f _) (g b)]
    rw [avg_mul, hf, mul_zero]
  simp only [h, avg_const]

def additive (q : Fin N → ℝ) (x : Fin N → A) := ∑ k, score s (q k) (x k)

include power in
private lemma additive_centered (q : Fin N → ℝ) : avg (additive s q) = 0 := by
  unfold additive
  rw [avg_sum (fun i (x : Fin N → A) => score s (q i) (x i))]
  exact sum_eq_zero fun i _ => (avg_at i _).trans (score_centered s power _)

include power in
private lemma additive_sq (q : Fin N → ℝ) :
    avg (fun x => (additive s q x)^2) = ∑ i, avg (fun a => score s (q i) a ^ 2) := by
  unfold additive
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [avg_sum (fun i (x : Fin N → A) => ∑ j, score s (q i) (x i) * score s (q j) (x j))]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_sum (fun j (x : Fin N → A) => score s (q i) (x i) * score s (q j) (x j)),
    sum_eq_single i]
  · exact avg_at i (fun a => score s (q i) a * score s (q i) a)
  · intro j _ h
    exact orthogonal h.symm _ _ (score_centered s power _)
  · simp

include rot power in
private lemma first_order_bound (V : Matrix (Fin N) (Fin N) ℂ) (hV : IsUnitaryMatrix N V) :
    (∑ i, avg (fun a => score s (invQ N V i) a ^ 2)) ≤ variance (output s V) := by
  let q := invQ N V
  let F := output s V
  let T := additive s q
  have hproj : avg (fun x => T x * F x) = avg (fun x => T x ^ 2) := by
    rw [show avg (fun x => T x ^ 2) = _ from additive_sq s power q]
    unfold T additive
    simp only [sum_mul]
    rw [avg_sum (fun i (x : Fin N → A) => score s (q i) (x i) * F x)]
    exact sum_congr rfl fun k _ => projection s ρ rot power V hV k
  have hnn : 0 ≤ avg (fun x => (F x - avg F) ^ 2 - 2 * (T x * F x) +
      (2 * avg F) * T x + T x ^ 2) := by
    rw [avg]
    refine div_nonneg (sum_nonneg fun x _ => ?_) (by positivity)
    nlinarith only [sq_nonneg (F x - avg F - T x)]
  have h0 : avg T = 0 := additive_centered s power q
  rw [avg_add, avg_add, avg_sub, avg_mul, avg_mul, h0, hproj] at hnn
  change _ ≤ avg (fun x => (F x - avg F)^2)
  rw [← additive_sq s power q]
  change avg (fun x => T x ^ 2) ≤ _
  linarith only [hnn]

def f₀ := 16 * (moment s 2 - 1) - (moment s 4 - moment s 2 ^ 2)
def f₁ := 8 * (moment s 3 - moment s 2) - 2 * (moment s 4 - moment s 2 ^ 2)

include power in
private lemma score_sq (q : ℝ) :
    avg (fun a => (score s q a) ^ 2) =
      (moment s 4 - moment s 2 ^ 2) + (1 - q) * ((1 - q) * f₀ s + q * f₁ s) := by
  let b := 4 * (1 - q)
  let c := q * moment s 2 + b
  have h : (fun a => (score s q a) ^ 2) =
      fun a => q ^ 2 * radius s a ^ 4 + (2 * q * b) * radius s a ^ 3 +
        (b ^ 2 - 2 * q * c) * radius s a ^ 2 - (2 * b * c) * radius s a + c ^ 2 := by
    funext a
    unfold score c b
    ring
  rw [h, avg_add, avg_sub, avg_add, avg_add, avg_mul, avg_mul, avg_mul, avg_mul, power,
    avg_const]
  change q ^ 2 * moment s 4 + (2 * q * b) * moment s 3 +
    (b ^ 2 - 2 * q * c) * moment s 2 - (2 * b * c) * 1 + c ^ 2 = _
  unfold f₀ f₁ c b
  ring

include power in
theorem identity_variance (n : ℕ) :
    variance (output s (1 : Matrix (Fin n) (Fin n) ℂ)) =
    (n : ℝ) * (moment s 4 - moment s 2 ^ 2) := by
  let q : Fin n → ℝ := fun _ => 1
  let c := (n : ℝ) * moment s 2
  have he : output s (1 : Matrix (Fin n) (Fin n) ℂ) =
      fun x => additive s q x + c := by
    funext x
    simp [output, Matrix.one_apply, additive, score, q, c, radius, sum_sub_distrib,
      ← pow_mul]
  have hh := additive_sq s power q
  rw [he, variance, avg_add, additive_centered s power, avg_const]
  simp only [zero_add, add_sub_cancel_right, hh, score_sq s power, q, sub_self, zero_mul,
    add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [Nonempty A] [Fintype A] in
private lemma phase_output (V : Matrix (Fin N) (Fin N) ℂ) (h : IsPhasePermutation N V) :
    output s V = output s (1 : Matrix (Fin N) (Fin N) ℂ) := by
  obtain ⟨σ, hv⟩ := h
  funext x
  unfold output
  rw [← Equiv.sum_comp σ (fun i => ‖∑ k, V i k * s (x k)‖ ^ 4)]
  refine sum_congr rfl fun i _ => ?_
  have he : (∑ k, V (σ i) k * s (x k)) = V (σ i) i * s (x i) := by
    refine sum_eq_single_of_mem i (mem_univ _) fun k _ hk => ?_
    rw [(hv k).2 (σ i) (σ.injective.ne hk.symm), zero_mul]
  simp [he, (hv i).1, Matrix.one_apply]

include rot power in
/-- Genuine variance on uniform independent words. This is the first-order lower bound
for a finite alphabet invariant under multiplication by i. -/
theorem finite_gap (V : Matrix (Fin N) (Fin N) ℂ) (hV : IsUnitaryMatrix N V) :
    (∑ k, (1 - invQ N V k) * ((1 - invQ N V k) * f₀ s + invQ N V k * f₁ s)) ≤
      variance (output s V) - variance (output s (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  have h := first_order_bound s ρ rot power V hV
  simp only [score_sq s power, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  rw [identity_variance s power]
  exact le_sub_iff_add_le'.mpr h

private lemma q_range (V : Matrix (Fin N) (Fin N) ℂ) (hV : IsUnitaryMatrix N V)
    (k : Fin N) : 0 ≤ invQ N V k ∧ invQ N V k ≤ 1 := by
  have hc := column_energy V hV k
  constructor
  · exact sum_nonneg fun _ _ => by positivity
  · rw [← hc]
    refine sum_le_sum fun j hj => ?_
    have h := single_le_sum (f := fun i => ‖V i k‖ ^ 2) (fun i _ => sq_nonneg _) hj
    rw [hc] at h
    nlinarith [sq_nonneg ‖V j k‖]

include rot power in
theorem finite_minimum (hf : 0 ≤ f₀ s) (hg : 0 ≤ f₁ s)
    (V : Matrix (Fin N) (Fin N) ℂ) (hV : IsUnitaryMatrix N V) :
    variance (output s (1 : Matrix (Fin N) (Fin N) ℂ)) ≤ variance (output s V) := by
  apply sub_nonneg.mp
  refine le_trans (sum_nonneg fun k _ => ?_) (finite_gap s ρ rot power V hV)
  have h := q_range V hV k
  have h0 := sub_nonneg.mpr h.2
  exact mul_nonneg h0 (add_nonneg (mul_nonneg h0 hf) (mul_nonneg h.1 hg))

include rot power in
theorem finite_eq_iff (hf : 0 < f₀ s) (hg : 0 < f₁ s)
    (V : Matrix (Fin N) (Fin N) ℂ) (hV : IsUnitaryMatrix N V) :
    variance (output s V) = variance (output s (1 : Matrix (Fin N) (Fin N) ℂ)) ↔
      IsPhasePermutation N V := by
  constructor
  · intro he
    have hb := finite_gap s ρ rot power V hV
    rw [he, sub_self] at hb
    have hn : ∀ k ∈ (univ : Finset (Fin N)), 0 ≤
        (1 - invQ N V k) * ((1 - invQ N V k) * f₀ s + invQ N V k * f₁ s) := by
      intro k _
      have h := q_range V hV k
      have h0 := sub_nonneg.mpr h.2
      exact mul_nonneg h0 (add_nonneg (mul_nonneg h0 hf.le) (mul_nonneg h.1 hg.le))
    refine phasePermutation_of_Q hV fun k => ?_
    have hz := (sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm hb (sum_nonneg hn))
      k (mem_univ _)
    have h := q_range V hV k
    by_contra hne
    have h0 := sub_pos.mpr (lt_of_le_of_ne h.2 hne)
    exact (ne_of_gt (mul_pos h0 (add_pos_of_pos_of_nonneg (mul_pos h0 hf)
      (mul_nonneg h.1 hg.le)))) hz
  · intro h
    rw [phase_output s V h]

include rot power in
/-- The finite criterion specialized to the square-QAM moment formulas.
The distribution's first four radial moments are explicit hypotheses. -/
theorem finite_qam (L : ℕ) (hL : 3 ≤ L)
    (h4 : moment s 2 = mu4QAM ((L : ℝ) ^ 2))
    (h6 : moment s 3 = mu6QAM ((L : ℝ) ^ 2))
    (h8 : moment s 4 = mu8QAM ((L : ℝ) ^ 2))
    (V : Matrix (Fin N) (Fin N) ℂ) (hV : IsUnitaryMatrix N V) :
    let F := fun U : Matrix (Fin N) (Fin N) ℂ => variance (output s U)
    F 1 ≤ F V ∧ (F V = F 1 ↔ IsPhasePermutation N V) := by
  have h := L3_2_pacf_constellations_witness_and_counterexample.1 L N hL
  have hf : 0 < f₀ s := by
    unfold f₀
    rw [h4, h8]
    exact h.1
  have hg : 0 < f₁ s := by
    unfold f₁
    rw [h4, h6, h8]
    exact h.2.1
  exact ⟨finite_minimum s ρ rot power hf.le hg.le V hV, finite_eq_iff s ρ rot power hf hg V hV⟩

/-! ## Uniform square QAM from its actual L by L grid -/

def axis {L : ℕ} (a : Fin L) : ℝ := 2 * (a.val : ℝ) + 1 - (L : ℝ)
def scaleSq (L : ℕ) : ℝ := 2 * ((L : ℝ)^2 - 1) / 3

def squareQAM (L : ℕ) (p : Fin L × Fin L) : ℂ :=
  ((axis p.1 : ℂ) + (axis p.2 : ℂ) * Complex.I) / (Real.sqrt (scaleSq L) : ℂ)

private def quarter (L : ℕ) : Equiv.Perm (Fin L × Fin L) :=
  Equiv.mk (fun p => (p.2.rev, p.1)) (fun p => (p.2, p.1.rev))
    (by intro p; simp)
    (by intro p; simp)

private lemma axis_rev {L : ℕ} (i : Fin L) : axis i.rev = -axis i := by
  have h : (i.rev.val : ℝ) + (i.val : ℝ) + 1 = (L : ℝ) := by
    exact_mod_cast (show i.rev.val + i.val + 1 = L by rw [Fin.val_rev]; omega)
  unfold axis
  linarith

private lemma grid_rot (L : ℕ) (p : Fin L × Fin L) :
    squareQAM L (quarter L p) = Complex.I * squareQAM L p := by
  simp only [squareQAM, quarter, Equiv.coe_fn_mk, axis_rev, Complex.ofReal_neg, ← mul_div_assoc]
  congr 1
  linear_combination -(axis p.2 : ℂ) * Complex.I_sq

private lemma scale_pos {L : ℕ} (hL : 3 ≤ L) : 0 < scaleSq L := by
  have h : (3 : ℝ) ≤ L := by exact_mod_cast hL
  unfold scaleSq
  nlinarith

private lemma grid_radius {L : ℕ} (hL : 3 ≤ L) (p : Fin L × Fin L) :
    radius (squareQAM L) p = (axis p.1 ^ 2 + axis p.2 ^ 2) / scaleSq L := by
  unfold radius squareQAM
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (scale_pos hL).le, cnorm]
  simp

private lemma telescope {L : ℕ} (p : ℕ) (g : ℝ → ℝ)
    (h : ∀ x, g (x + 1) - g (x - 1) = x ^ p) :
    avg (fun i : Fin L => axis i ^ p) = (g (L : ℝ) - g (-(L : ℝ))) / (L : ℝ) := by
  let G : ℕ → ℝ := fun i => g (2 * (i : ℝ) - (L : ℝ))
  have he : (∑ i : Fin L, axis i ^ p) = ∑ i ∈ range L, (G (i + 1) - G i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => G (i + 1) - G i) L]
    refine sum_congr rfl fun i _ => ?_
    rw [← h]
    unfold G axis
    push_cast
    ring_nf
  unfold avg
  rw [he, sum_range_sub, Fintype.card_fin]
  simp [G, show 2 * (L : ℝ) - L = L by ring]

private lemma product_avg {X : Type} [Fintype X] (u v : X → ℝ) :
    avg (fun p : X × X => u p.1 * v p.2) = avg u * avg v := by
  simp only [avg, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, Fintype.card_prod, Nat.cast_mul]
  ring

private lemma axis_2 (L : ℕ) [NeZero L] :
    avg (fun i : Fin L => axis i ^ 2) =
    ((L : ℝ)^2 - 1) / 3 := by
  have h : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  rw [telescope 2 (fun x => x^3/6 - x/6) (by intro x; ring)]
  field_simp
  ring

private lemma axis_4 (L : ℕ) [NeZero L] :
    avg (fun i : Fin L => axis i ^ 4) =
    ((L : ℝ)^2 - 1) * (3*(L : ℝ)^2 - 7) / 15 := by
  have h : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  rw [telescope 4 (fun x => x^5/10 - x^3/3 + 7*x/30) (by intro x; ring)]
  field_simp
  ring

private lemma axis_6 (L : ℕ) [NeZero L] :
    avg (fun i : Fin L => axis i ^ 6) =
    ((L : ℝ)^2 - 1) * (3*(L : ℝ)^4 - 18*(L : ℝ)^2 + 31) / 21 := by
  have h : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  rw [telescope 6 (fun x => x^7/14 - x^5/2 + 7*x^3/6 - 31*x/42) (by intro x; ring)]
  field_simp
  ring

private lemma axis_8 (L : ℕ) [NeZero L] :
    avg (fun i : Fin L => axis i ^ 8) =
    ((L : ℝ)^2 - 1) * (5*(L : ℝ)^6 - 55*(L : ℝ)^4 + 239*(L : ℝ)^2 - 381) / 45 := by
  have h : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  rw [telescope 8 (fun x => x^9/18 - 2*x^7/3 + 49*x^5/15 - 62*x^3/9 + 127*x/30) (by intro x; ring)]
  field_simp
  ring

private lemma radial_2 {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    moment (squareQAM L) 1 = 1 := by
  have h : 0 < (L : ℝ)^2 - 1 := by
    have h3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have he : (fun p => radius (squareQAM L) p ^ 1) =
      fun p : Fin L × Fin L => (scaleSq L ^ 1)⁻¹ *
        ((1 : ℝ) * (axis p.1 ^ 2 * axis p.2 ^ 0) +
          (1 : ℝ) * (axis p.1 ^ 0 * axis p.2 ^ 2)) := by
    funext p
    rw [grid_radius hL, div_pow, div_eq_mul_inv]
    ring
  unfold moment
  rw [he]
  simp only [avg_add, avg_mul]
  rw [product_avg (fun a : Fin L => axis a ^ 2) (fun b => axis b ^ 0)]
  rw [product_avg (fun a : Fin L => axis a ^ 0) (fun b => axis b ^ 2)]
  simp only [pow_zero, avg_const, axis_2, scaleSq]
  field_simp
  ring

private lemma radial_4 {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    moment (squareQAM L) 2 = mu4QAM ((L : ℝ)^2) := by
  have h : 0 < (L : ℝ)^2 - 1 := by
    have h3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have he : (fun p => radius (squareQAM L) p ^ 2) =
      fun p : Fin L × Fin L => (scaleSq L ^ 2)⁻¹ *
        ((1 : ℝ) * (axis p.1 ^ 4 * axis p.2 ^ 0) +
          (2 : ℝ) * (axis p.1 ^ 2 * axis p.2 ^ 2) +
          (1 : ℝ) * (axis p.1 ^ 0 * axis p.2 ^ 4)) := by
    funext p
    rw [grid_radius hL, div_pow, div_eq_mul_inv]
    ring
  unfold moment
  rw [he]
  simp only [avg_add, avg_mul]
  rw [product_avg (fun a : Fin L => axis a ^ 4) (fun b => axis b ^ 0)]
  rw [product_avg (fun a : Fin L => axis a ^ 2) (fun b => axis b ^ 2)]
  rw [product_avg (fun a : Fin L => axis a ^ 0) (fun b => axis b ^ 4)]
  simp only [pow_zero, avg_const, axis_2, axis_4, scaleSq, mu4QAM]
  field_simp
  ring

private lemma radial_6 {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    moment (squareQAM L) 3 = mu6QAM ((L : ℝ)^2) := by
  have h : 0 < (L : ℝ)^2 - 1 := by
    have h3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have he : (fun p => radius (squareQAM L) p ^ 3) =
      fun p : Fin L × Fin L => (scaleSq L ^ 3)⁻¹ *
        ((1 : ℝ) * (axis p.1 ^ 6 * axis p.2 ^ 0) +
          (3 : ℝ) * (axis p.1 ^ 4 * axis p.2 ^ 2) +
          (3 : ℝ) * (axis p.1 ^ 2 * axis p.2 ^ 4) +
          (1 : ℝ) * (axis p.1 ^ 0 * axis p.2 ^ 6)) := by
    funext p
    rw [grid_radius hL, div_pow, div_eq_mul_inv]
    ring
  unfold moment
  rw [he]
  simp only [avg_add, avg_mul]
  rw [product_avg (fun a : Fin L => axis a ^ 6) (fun b => axis b ^ 0)]
  rw [product_avg (fun a : Fin L => axis a ^ 4) (fun b => axis b ^ 2)]
  rw [product_avg (fun a : Fin L => axis a ^ 2) (fun b => axis b ^ 4)]
  rw [product_avg (fun a : Fin L => axis a ^ 0) (fun b => axis b ^ 6)]
  simp only [pow_zero, avg_const, axis_2, axis_4, axis_6, scaleSq, mu6QAM]
  field_simp
  ring

private lemma radial_8 {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    moment (squareQAM L) 4 = mu8QAM ((L : ℝ)^2) := by
  have h : 0 < (L : ℝ)^2 - 1 := by
    have h3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have he : (fun p => radius (squareQAM L) p ^ 4) =
      fun p : Fin L × Fin L => (scaleSq L ^ 4)⁻¹ *
        ((1 : ℝ) * (axis p.1 ^ 8 * axis p.2 ^ 0) +
          (4 : ℝ) * (axis p.1 ^ 6 * axis p.2 ^ 2) +
          (6 : ℝ) * (axis p.1 ^ 4 * axis p.2 ^ 4) +
          (4 : ℝ) * (axis p.1 ^ 2 * axis p.2 ^ 6) +
          (1 : ℝ) * (axis p.1 ^ 0 * axis p.2 ^ 8)) := by
    funext p
    rw [grid_radius hL, div_pow, div_eq_mul_inv]
    ring
  unfold moment
  rw [he]
  simp only [avg_add, avg_mul]
  rw [product_avg (fun a : Fin L => axis a ^ 8) (fun b => axis b ^ 0)]
  rw [product_avg (fun a : Fin L => axis a ^ 6) (fun b => axis b ^ 2)]
  rw [product_avg (fun a : Fin L => axis a ^ 4) (fun b => axis b ^ 4)]
  rw [product_avg (fun a : Fin L => axis a ^ 2) (fun b => axis b ^ 6)]
  rw [product_avg (fun a : Fin L => axis a ^ 0) (fun b => axis b ^ 8)]
  simp only [pow_zero, avg_const, axis_2, axis_4, axis_6, axis_8, scaleSq, mu8QAM]
  field_simp
  ring

/-- For an actual uniformly sampled square grid, with no hypothesized moments,
the variance of the fourth-power output is minimized exactly by phase permutations.
The input is the entire product of N independent symbols. -/
theorem square_qam_minimizers (L N : ℕ) (hL : 3 ≤ L)
    (V : Matrix (Fin N) (Fin N) ℂ) (hV : IsUnitaryMatrix N V) :
    let F := fun U : Matrix (Fin N) (Fin N) ℂ => variance (output (squareQAM L) U)
    F 1 ≤ F V ∧ (F V = F 1 ↔ IsPhasePermutation N V) := by
  let _ : NeZero L := ⟨by omega⟩
  have hp : avg (radius (squareQAM L)) = 1 := by
    simpa only [moment, pow_one] using radial_2 hL
  exact finite_qam (squareQAM L) (quarter L) (grid_rot L) hp L hL
    (radial_4 hL) (radial_6 hL) (radial_8 hL) V hV

/-- The DFT is the adjoint of the normalized positive-exponential IDFT. -/
def dft (N : ℕ) := (OFDMISAC.Paper1.idftMatrix N)ᴴ

/-- Periodic VISML including the normalization from the manuscript. -/
def periodicVISML (L N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) :=
  (N : ℝ) ^ 2 * variance (output (squareQAM L) (dft N * U))

/-- For every square L by L QAM constellation (L ≥ 3) and every N ≥ 2,
the IDFT minimizes the actual periodic VISML. Equality means precisely an IDFT
followed on the right by a permutation with arbitrary column phases. -/
theorem square_qam_periodic_visml (L N : ℕ) (hL : 3 ≤ L) (hN : 2 ≤ N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : IsUnitaryMatrix N U) :
    IsUnitaryMatrix N (OFDMISAC.Paper1.idftMatrix N) ∧
    periodicVISML L N (OFDMISAC.Paper1.idftMatrix N) ≤ periodicVISML L N U ∧
    (periodicVISML L N U = periodicVISML L N (OFDMISAC.Paper1.idftMatrix N) ↔
      ∃ P, IsPhasePermutation N P ∧ U = OFDMISAC.Paper1.idftMatrix N * P) := by
  have hD := OFDMISAC.Paper1.L1_2_idft_is_unitary N (by omega)
  have hF : IsUnitaryMatrix N (dft N * U) := by
    unfold dft IsUnitaryMatrix
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (OFDMISAC.Paper1.idftMatrix N),
        hD.2, one_mul, hU.1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hU.2, one_mul, hD.1]
  have hm := square_qam_minimizers L N hL (dft N * U) hF
  have he : dft N * OFDMISAC.Paper1.idftMatrix N = 1 := hD.1
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold periodicVISML
  rw [he]
  refine ⟨hD, mul_le_mul_of_nonneg_left hm.1 (sq_nonneg _), ?_⟩
  rw [mul_right_inj' (show (N : ℝ)^2 ≠ 0 by positivity), hm.2]
  constructor
  · intro h
    refine ⟨dft N * U, h, ?_⟩
    unfold dft
    rw [← Matrix.mul_assoc, hD.2, one_mul]
  · rintro ⟨P, hP, rfl⟩
    rwa [← Matrix.mul_assoc, he, one_mul]

end
end OFDMISAC.Paper3.FinitePACF
#print axioms OFDMISAC.Paper3.FinitePACF.identity_variance
#print axioms OFDMISAC.Paper3.FinitePACF.finite_gap
#print axioms OFDMISAC.Paper3.FinitePACF.finite_minimum
#print axioms OFDMISAC.Paper3.FinitePACF.finite_eq_iff
#print axioms OFDMISAC.Paper3.FinitePACF.finite_qam
#print axioms OFDMISAC.Paper3.FinitePACF.square_qam_minimizers
#print axioms OFDMISAC.Paper3.FinitePACF.square_qam_periodic_visml
