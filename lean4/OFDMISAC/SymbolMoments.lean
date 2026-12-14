import SymbolLaw

/-! # Fourth moments of independent centered symbols

Only the two vanishing complex moments and unit power are needed.
The law can be nonuniform and may include zero.
-/
namespace OFDMISAC.Paper1.Moments
open OFDMISAC.Paper2.Ranging
open Finset
open scoped ComplexConjugate
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

structure Standard : Prop where
  centered : ∑ a, (d.p a : ℂ) * d.sym a = 0
  second : ∑ a, (d.p a : ℂ) * (d.sym a)^2 = 0
  power : ∑ a, d.p a * ‖d.sym a‖ ^ 2 = 1

def kurtosis := ∑ a, d.p a * ‖d.sym a‖ ^ 4

def expect (f : (Fin N → A) → ℝ) := ∑ x, wordMass d x * f x

private def corr (i j k l : Fin N) : ℂ :=
  ∑ x : Fin N → A, (wordMass d x : ℂ) *
    (d.sym (x i) * conj (d.sym (x j)) * (d.sym (x k) * conj (d.sym (x l))))

private lemma corr_factors (i j k l : Fin N) :
    corr d i j k l = ∏ m, ∑ a, (d.p a : ℂ) *
      ((if m = i then d.sym a else 1) * (if m = j then conj (d.sym a) else 1) *
      ((if m = k then d.sym a else 1) * (if m = l then conj (d.sym a) else 1))) := by
  let g := fun m (a : A) => (if m = i then d.sym a else 1) *
    (if m = j then conj (d.sym a) else 1) *
    ((if m = k then d.sym a else 1) * (if m = l then conj (d.sym a) else 1))
  rw [← independent d g]
  unfold corr
  refine sum_congr rfl fun x _ => ?_
  unfold g
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte]

private lemma paired (hd : Standard d) (i k : Fin N) :
    corr d i i k k = if i = k then (kurtosis d : ℂ) else 1 := by
  rw [corr_factors]
  have hp : ∑ a, (d.p a : ℂ) * (d.sym a * conj (d.sym a)) = 1 := by
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast hd.power
  have hn : (∑ a, (d.p a : ℂ)) = 1 := by exact_mod_cast d.sum_one
  by_cases e : i = k
  · subst k
    rw [prod_eq_single_of_mem i (mem_univ _)]
    · simp only [↓reduceIte, Complex.mul_conj, Complex.normSq_eq_norm_sq, kurtosis]
      push_cast
      refine sum_congr rfl fun a _ => ?_
      ring
    · intro m _ hm
      simpa only [hm, ↓reduceIte, one_mul, mul_one] using hn
  · simp only [e, ↓reduceIte]
    refine prod_eq_one fun m _ => ?_
    by_cases hi : m = i
    · subst m
      simpa only [e, ↓reduceIte, mul_one] using hp
    by_cases hk : m = k
    · simpa only [hi, hk, Ne.symm e, ↓reduceIte, one_mul] using hp
    · simpa only [hi, hk, ↓reduceIte, one_mul, mul_one] using hn

private lemma off_pair (hd : Standard d) (i k l : Fin N) (h : k ≠ l) :
    corr d i i k l = 0 := by
  rw [corr_factors]
  by_cases e : k = i
  · subst k
    apply prod_eq_zero (mem_univ l)
    have hc := congrArg (starRingEnd ℂ) hd.centered
    simp only [map_sum, map_mul, Complex.conj_ofReal, map_zero] at hc
    simpa only [Ne.symm h, ↓reduceIte, one_mul] using hc
  · apply prod_eq_zero (mem_univ k)
    simpa only [e, h, ↓reduceIte, one_mul, mul_one] using hd.centered

private lemma corr_eq (hd : Standard d) (i j k l : Fin N) :
    corr d i j k l =
      (if i = j then (if k = l then 1 else 0) else 0) +
      (if i = l then (if k = j then 1 else 0) else 0) +
      (if i = j then (if i = k then (if i = l then (kurtosis d : ℂ) - 2 else 0)
        else 0) else 0) := by
  by_cases e : i = j
  · subst j
    by_cases h : k = l
    · subst l
      rw [paired d hd]
      by_cases f : i = k
      · subst k
        simp
        ring
      · simp [f]
    · rw [off_pair d hd _ _ _ h]
      by_cases f : i = k
      · subst k
        simp [h]
      · simp [h, f, Ne.symm f]
  by_cases t : i = l
  · subst l
    have eq : corr d i j k i = corr d i i k j := by
      unfold corr
      exact sum_congr rfl fun _ _ => by ring
    rw [eq]
    by_cases h : k = j
    · subst k
      simp [paired d hd, e]
    · simp [off_pair d hd i k j h, h, e]
  simp only [e, t, ↓reduceIte, add_zero]
  rw [corr_factors]
  apply prod_eq_zero (mem_univ i)
  by_cases h : i = k
  · subst k
    simpa only [e, t, ↓reduceIte, mul_one, pow_two] using hd.second
  · simpa only [e, t, h, ↓reduceIte, mul_one] using hd.centered

private def cmean (f : (Fin N → A) → ℂ) := ∑ x, (wordMass d x : ℂ) * f x

private lemma csum (f : (Fin N → A) → Fin N → ℂ) :
    cmean d (fun x => ∑ k, f x k) = ∑ k, cmean d (fun x => f x k) := by
  unfold cmean
  simp only [mul_sum]
  rw [sum_comm]

private lemma cterm (b : ℂ) (i j k l : Fin N) :
    cmean d (fun x => b * (d.sym (x i) * conj (d.sym (x j)) *
        (d.sym (x k) * conj (d.sym (x l))))) = b * corr d i j k l := by
  rw [cmean, corr, mul_sum]
  exact sum_congr rfl fun x _ => by ring

private def form (B : Fin N → Fin N → ℂ) (x : Fin N → A) :=
  ∑ i, ∑ j, B i j * (d.sym (x i) * conj (d.sym (x j)))

private lemma mixed_form (hd : Standard d) (B C : Fin N → Fin N → ℂ) :
    cmean d (fun x => form d B x * form d C x) =
      (∑ i, B i i) * (∑ i, C i i) + (∑ i, ∑ j, B i j * C j i) +
      (∑ i, B i i * C i i) * ((kurtosis d : ℂ) - 2) := by
  have expand (x : Fin N → A) :
      form d B x * form d C x =
        ∑ i, ∑ j, ∑ k, ∑ l, (B i j * C k l) * (d.sym (x i) * conj (d.sym (x j)) *
          (d.sym (x k) * conj (d.sym (x l)))) := by
    unfold form
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have pair (i j : Fin N) :
      (∑ k, ∑ l, B i j * C k l * corr d i j k l) =
        (if i = j then B i i * (∑ k, C k k) else 0) +
        B i j * C j i +
        (if i = j then B i i * C i i * ((kurtosis d : ℂ) - 2) else 0) := by
    by_cases h : i = j
    · subst j
      simp only [corr_eq d hd, ↓reduceIte, mul_add, sum_add_distrib, mul_ite, mul_zero, mul_one]
      simp [sum_ite_irrel, ← mul_sum ]
    · simp [corr_eq d hd, h]
  simp_rw [expand, csum, cterm, pair]
  simp [sum_add_distrib, ← sum_mul ]

private lemma mean_form (hd : Standard d) (B : Fin N → Fin N → ℂ) :
    cmean d (fun x => form d B x * form d B x) =
      (∑ i, B i i)^2 + (∑ i, ∑ j, B i j * B j i) +
      (∑ i, B i i ^ 2) * ((kurtosis d : ℂ) - 2) := by
  simpa only [pow_two] using mixed_form d hd B B

private lemma real_cmean (f : (Fin N → A) → ℝ) :
    (expect d f : ℂ) = cmean d (fun x => (f x : ℂ)) := by
  simp [expect, cmean]

/-- Fourth-moment contraction for an arbitrary complex quadratic form.
In particular no fourth phase symmetry is required. -/
theorem quadratic_second (hd : Standard d) (B : Fin N → Fin N → ℂ) :
    expect d (fun x : Fin N → A => ‖∑ i, ∑ j, B i j * (d.sym (x i) * conj (d.sym (x j)))‖^2) =
      ‖∑ i, B i i‖^2 + (∑ i, ∑ j, ‖B i j‖^2) +
      (kurtosis d - 2) * (∑ i, ‖B i i‖^2) := by
  let C := fun i j => conj (B j i)
  have hc (x : Fin N → A) : form d C x = conj (form d B x) := by
    rw [form, sum_comm, form, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    simp [C,mul_comm]
  have h := mixed_form d hd B C
  simp_rw [hc] at h
  have normCast (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [real_cmean]
  simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, normCast,
    Complex.ofReal_sub, Complex.ofReal_ofNat, map_sum]
  rw [mul_comm ((kurtosis d : ℂ) - 2)]
  simpa only [form, map_sum] using h

/-- Second moment of the energy of an independent word. -/
theorem energy_square (hd : Standard d) (N : ℕ) :
    expect d (fun x : Fin N → A => (∑ i, ‖d.sym (x i)‖ ^ 2)^2) =
      (N : ℝ)^2 + (N : ℝ) * (kurtosis d - 1) := by
  let B := fun i j : Fin N => if i = j then (1 : ℂ) else 0
  have h (x : Fin N → A) : ((∑ i, ‖d.sym (x i)‖ ^ 2 : ℝ) : ℂ) = form d B x := by
    simp [form, B, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [real_cmean]
  simp_rw [Complex.ofReal_pow, h, pow_two, mean_form d hd]
  simp [B]
  ring

/-- Fourth moment of any complex linear combination of the symbols. -/
theorem fourth_moment (hd : Standard d) (b : Fin N → ℂ) :
    expect d (fun x => ‖∑ i, b i * d.sym (x i)‖ ^ 4) =
      2 * (∑ i, ‖b i‖ ^ 2)^2 + (kurtosis d - 2) * ∑ i, ‖b i‖ ^ 4 := by
  let B := fun i j => b i * conj (b j)
  have h (x : Fin N → A) : ((‖∑ i, b i * d.sym (x i)‖ ^ 2 : ℝ) : ℂ) = form d B x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul, form]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul]
    unfold B
    ring
  have hpair (i j : Fin N) : B i j * B j i = B i i * B j j := by unfold B; ring
  have hdiag (i : Fin N) : B i i = (‖b i‖ : ℂ)^2 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  apply Complex.ofReal_injective
  rw [real_cmean]
  have hf (x : Fin N → A) : ((‖∑ i, b i * d.sym (x i)‖ ^ 4 : ℝ) : ℂ) =
      form d B x * form d B x := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Complex.ofReal_pow, h, pow_two]
  simp_rw [hf, mean_form d hd, hpair, ← mul_sum, ← sum_mul, hdiag, ← pow_mul]
  push_cast
  ring

end
end OFDMISAC.Paper1.Moments

#print axioms OFDMISAC.Paper1.Moments.energy_square
#print axioms OFDMISAC.Paper1.Moments.fourth_moment

#print axioms OFDMISAC.Paper1.Moments.quadratic_second
