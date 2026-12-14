import RangingEquality

/-! # Independent finite symbols and subcarrier power

A symbol can have any probability mass. The product weight is normalized
by a finite product of sums. The covariance calculation needs zero mean
and unit power, without any rotational symmetry.
-/

namespace OFDMISAC.Paper2.Ranging
open Finset
open scoped Matrix ComplexConjugate
noncomputable section

variable {A : Type} [Fintype A] {N : ℕ}

structure Law (A : Type) [Fintype A] where
  sym : A → ℂ
  p : A → ℝ
  nonneg : ∀ a, 0 ≤ p a
  sum_one : ∑ a, p a = 1

variable (d : Law A)

/-- Constellation assumptions in the ranging manuscript. Central symmetry
is witnessed by a permutation pairing opposite symbols of equal mass. -/
structure Admissible : Prop where
  nonzero : ∀ a, d.sym a ≠ 0
  power : ∑ a, d.p a * ‖d.sym a‖ ^ 2 = 1
  centered : ∑ a, (d.p a : ℂ) * d.sym a = 0
  second : ∑ a, (d.p a : ℂ) * (d.sym a)^2 = 0
  central : ∃ e : Equiv.Perm A, ∀ a, d.sym (e a) = -d.sym a ∧ d.p (e a) = d.p a
  kurtosis : ∑ a, d.p a * ‖d.sym a‖ ^ 4 < 2

def wordMass (x : Fin N → A) : ℝ := ∏ i, d.p (x i)

theorem word_nonneg (x : Fin N → A) : 0 ≤ wordMass d x :=
  prod_nonneg fun _ _ => d.nonneg _

theorem word_sum_one (N : ℕ) : ∑ x : Fin N → A, wordMass d x = 1 := by
  unfold wordMass
  rw [← Fintype.prod_sum (fun (_ : Fin N) (a : A) => d.p a)]
  simp [d.sum_one]

theorem independent (g : Fin N → A → ℂ) :
    ∑ x : Fin N → A, (wordMass d x : ℂ) * ∏ i, g i (x i) =
      ∏ i, ∑ a, (d.p a : ℂ) * g i a := by
  rw [Fintype.prod_sum (fun i a => (d.p a : ℂ) * g i a)]
  exact sum_congr rfl fun x _ => by simp [wordMass, prod_mul_distrib]

private lemma factor_pair (i j : Fin N) (u v : A → ℂ) :
    ∑ x : Fin N → A, (wordMass d x : ℂ) * (u (x i) * v (x j)) =
      ∏ k, ∑ a, (d.p a : ℂ) * ((if k = i then u a else 1) * (if k = j then v a else 1)) := by
  rw [← independent d (fun k a => (if k = i then u a else 1) * (if k = j then v a else 1))]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]
  simp

theorem symbol_covariance (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖ ^ 2 = 1) (i j : Fin N) :
    ∑ x : Fin N → A, (wordMass d x : ℂ) * (d.sym (x i) * conj (d.sym (x j))) =
      if i = j then 1 else 0 := by
  rw [factor_pair d i j d.sym (fun a => conj (d.sym a))]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte]
    refine prod_eq_one fun k _ => ?_
    by_cases hk : k = i
    · simp only [hk, ↓reduceIte, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact_mod_cast h2
    · simp only [hk, ↓reduceIte, mul_one]
      exact_mod_cast d.sum_one
  · simp only [hij, ↓reduceIte]
    apply prod_eq_zero (mem_univ i)
    simpa [hij] using h0

/-- The expectation of a squared linear form in the input symbols. -/
theorem mean_energy (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖ ^ 2 = 1) (b : Fin N → ℂ) :
    (∑ x : Fin N → A, wordMass d x * ‖∑ i, b i * d.sym (x i)‖ ^ 2) =
      ∑ i, ‖b i‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have expand (x : Fin N → A) :
      (wordMass d x : ℂ) * (‖∑ i, b i * d.sym (x i)‖ : ℂ)^2 =
        ∑ i, ∑ j, (b i * conj (b j)) *
          ((wordMass d x : ℂ) * (d.sym (x i) * conj (d.sym (x j)))) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, symbol_covariance d h0 h2]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem mean_power (h0 : ∑ a, (d.p a : ℂ) * d.sym a = 0)
    (h2 : ∑ a, d.p a * ‖d.sym a‖ ^ 2 = 1) (hN : 2 ≤ N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : Paper1.IsUnitaryMatrix N U) (n : Fin N) :
    (∑ x : Fin N → A, wordMass d x * powers d.sym U x n) = 1 := by
  unfold powers
  rw [mean_energy d h0 h2 (fun k => transform U n k)]
  have h := (weights_doubly_stochastic hN U hU).2.2 n n.isLt
  rw [← Fin.sum_univ_eq_sum_range (fun i => weights U i n) N] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro k _
  simp [weights, Paper1.matEntry, k.isLt, n.isLt]

def average (U : Matrix (Fin N) (Fin N) ℂ) (g : (Fin N → ℝ) → ℝ) :=
  ∑ x : Fin N → A, wordMass d x * g (powers d.sym U x)

/-- Orbit invariance for arbitrary product masses, including nonuniform alphabets. -/
theorem average_on_orbit (hN : 2 ≤ N) (P : Matrix (Fin N) (Fin N) ℂ)
    (hP : Paper3.IsPhasePermutation N P) (g : (Fin N → ℝ) → ℝ) :
    average d (Paper1.idftMatrix N * P) g = average d (Paper1.idftMatrix N) g := by
  have hD := Paper1.L1_2_idft_is_unitary N (by omega)
  obtain ⟨σ, hσ⟩ := hP
  let e : Equiv.Perm (Fin N → A) := σ.arrowCongr (Equiv.refl A)
  have prob (x : Fin N → A) : wordMass d (e x) = wordMass d x :=
    Equiv.prod_comp σ.symm (fun i => d.p (x i))
  have eq : ∀ x, powers d.sym (Paper1.idftMatrix N * P) x =
      powers d.sym (Paper1.idftMatrix N) (e x) := by
    intro x
    funext n
    obtain ⟨k, rfl⟩ := σ.surjective n
    unfold powers transform
    rw [← Matrix.mul_assoc, hD.1, Matrix.one_mul]
    have hs : ∑ j, P (σ k) j * d.sym (x j) = P (σ k) k * d.sym (x k) := by
      refine sum_eq_single_of_mem k (mem_univ _) fun j _ hj => ?_
      rw [(hσ j).2 _ (fun he => hj (σ.injective he.symm)), zero_mul]
    rw [hs, norm_mul, (hσ k).1, one_mul]
    simp [Matrix.one_apply, e, Equiv.arrowCongr]
  unfold average
  rw [← Equiv.sum_comp e (fun x => wordMass d x * g (powers d.sym (Paper1.idftMatrix N) x))]
  simp_rw [prob, eq]

end
end OFDMISAC.Paper2.Ranging

#print axioms OFDMISAC.Paper2.Ranging.word_nonneg
#print axioms OFDMISAC.Paper2.Ranging.word_sum_one
#print axioms OFDMISAC.Paper2.Ranging.independent
#print axioms OFDMISAC.Paper2.Ranging.symbol_covariance
#print axioms OFDMISAC.Paper2.Ranging.mean_energy
#print axioms OFDMISAC.Paper2.Ranging.mean_power
#print axioms OFDMISAC.Paper2.Ranging.average_on_orbit
