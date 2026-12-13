import Paper1_CPFreeComplete
import Paper2_RangingCRBComplete
import Paper3_VISMLComplete

/-! # Zero dispersion and conditional averages on the OFDM orbit

The ranging manuscript uses Q = U^H F^H. We work with V = Q^H = F U, so
B(k,n) is the squared modulus of V(n,k). For a uniformly sampled finite
alphabet the complete distribution of the power vector agrees with OFDM
on the zero-dispersion set. No estimate away from this set is assumed or proved.
-/

namespace OFDMISAC.Paper2.Ranging

open Finset
open scoped Matrix
open OFDMISAC.Paper1 (idftMatrix matEntry IsUnitaryMatrix)
open OFDMISAC.Paper3 (IsPhasePermutation)
noncomputable section

variable {N : ℕ}

def transform (U : Matrix (Fin N) (Fin N) ℂ) := (idftMatrix N)ᴴ * U

def weights (U : Matrix (Fin N) (Fin N) ℂ) (k n : ℕ) :=
  ‖matEntry N (transform U) k n‖ ^ 2

def dispersion (U : Matrix (Fin N) (Fin N) ℂ) (f : ℕ → ℝ) :=
  sRmsDispersion N (weights U) f

theorem weights_doubly_stochastic (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnitaryMatrix N U) : IsDoublyStochastic N (weights U) := by
  have hD := Paper1.L1_2_idft_is_unitary N (by omega)
  have hV : IsUnitaryMatrix N (transform U) := by
    unfold transform IsUnitaryMatrix
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (idftMatrix N), hD.2, one_mul, hU.1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hU.2, one_mul, hD.1]
  have hb := Paper1.L1_1_unitary_matrix_cp_free_bound N hN _ hV
  exact ⟨fun _ _ _ _ => sq_nonneg _, hb.1, hb.2.1⟩

private lemma at_indices (U : Matrix (Fin N) (Fin N) ℂ) (k n : Fin N) :
    weights U k n = ‖transform U n k‖ ^ 2 := by
  simp [weights, matEntry, k.isLt, n.isLt]

/-- The vanishing criterion in the definition of RMS spread, for every
distinct frequency grid, including the normalized grid. -/
theorem zero_iff_ofdm (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnitaryMatrix N U) (f : ℕ → ℝ)
    (hf : ∀ i < N, ∀ j < N, f i = f j → i = j) :
    dispersion U f = 0 ↔ ∃ P, IsPhasePermutation N P ∧ U = idftMatrix N * P := by
  have hD := Paper1.L1_2_idft_is_unitary N (by omega)
  rw [dispersion, dispersion_zero_iff_permutation _ _ (weights_doubly_stochastic hN U hU) hf]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨transform U, ⟨σ, ?_⟩, ?_⟩
    · intro k
      constructor
      · have h := hσ k (σ k)
        simp only [at_indices, ↓reduceIte] at h
        nlinarith [norm_nonneg (transform U (σ k) k)]
      · intro n hn
        have h := hσ k n
        simp only [at_indices, hn, ↓reduceIte] at h
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    · unfold transform
      rw [← Matrix.mul_assoc, hD.2, one_mul]
  · rintro ⟨P, ⟨σ, hσ⟩, rfl⟩
    refine ⟨σ, fun k n => ?_⟩
    rw [at_indices, transform, ← Matrix.mul_assoc, hD.1, one_mul]
    by_cases h : n = σ k
    · simp [h, (hσ k).1]
    · simp [h, (hσ k).2 n h]

variable {A : Type} [Fintype A]

def powers (s : A → ℂ) (U : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → A) (n : Fin N) :=
  ‖∑ k, transform U n k * s (x k)‖ ^ 2

def total (s : A → ℂ) (U : Matrix (Fin N) (Fin N) ℂ) (g : (Fin N → ℝ) → ℝ) :=
  ∑ x : Fin N → A, g (powers s U x)

/-- Equality of the finite sums against every real function of the power vector.
The column permutation acts by a bijection on the whole sample space. -/
theorem total_on_orbit (hN : 2 ≤ N) (s : A → ℂ) (P : Matrix (Fin N) (Fin N) ℂ)
    (hP : IsPhasePermutation N P) (g : (Fin N → ℝ) → ℝ) :
    total s (idftMatrix N * P) g = total s (idftMatrix N) g := by
  have hD := Paper1.L1_2_idft_is_unitary N (by omega)
  obtain ⟨σ, hσ⟩ := hP
  let e : Equiv.Perm (Fin N → A) :=
    ⟨fun x n => x (σ.symm n), fun y k => y (σ k),
      by intro x; simp,
      by intro y; simp⟩
  have eq : ∀ x, powers s (idftMatrix N * P) x = powers s (idftMatrix N) (e x) := by
    intro x
    funext n
    obtain ⟨k, rfl⟩ := σ.surjective n
    unfold powers transform
    rw [← Matrix.mul_assoc, hD.1, one_mul]
    have hs : ∑ j, P (σ k) j * s (x j) = P (σ k) k * s (x k) := by
      refine sum_eq_single_of_mem k (mem_univ _) fun j _ hj => ?_
      rw [(hσ j).2 _ (fun he => hj (σ.injective he.symm)), zero_mul]
    rw [hs, norm_mul, (hσ k).1, one_mul]
    simp [Matrix.one_apply, e]
  unfold total
  simp_rw [eq]
  exact Equiv.sum_comp e (fun x => g (powers s (idftMatrix N) x))

def count (s : A → ℂ) (U : Matrix (Fin N) (Fin N) ℂ) (event : (Fin N → ℝ) → Bool) :=
  total s U (fun w => if event w then 1 else 0)

def conditionalMean (s : A → ℂ) (U : Matrix (Fin N) (Fin N) ℂ)
    (event : (Fin N → ℝ) → Bool) (cost : (Fin N → ℝ) → ℝ) :=
  total s U (fun w => if event w then cost w else 0) / count s U event

/-- For uniform independent symbols and any event and cost determined by the
power vector, zero dispersion preserves the event count and conditional mean.
The positive-count hypothesis guarantees that conditioning is defined. -/
theorem conditional_mean_at_zero (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnitaryMatrix N U) (f : ℕ → ℝ)
    (hf : ∀ i < N, ∀ j < N, f i = f j → i = j) (hz : dispersion U f = 0)
    (s : A → ℂ) (event : (Fin N → ℝ) → Bool) (cost : (Fin N → ℝ) → ℝ)
    (hp : 0 < count s (idftMatrix N) event) :
    0 < count s U event ∧ count s U event = count s (idftMatrix N) event ∧
    conditionalMean s U event cost = conditionalMean s (idftMatrix N) event cost := by
  obtain ⟨P, hP, rfl⟩ := (zero_iff_ofdm hN U hU f hf).mp hz
  have hc : count s (idftMatrix N * P) event = count s (idftMatrix N) event :=
    total_on_orbit hN s P hP _
  refine ⟨hc.symm ▸ hp, hc, ?_⟩
  unfold conditionalMean
  rw [hc, total_on_orbit hN s P hP]

end
end OFDMISAC.Paper2.Ranging

#print axioms OFDMISAC.Paper2.Ranging.weights_doubly_stochastic
#print axioms OFDMISAC.Paper2.Ranging.zero_iff_ofdm
#print axioms OFDMISAC.Paper2.Ranging.total_on_orbit
#print axioms OFDMISAC.Paper2.Ranging.conditional_mean_at_zero
