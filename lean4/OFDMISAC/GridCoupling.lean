import Paper2_RangingCRBComplete
import Mathlib.Analysis.Calculus.MeanValue

/-! # Finite-grid coupling and Lipschitz pairing

Apply rearrangement to both signs of two Lipschitz functions tilted
by the grid. The mixed terms cancel. This gives a stronger constant
than the Taylor bound and does not require a second derivative.
-/

namespace OFDMISAC.Paper2.Coupling
open Finset
noncomputable section

variable {N : ℕ} {B : ℕ → ℕ → ℝ} {f c h : ℕ → ℝ} {L K : ℝ}

def Increasing (N : ℕ) (f : ℕ → ℝ) := ∀ i j, i ≤ j → j < N → f i ≤ f j

def GridLip (N : ℕ) (f c : ℕ → ℝ) (L : ℝ) :=
  ∀ i < N, ∀ j < N, |c i - c j| ≤ L * |f i - f j|

def pairing (N : ℕ) (B : ℕ → ℕ → ℝ) (c h : ℕ → ℝ) :=
  ∑ i ∈ range N, h i * (meanFreq N B c i - c i)

private def tilt (f c : ℕ → ℝ) (L : ℝ) (i : ℕ) := L * f i + c i

private lemma tilted (hf : Increasing N f) (hc : GridLip N f c L) :
    Increasing N (tilt f c L) := by
  intro i j hij hj
  have ht := hc j hj i (by omega)
  rw [abs_of_nonneg (sub_nonneg.mpr (hf i j hij hj))] at ht
  unfold tilt
  linarith [(abs_le.mp ht).1]

private lemma neg_lip (hc : GridLip N f c L) : GridLip N f (-c) L := by
  intro i hi j hj
  change |-c i - -c j| ≤ _
  rw [show -c i - -c j = -(c i - c j) by ring, abs_neg]
  exact hc i hi j hj

private lemma flip (N : ℕ) (B : ℕ → ℕ → ℝ) (f c h : ℕ → ℝ) (L K : ℝ) :
    pairing N B (tilt f c L) (tilt f h K) + pairing N B (tilt f (-c) L) (tilt f (-h) K) =
      2 * (L*K*pairing N B f f + pairing N B c h) := by
  unfold pairing
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e (g : ℕ → ℝ) : meanFreq N B (tilt f g L) i =
      L * meanFreq N B f i + meanFreq N B g i := by
    rw [meanFreq, meanFreq, meanFreq, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold tilt; ring
  have en : meanFreq N B (-c) i = -meanFreq N B c i := by
    simp [meanFreq, sum_neg_distrib]
  rw [e,e,en]
  simp only [tilt,Pi.neg_apply]
  ring

private lemma loss (hB : IsDoublyStochastic N B) (hf : Increasing N f)
    (hm : Increasing N (meanFreq N B f)) :
    -pairing N B f f ≤ sRmsDispersion N B f := by
  obtain ⟨e,he,_⟩ := L2_5_birkhoff_rearrangement_and_commutator N B f hB hf hm
  have eq : ∑ i ∈ range N, (meanFreq N B f i - f i)^2 =
      -2 * pairing N B f f - sRmsDispersion N B f := by
    rw [e, pairing, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith

private lemma upper (hB : IsDoublyStochastic N B) (hf : Increasing N f)
    (hm : Increasing N (meanFreq N B f)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (hc : GridLip N f c L) (hh : GridLip N f h K) :
    pairing N B c h ≤ L*K*sRmsDispersion N B f := by
  have hp : pairing N B (tilt f c L) (tilt f h K) ≤ 0 :=
    monotone_pairing _ _ _ _ hB (tilted hf hc) (tilted hf hh)
  have hn : pairing N B (tilt f (-c) L) (tilt f (-h) K) ≤ 0 :=
    monotone_pairing _ _ _ _ hB (tilted hf (neg_lip hc)) (tilted hf (neg_lip hh))
  have e := add_nonpos hp hn
  rw [flip] at e
  linarith [mul_le_mul_of_nonneg_left (loss hB hf hm) (mul_nonneg hl hk)]

/-- Strengthening of F6_L2 for samples of any two Lipschitz functions. -/
theorem lipschitz_pairing (hB : IsDoublyStochastic N B) (hf : Increasing N f)
    (hm : Increasing N (meanFreq N B f)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (hc : GridLip N f c L) (hh : GridLip N f h K) :
    |∑ i ∈ range N, (meanFreq N B c i - c i) * h i| ≤ L*K*sRmsDispersion N B f := by
  have hp := upper hB hf hm hl hk hc hh
  have hn := upper hB hf hm hl hk hc (neg_lip hh)
  have e : ∑ i ∈ range N, (meanFreq N B c i - c i) * h i = pairing N B c h :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, abs_le]
  refine ⟨?_, hp⟩
  simp only [pairing,Pi.neg_apply,neg_mul,sum_neg_distrib] at hn
  unfold pairing
  linarith

lemma sampled {g : ℝ → ℝ} (hf : ∀ i < N, f i ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g t)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv g t| ≤ L) :
    GridLip N f (g ∘ f) L := by
  intro i hi j hj
  have hn (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖deriv g t‖ ≤ L := by
    simpa only [Real.norm_eq_abs] using hg t ht
  simpa only [Real.norm_eq_abs, Function.comp_apply] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hd hn (hf j hj) (hf i hi)

lemma nonneg (hB : IsDoublyStochastic N B) (g : ℕ → ℝ) :
    0 ≤ sRmsDispersion N B g := by
  exact sum_nonneg fun i hi => sum_nonneg fun j hj =>
    mul_nonneg (hB.1 i (mem_range.mp hi) j (mem_range.mp hj)) (sq_nonneg _)

/-- The stated constant in Lemma F6_L2 follows even without using
the test-function supremum or the second derivative bound. -/
theorem F6_L2 {g : ℝ → ℝ} {H M : ℝ}
    (hB : IsDoublyStochastic N B) (hf : Increasing N f)
    (hm : Increasing N (meanFreq N B f)) (hf' : ∀ i < N, f i ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g t)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv g t| ≤ L)
    (hl : 0 ≤ L) (hk : 0 ≤ K) (hh : GridLip N f h K) (hH : 0 ≤ H) (hM : 0 ≤ M) :
    |∑ i ∈ range N, (meanFreq N B (g ∘ f) i - g (f i)) * h i| ≤
      (3 * H * M + 2 * L * K) * sRmsDispersion N B f := by
  apply (lipschitz_pairing hB hf hm hl hk (sampled hf' hd hg) hh).trans
  exact mul_le_mul_of_nonneg_right
    (by linarith [mul_nonneg hH hM, mul_nonneg hl hk]) (nonneg hB f)

lemma row_shift (hB : IsDoublyStochastic N B) (g : ℕ → ℝ) (i : ℕ) (hi : i < N) (a : ℝ) :
    ∑ j ∈ range N, B i j * (g j - a)^2 =
    ∑ j ∈ range N, B i j * (g j - meanFreq N B g i)^2 + (meanFreq N B g i - a)^2 := by
  have e (v : ℝ) : ∑ j ∈ range N, B i j * (g j - v)^2 =
      (∑ j ∈ range N, B i j * g j ^ 2) - 2 * v * meanFreq N B g i + v^2 := by
    rw [meanFreq, mul_sum]
    have hv : v^2 = ∑ j ∈ range N, v^2 * B i j := by rw [← mul_sum, hB.2.1 i hi, mul_one]
    rw [hv, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e, e]
  ring

lemma transport (hB : IsDoublyStochastic N B) (g a : ℕ → ℝ) :
    (∑ i ∈ range N, ∑ j ∈ range N, B i j * (g j - a i)^2) =
      sRmsDispersion N B g + ∑ i ∈ range N, (meanFreq N B g i - a i)^2 := by
  rw [sRmsDispersion, ← sum_add_distrib]
  exact sum_congr rfl fun i hi => row_shift hB g i (mem_range.mp hi) (a i)

theorem variance_contraction (hB : IsDoublyStochastic N B) (hc : GridLip N f c L) :
    sRmsDispersion N B c ≤ L^2 * sRmsDispersion N B f := by
  have pair (g : ℕ → ℝ) (i : ℕ) (hi : i < N) :
      (∑ j ∈ range N, ∑ k ∈ range N, B i j * (B i k * (g k - g j)^2)) =
      2 * (∑ j ∈ range N, B i j * (g j - meanFreq N B g i)^2) := by
    simp_rw [← mul_sum]
    rw [sum_congr (show range N = range N from rfl) (fun j _ =>
      congrArg (B i j * ·) (row_shift hB g i hi (g j)))]
    simp only [mul_add]
    rw [sum_add_distrib, ← sum_mul, hB.2.1 i hi, one_mul, two_mul]
    congr 1
    exact sum_congr rfl fun j _ => by rw [sub_sq_comm]
  rw [sRmsDispersion, sRmsDispersion, mul_sum]
  refine sum_le_sum fun i hi => ?_
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← pair c i (mem_range.mp hi), mul_left_comm 2, ← pair f i (mem_range.mp hi), mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (hc k (mem_range.mp hk) j (mem_range.mp hj)) 2
  rw [sq_abs, mul_pow, sq_abs] at h
  rw [mul_left_comm (L^2), mul_left_comm (L^2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (hB.1 _ (mem_range.mp hi) _ (mem_range.mp hk)))
    (hB.1 _ (mem_range.mp hi) _ (mem_range.mp hj))

theorem coupled_energy (hB : IsDoublyStochastic N B) (hf : Increasing N f)
    (hm : Increasing N (meanFreq N B f)) (hc : GridLip N f c L) :
    sRmsDispersion N B c + (∑ i ∈ range N, (meanFreq N B c i - c i)^2)
      ≤ 2 * L^2 * sRmsDispersion N B f := by
  have h := (L2_5_birkhoff_rearrangement_and_commutator N B f hB hf hm).2.1
  rw [← transport hB]
  calc
    _ ≤ L^2 * ∑ i ∈ range N, ∑ j ∈ range N, B i j * (f j - f i)^2 := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hv := pow_le_pow_left₀ (abs_nonneg _) (hc j (mem_range.mp hj) i (mem_range.mp hi)) 2
      rw [sq_abs, mul_pow, sq_abs] at hv
      rw [mul_left_comm (L^2)]
      exact mul_le_mul_of_nonneg_left hv (hB.1 _ (mem_range.mp hi) _ (mem_range.mp hj))
    _ ≤ _ := by
      rw [transport hB]
      linarith [mul_le_mul_of_nonneg_left h (sq_nonneg L)]

end
end OFDMISAC.Paper2.Coupling

#print axioms OFDMISAC.Paper2.Coupling.lipschitz_pairing
#print axioms OFDMISAC.Paper2.Coupling.F6_L2
#print axioms OFDMISAC.Paper2.Coupling.variance_contraction
#print axioms OFDMISAC.Paper2.Coupling.coupled_energy
