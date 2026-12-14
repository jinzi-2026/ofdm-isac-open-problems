import RangingSpread

/-! # Positive definiteness and the exact single-target cost

The quadratic form is a sum of two squares per active subcarrier. Two
distinct frequencies determine all three coordinates when the gain is
nonzero. A single frequency leaves an explicit null direction.
-/

namespace OFDMISAC.Paper2.Ranging
open Finset Matrix
open scoped Matrix
noncomputable section

variable {N : ℕ} {s τ a b : ℝ}

private def sqPair (a b f : ℝ) (x : Fin 3 → ℝ) :=
  (x 1 + 2 * Real.pi * b * f * x 0)^2 + (x 2 - 2 * Real.pi * a * f * x 0)^2

private lemma form (w : Fin N → ℝ) (x : Fin 3 → ℝ) :
    star x ⬝ᵥ (fisher (single N s τ a b) w *ᵥ x) =
    (2 / s) * ∑ n, w n * sqPair a b (grid n) x := by
  have h3 (g : Fin 3 → ℝ) : ∑ i, g i = g 0 + g 1 + g 2 := by
    simp [Fin.sum_univ_succ, add_assoc]
  simp only [dotProduct, mulVec, h3, Pi.star_apply, star_trivial, fisher, single,
    sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  have trig := Real.sin_sq_add_cos_sq (2 * Real.pi * grid n * τ)
  have e (y : ℝ) : y =
      y * (Real.sin (2 * Real.pi * grid n * τ)^2 + Real.cos (2 * Real.pi * grid n * τ)^2) := by
    rw [trig, mul_one]
  apply Eq.trans _ (e _).symm
  simp only [sqPair, gradReSignal, gradImSignal]
  ring


/-- The dependence on target delay cancels in the real Gram matrix. -/
theorem delay_independent (w : Fin N → ℝ) :
    fisher (oneTarget N s τ a b) w = fisher (oneTarget N s 0 a b) w := by
  rw [single_target_fisher, single_target_fisher]
  suffices h : fisher (single N s τ a b) w = fisher (single N s 0 a b) w by rw [h]
  ext i j
  refine sum_congr rfl fun n _ => ?_
  have e (y : ℝ) : y =
      y * (Real.sin (2 * Real.pi * grid n * τ)^2 + Real.cos (2 * Real.pi * grid n * τ)^2) := by
    rw [Real.sin_sq_add_cos_sq, mul_one]
  apply Eq.trans _ (e _).symm
  fin_cases i <;> fin_cases j <;>
    simp only [single, gradReSignal, gradImSignal, mul_zero, Real.sin_zero, Real.cos_zero] <;> ring

private lemma hermitian (w : Fin N → ℝ) :
    (fisher (single N s τ a b) w).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, fisher, single]
  exact sum_congr rfl fun _ _ => by ring

private lemma null_pair {x : Fin 3 → ℝ} {u v : ℝ} (huv : u ≠ v)
    (hb : a^2 + b^2 ≠ 0) (hu : sqPair a b u x = 0) (hv : sqPair a b v x = 0) :
    x = 0 := by
  have both (f : ℝ) (hf : sqPair a b f x = 0) :
      x 1 + 2 * Real.pi * b * f * x 0 = 0 ∧ x 2 - 2 * Real.pi * a * f * x 0 = 0 := by
    unfold sqPair at hf
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 2 - 2 * Real.pi * a * f * x 0)]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 1 + 2 * Real.pi * b * f * x 0)])⟩
  obtain ⟨h1,h2⟩ := both _ hu
  obtain ⟨h3,h4⟩ := both _ hv
  have h0 : x 0 = 0 := by
    by_contra hn
    have ht : 2 * Real.pi * (u - v) * x 0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr huv)) hn
    have ha : a = 0 := (mul_eq_zero.mp
      (show 2 * Real.pi * (u - v) * x 0 * a = 0 by linarith)).resolve_left ht
    have hbb : b = 0 := (mul_eq_zero.mp
      (show 2 * Real.pi * (u - v) * x 0 * b = 0 by linarith)).resolve_left ht
    exact hb (by simp [ha,hbb])
  simp only [h0, mul_zero, add_zero, sub_zero] at h1 h2
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem single_pos_iff (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : 0 < s) (hb : a^2 + b^2 ≠ 0) :
    (fisher (single N s τ a b) w).PosDef ↔ TwoBins w := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_,h⟩
    by_contra he
    have singleFreq : ∃ c : ℝ, ∀ i, 0 < w i → grid i = c := by
      by_cases h' : ∃ i, 0 < w i
      · obtain ⟨i,hi⟩ := h'
        exact ⟨grid i, fun j hj => congrArg grid (by
          by_contra hn
          exact he ⟨j,i,hn,hj,hi⟩)⟩
      exact ⟨0, fun j hj => (h' ⟨j,hj⟩).elim⟩
    obtain ⟨c,hc⟩ := singleFreq
    let x : Fin 3 → ℝ := ![1,-(2 * Real.pi * b * c),2 * Real.pi * a * c]
    have hn : x ≠ 0 := fun hx => by simpa [x] using congrFun hx 0
    have hp := h hn
    rw [form] at hp
    have hz : ∑ i, w i * sqPair a b (grid i) x = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rcases (hw i).eq_or_lt with e|e
      · rw [← e, zero_mul]
      rw [hc i e]
      simp [sqPair,x]
    simp [hz] at hp
  · rintro ⟨i,j,hij,hi,hj⟩
    refine ⟨hermitian w, ?_⟩
    intro x hx
    rw [form]
    apply mul_pos (by positivity)
    have hn (k : Fin N) (_ : k ∈ univ) : 0 ≤ w k * sqPair a b (grid k) x :=
      mul_nonneg (hw k) (by unfold sqPair; positivity)
    refine lt_of_le_of_ne (sum_nonneg hn) ?_
    intro he
    have hz := (sum_eq_zero_iff_of_nonneg hn).mp he.symm
    exact hx (null_pair (grid_inj.ne hij) hb ((mul_eq_zero.mp (hz i (mem_univ _))).resolve_left hi.ne')
      ((mul_eq_zero.mp (hz j (mem_univ _))).resolve_left hj.ne'))

theorem physical_pos_iff (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : 0 < s) (hb : a^2 + b^2 ≠ 0) :
    (fisher (oneTarget N s τ a b) w).PosDef ↔ 0 < mass w ∧ 0 < spread w := by
  rw [spread_criterion w hw, ← single_pos_iff (τ := τ) w hw hs hb, single_target_fisher]
  constructor
  · intro h
    exact h.submatrix axis.symm.injective
  · exact fun h => h.submatrix axis.injective

theorem physical_cost (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : TwoBins w)
    (hs : 0 < s) (hb : a^2 + b^2 ≠ 0) :
    cost (oneTarget N s τ a b) w = s / (8 * Real.pi^2 * (a^2+b^2) * spread w) := by
  let v : ℕ → ℝ := fun i => if h : i < N then w ⟨i,h⟩ else 0
  have he : (fun i : Fin N => v i.val) = w := by funext i; simp [v]
  have hv : ∀ i ∈ range N, 0 ≤ v i := fun i h => by
    simp only [v, mem_range.mp h, ↓reduceDIte]
    exact hw _
  have hm : ∑ i ∈ range N, v i = mass w := by rw [← Fin.sum_univ_eq_sum_range, he]; rfl
  have hd : crbDenomD N v (fun n => (n : ℝ) / N) = spread w := by
    simp only [crbDenomD, ← Fin.sum_univ_eq_sum_range, spread, first, second, mass, grid,
      v, Fin.isLt, ↓reduceDIte]
  have hp := (single_pos_iff (τ := τ) w hw hs hb).mpr ht
  have hi := hp.isUnit
  have e := single_crb_formula N s τ a b v hs hb hv (hm.symm ▸ mass_pos hw ht)
    (hd.symm ▸ (spread_pos hw ht).ne') (by rw [he]; exact hi)
  rw [he, hd] at e
  rw [single_target_cost, e]

end
end OFDMISAC.Paper2.Ranging

#print axioms OFDMISAC.Paper2.Ranging.single_pos_iff
#print axioms OFDMISAC.Paper2.Ranging.physical_pos_iff
#print axioms OFDMISAC.Paper2.Ranging.physical_cost

#print axioms OFDMISAC.Paper2.Ranging.delay_independent
