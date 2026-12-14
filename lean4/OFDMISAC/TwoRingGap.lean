import TwoRingSupport

/-! # Strict comparison of the finite averages

After multiplying by the squared inner radius, only all-inner words
survive for a fixed small rotation. For OFDM we keep those words and
just one more word. It supplies a strict positive margin at t = 0.
No estimates uniform in the number of subcarriers are needed.
-/

namespace OFDMISAC.Paper2.Ranging.Rings
open Finset Filter
open scoped Topology
noncomputable section
variable {N : ℕ}

def term (t e : ℝ) (x : Word N) := e^2 / spread (profile t e x)

def limitTerm (t : ℝ) (x : Word N) :=
  if Small x then (spread (profile t 1 x))⁻¹ else 0

lemma term_inner {x : Word N} (hx : Small x) (t : ℝ) {e : ℝ} (he : 0 < e) :
    term t e x = limitTerm t x := by
  simp only [term, limitTerm, hx, ↓reduceIte]
  rw [profile_scale hx, scale_spread _ (sq_pos_of_pos he)]
  rw [div_mul_eq_div_div, div_self (sq_pos_of_pos he).ne', one_div]

lemma term_limit {t : ℝ} (hr : Regular N t) (x : Word N) :
    Tendsto (fun e => term t e x) (𝓝[>] (0 : ℝ)) (𝓝 (limitTerm t x)) := by
  by_cases h : Small x
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (term_inner h t he).symm
  have ht := (hr x).2 h
  have hn := profile_nn t 0 x
  have hd := tendsto_spread (p := fun e => profile t e x) (cont_profile_e t x) (mass_pos hn ht)
  have he : Tendsto (fun e : ℝ => e^2) (𝓝[>] (0 : ℝ)) (𝓝 (0^2 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.pow 2)
  have ez := he.div hd (spread_pos hn ht).ne'
  simp only [limitTerm, h, ↓reduceIte]
  simpa only [term, Pi.div_def, zero_pow (by decide : 2 ≠ 0), zero_div] using ez

lemma limit_at_zero (hN : 2 ≤ N) (x : Word N) :
    Tendsto (fun t => limitTerm t x) (𝓝[>] (0 : ℝ)) (𝓝 (limitTerm 0 x)) := by
  by_cases h : Small x
  · have ht := base_bins hN one_pos x
    have hn := profile_nn 0 1 x
    have hd := tendsto_spread (p := fun t => profile t 1 x) (cont_profile_t 1 x) (mass_pos hn ht)
    simp only [limitTerm, h, ↓reduceIte]
    exact hd.inv₀ (spread_pos hn ht).ne'
  simp only [limitTerm, h, ↓reduceIte]
  exact tendsto_const_nhds

/-- One outer symbol in the first bin, with all phases fixed. -/
def seed (N : ℕ) : Word N := fun i => (decide (i.val = 0),0)

private lemma seed_large (hN : 2 ≤ N) : ¬ Small (seed N) := by
  intro h
  have := h ⟨0,by omega⟩
  simp [seed] at this

lemma seed_le (hN : 2 ≤ N) {e : ℝ} (he : 0 < e) :
    1 / (N : ℝ) ≤ term 0 e (seed N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hw := profile_nn 0 e (seed N)
  have ht := base_bins hN he (seed N)
  have h : spread (profile 0 e (seed N)) ≤ (N : ℝ) * e^2 := by
    apply (spread_le _ (mass_pos hw ht) 0).trans
    calc
      _ ≤ ∑ _ : Fin N, e^2 := by
        refine sum_le_sum fun i _ => ?_
        rw [profile_zero, raw_norm he.le, sub_zero]
        by_cases hi : i.val = 0
        · simp [grid, hi, sq_nonneg]
        have hf : (i.val : ℝ) < N := by exact_mod_cast i.isLt
        have hj : grid i < 1 := (div_lt_one hn).mpr hf
        have hk : 0 ≤ grid i := by unfold grid; positivity
        simp only [seed, radius, hi, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
      _ = _ := by simp
  rw [term, div_le_div_iff₀ hn (spread_pos hw ht), one_mul, mul_comm (e^2)]
  exact h

private def retained (x : Word N) :=
  limitTerm 0 x + if x = seed N then 1 / (N : ℝ) else 0

private lemma lower (hN : 2 ≤ N) {e : ℝ} (he : 0 < e) (x : Word N) :
    retained x ≤ term 0 e x := by
  by_cases hs : x = seed N
  · subst x
    simp only [retained, limitTerm, seed_large hN, ↓reduceIte, zero_add]
    exact seed_le hN he
  simp only [retained, hs, ↓reduceIte, add_zero]
  by_cases h : Small x
  · exact (term_inner h 0 he).symm.le
  simp only [limitTerm, h, ↓reduceIte, term]
  exact div_nonneg (sq_nonneg _) (spread_pos (profile_nn _ _ _) (base_bins hN he x)).le

private lemma strict_margin (hN : 2 ≤ N) :
    ∑ x : Word N, limitTerm 0 x < ∑ x : Word N, retained x := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold retained
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  exact lt_add_of_pos_right _ (by positivity)

/-- Nested one-sided neighborhoods. First select the modulator, then
the radius. Both choices are independent of the physical parameters. -/
theorem strict_sum (hN : 2 ≤ N) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ e in 𝓝[>] (0 : ℝ),
      (∀ x : Word N, TwoBins (profile t e x)) ∧
      (∑ x : Word N, term t e x) < ∑ x : Word N, term 0 e x := by
  have h0 := tendsto_finsetSum univ (fun x _ => limit_at_zero hN x)
  filter_upwards [regular_near hN, h0.eventually_lt tendsto_const_nhds (strict_margin hN)]
    with t hr ht
  have h1 := tendsto_finsetSum univ (fun x _ => term_limit hr x)
  filter_upwards [mixed_bins hr, h1.eventually_lt tendsto_const_nhds ht, self_mem_nhdsWithin]
    with e hb he he0
  exact ⟨hb, he.trans_le (sum_le_sum fun x _ => lower hN he0 x)⟩

end
end OFDMISAC.Paper2.Ranging.Rings

#print axioms OFDMISAC.Paper2.Ranging.Rings.term_limit
#print axioms OFDMISAC.Paper2.Ranging.Rings.seed_le
#print axioms OFDMISAC.Paper2.Ranging.Rings.strict_sum
