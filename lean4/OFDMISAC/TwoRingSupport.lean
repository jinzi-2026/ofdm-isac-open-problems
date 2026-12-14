import TwoRingModulator

/-! # The two small parameters in the finite-dimensional construction

First fix a small positive rotation t. At radius zero every word with an
outer-ring letter has at least two active frequencies after mixing. Words
consisting of inner-ring letters scale exactly with the squared radius.
-/

namespace OFDMISAC.Paper2.Ranging.Rings
open Finset Filter
open scoped Topology
noncomputable section
variable {N : ℕ}

def Small (x : Word N) : Prop := ∀ i, (x i).1 = false

instance (x : Word N) : Decidable (Small x) := by unfold Small; infer_instance

lemma indices (hN : 2 ≤ N) (i : Fin N) : ∃ j, i ≠ j := by
  by_cases h : i.val = 0
  · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp [h] at this⟩
  exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e)⟩

lemma all_bins {w : Fin N → ℝ} (hN : 2 ≤ N) (hw : ∀ i, 0 < w i) : TwoBins w := by
  let i : Fin N := ⟨0,by omega⟩
  obtain ⟨j,h⟩ := indices hN i
  exact ⟨i,j,h,hw _,hw _⟩

lemma base_bins (hN : 2 ≤ N) {e : ℝ} (he : 0 < e) (x : Word N) : TwoBins (profile 0 e x) := by
  apply all_bins hN
  intro i
  rw [profile_zero]
  exact sq_pos_of_pos (norm_pos_iff.mpr (raw_ne he _))

lemma profile_scale {x : Word N} (hx : Small x) (t e : ℝ) :
    profile t e x = fun i => e^2 * profile t 1 x i := by
  have h (i : Fin N) : raw e (x i) = (e : ℂ) * raw 1 (x i) := by simp [raw, radius, hx i]
  funext i
  have he : amp t e x i = (e : ℂ) * amp t 1 x i := by
    simp only [amp, h, ← mul_sum]
    ring
  rw [profile, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rfl

lemma cont_profile_t (e : ℝ) (x : Word N) (i : Fin N) :
    Continuous fun t => profile t e x i := by
  unfold profile amp
  exact (continuous_const.add ((continuous_alpha N).mul continuous_const)).norm.pow _

lemma cont_profile_e (t : ℝ) (x : Word N) (i : Fin N) :
    Continuous fun e => profile t e x i := by
  have h (j : Fin N) : Continuous fun e => raw e (x j) := by
    by_cases hx : (x j).1 = true <;> simp [raw, radius, hx] <;> fun_prop
  exact ((h i).add (continuous_const.mul (continuous_finsetSum _ fun j _ => h j))).norm.pow _

lemma tendsto_spread {p : ℝ → Fin N → ℝ} {t : ℝ}
    (hc : ∀ i, Continuous fun u => p u i) (hm : 0 < mass (p t)) :
    Tendsto (fun u => spread (p u)) (𝓝[>] t) (𝓝 (spread (p t))) := by
  have h0 : Continuous fun u => mass (p u) := continuous_finsetSum _ fun i _ => hc i
  have h1 : Continuous fun u => first (p u) :=
    continuous_finsetSum _ fun i _ => (hc i).mul continuous_const
  have h2 : Continuous fun u => second (p u) :=
    continuous_finsetSum _ fun i _ => (hc i).mul continuous_const
  exact (h2.continuousWithinAt.tendsto.sub
    (((h1.continuousWithinAt.tendsto).pow 2).div (h0.continuousWithinAt.tendsto) hm.ne'))

lemma keep_bins {p : ℝ → Fin N → ℝ} (hc : ∀ i, Continuous fun u => p u i)
    (h : TwoBins (p 0)) : ∀ᶠ t in 𝓝[>] (0 : ℝ), TwoBins (p t) := by
  obtain ⟨i,j,hij,hi,hj⟩ := h
  have hp (k : Fin N) (hk : 0 < p 0 k) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t k :=
    tendsto_const_nhds.eventually_lt (hc k).continuousWithinAt.tendsto hk
  filter_upwards [hp i hi, hp j hj] with t ht hu
  exact ⟨i,j,hij,ht,hu⟩

lemma large_bins (hN : 2 ≤ N) (x : Word N) (hx : ¬ Small x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), TwoBins (profile t 0 x) := by
  have hi : ∃ i, (x i).1 = true := by
    by_contra h
    exact hx fun i => Bool.eq_false_iff.mpr fun ht => h ⟨i,ht⟩
  obtain ⟨i,hi⟩ := hi
  have big (k : Fin N) (hk : (x k).1 = true) : 0 < profile 0 0 x k := by
    rw [profile_zero, raw_norm le_rfl]
    simp [radius,hk]
  by_cases ht : ∃ j, i ≠ j ∧ (x j).1 = true
  · obtain ⟨j,hij,hj⟩ := ht
    exact keep_bins (p := fun t => profile t 0 x) (cont_profile_t 0 x)
      ⟨i,j,hij,big _ hi,big _ hj⟩
  obtain ⟨j,hij⟩ := indices hN i
  have hzero (k : Fin N) (hk : k ≠ i) : raw 0 (x k) = 0 := by
    have e : (x k).1 = false := Bool.eq_false_iff.mpr fun h => ht ⟨k,Ne.symm hk,h⟩
    simp [raw,radius,e]
  have hs : ∑ k, raw 0 (x k) = raw 0 (x i) :=
    sum_eq_single i (fun k _ hk => hzero k hk) (by simp)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < profile t 0 x i :=
    tendsto_const_nhds.eventually_lt (cont_profile_t 0 x i).continuousWithinAt.tendsto (big _ hi)
  filter_upwards [hp, self_mem_nhdsWithin] with t hti ht0
  refine ⟨i,j,hij,hti,?_⟩
  rw [profile, amp, hzero _ hij.symm, zero_add, hs]
  exact sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (alpha_ne hN ht0)
    (norm_pos_iff.mp (by rw [raw_norm le_rfl]; simp [radius,hi]))))

def Regular (N : ℕ) (t : ℝ) :=
  ∀ x : Word N, TwoBins (profile t 1 x) ∧ (¬ Small x → TwoBins (profile t 0 x))

theorem regular_near (hN : 2 ≤ N) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Regular N t := by
  unfold Regular
  rw [eventually_all]
  intro x
  have hp := keep_bins (p := fun t => profile t 1 x) (cont_profile_t 1 x)
    (base_bins hN one_pos x)
  by_cases h : Small x
  · exact hp.mono fun _ ht => ⟨ht, fun hh => (hh h).elim⟩
  filter_upwards [hp, large_bins hN x h] with t ht hu
  exact ⟨ht,fun _ => hu⟩

theorem mixed_bins {t : ℝ} (hr : Regular N t) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ x : Word N, TwoBins (profile t e x) := by
  rw [eventually_all]
  intro x
  by_cases h : Small x
  · filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    rw [profile_scale h]
    obtain ⟨i,j,hij,hi,hj⟩ := (hr x).1
    exact ⟨i,j,hij,mul_pos (sq_pos_of_pos he) hi,mul_pos (sq_pos_of_pos he) hj⟩
  exact keep_bins (p := fun e => profile t e x) (cont_profile_e t x) ((hr x).2 h)

end
end OFDMISAC.Paper2.Ranging.Rings

#print axioms OFDMISAC.Paper2.Ranging.Rings.regular_near
#print axioms OFDMISAC.Paper2.Ranging.Rings.mixed_bins
