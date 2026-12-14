import SingleTarget
import TwoRingGap

/-! # The unconditional two-ring counterexample for every finite N >= 4

Theorem R1a is existential in the modulator. We use a rank-one rotation
instead of the manuscript's two-by-two blocks. The comparison and strict
positive definiteness refer to the original physical Fisher matrices.
-/

namespace OFDMISAC.Paper2.Ranging.Rings
open Finset Filter
open scoped Topology
noncomputable section
variable {N : ℕ}

private lemma active (hN : 2 ≤ N) {t e : ℝ} (x : Word N)
    (ht : TwoBins (profile t e x)) :
    TwoBins (powers (law e).sym (waveform N t) x) := by
  rw [waveform_powers hN]
  obtain ⟨i,j,hij,hi,hj⟩ := ht
  have hp := sq_pos_of_pos (scale_pos e)
  exact ⟨i,j,hij,mul_pos hp hi,mul_pos hp hj⟩

private def factor (N : ℕ) (e s a b : ℝ) :=
  (1/8 : ℝ)^N * s / (8 * Real.pi^2 * (a^2+b^2) * scale e ^ 2 * e ^ 2)

private lemma average_formula (hN : 2 ≤ N) {t e s a b : ℝ}
    (he : 0 < e) (ht : ∀ x : Word N, TwoBins (profile t e x))
    (hs : 0 < s) (hb : a^2 + b^2 ≠ 0) (τ : ℝ) :
    average (law e) (waveform N t) (cost (oneTarget N s τ a b)) =
    factor N e s a b * ∑ x : Word N, term t e x := by
  rw [average, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hm : wordMass (law e) x = (1/8 : ℝ)^N := by simp [wordMass, law]
  have hw (i : Fin N) : 0 ≤ powers (law e).sym (waveform N t) x i := sq_nonneg _
  rw [hm, physical_cost _ hw (active hN x (ht x)) hs hb, waveform_powers hN,
    scale_spread _ (sq_pos_of_pos (scale_pos e)), factor, term]
  have hd := spread_pos (profile_nn t e x) (ht x)
  have hc := scale_pos e
  field_simp

/-- Both matrices are positive definite on *every* word. The inequality
uses the full product expectation of the delay trace of the inverse. -/
def BeatsOFDM (d : Law Letter) (U : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ (τ : ℝ) (β : ℂ) (s : ℝ), β ≠ 0 → 0 < s →
    let D := oneTarget N s τ β.re β.im
    (∀ x : Word N, (fisher D (powers d.sym U x)).PosDef ∧
      (fisher D (powers d.sym (Paper1.idftMatrix N) x)).PosDef) ∧
    average d U (cost D) < average d (Paper1.idftMatrix N) (cost D)

private lemma transfer (hN : 2 ≤ N) {t e : ℝ} (he : 0 < e)
    (ht : ∀ x : Word N, TwoBins (profile t e x))
    (hlt : (∑ x : Word N, term t e x) < ∑ x : Word N, term 0 e x) :
    BeatsOFDM (law e) (waveform N t) := by
  intro τ β s hβ hs
  dsimp only
  have hb : 0 < β.re ^ 2 + β.im ^ 2 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hβ)
  have hp : 0 < factor N e s β.re β.im := by
    unfold factor
    have := scale_pos e
    positivity
  have h0 := base_bins hN he
  have pos (r : ℝ) (hr : ∀ x : Word N, TwoBins (profile r e x)) (x : Word N) :
      (fisher (oneTarget N s τ β.re β.im) (powers (law e).sym (waveform N r) x)).PosDef := by
    have hn (i : Fin N) : 0 ≤ powers (law e).sym (waveform N r) x i := sq_nonneg _
    exact (physical_pos_iff _ hn hs hb.ne').mpr ((spread_criterion _ hn).mpr (active hN _ (hr x)))
  rw [← waveform_zero N]
  refine ⟨fun x => ⟨pos t ht x,pos 0 h0 x⟩,?_⟩
  rw [average_formula hN he ht hs hb.ne', average_formula hN he h0 hs hb.ne']
  exact mul_lt_mul_of_pos_left hlt hp

/-- In each dimension the order of choices is t, e, then all targets.
The parameters may depend on N. -/
theorem small_parameters (hN : 4 ≤ N) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ e in 𝓝[>] (0 : ℝ),
      0 < t ∧ 0 < e ∧ e < 1 ∧ BeatsOFDM (law e) (waveform N t) := by
  have hn : 2 ≤ N := by omega
  filter_upwards [strict_sum hn, self_mem_nhdsWithin] with t ht ht0
  have hu : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [ht, self_mem_nhdsWithin, hu] with e h he he1
  exact ⟨ht0,he,he1,transfer hn he h.1 h.2⟩

/-- Manuscript Theorem R1a, with an explicit alternative family of
unitaries and an injective uniform constellation of cardinality eight. -/
theorem two_ring_refutation (N : ℕ) (hN : 4 ≤ N) :
    ∃ t e : ℝ, 0 < t ∧ 0 < e ∧ e < 1 ∧
      Function.Injective (law e).sym ∧ Fintype.card Letter = 8 ∧
      (∀ i, (law e).p i = 1/8) ∧ Admissible (law e) ∧
      Paper1.IsUnitaryMatrix N (waveform N t) ∧ BeatsOFDM (law e) (waveform N t) := by
  obtain ⟨t,ht⟩ := (small_parameters hN).exists
  obtain ⟨e,ht0,he,heu,h⟩ := ht.exists
  obtain ⟨hi,hc,hp⟩ := eight_points he heu
  exact ⟨t,e,ht0,he,heu,hi,hc,hp,admissible he,waveform_unitary (by omega) t,h⟩

end
end OFDMISAC.Paper2.Ranging.Rings

#print axioms OFDMISAC.Paper2.Ranging.Rings.small_parameters
#print axioms OFDMISAC.Paper2.Ranging.Rings.two_ring_refutation
