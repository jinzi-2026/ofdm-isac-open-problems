import TwoLandscape

/-! # Every local maximizer on U(2) is a global maximizer

The sum of the first-entry powers under opposite real rotations
moves strictly towards the balanced value for small positive angles.
No gradient convention or Hessian hypothesis enters the argument.
-/
namespace OFDMISAC.Paper1.Landscape
open Finset Filter Topology
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Fourier (fourth fourth_eq_cpFreeL4Mat)
open OFDMISAC.Paper1.Guard (turn turn_unitary)
noncomputable section

def domain : Set Wave := {U | IsUnitaryMatrix 2 U}

private lemma lift_path (U : Wave) {P : Wave → Prop} (h : ∀ᶠ V in 𝓝 U, P V) :
    ∃ t : ℝ, 0 < t ∧ t < Real.pi ∧ P (path U t) ∧ P (path U (-t)) := by
  have ht : Tendsto (path U) (𝓝 (0 : ℝ)) (𝓝 U) := by
    simpa only [path_zero] using (continuous_path U).tendsto 0
  have hn : Tendsto (fun t => path U (-t)) (𝓝 (0 : ℝ)) (𝓝 U) := by
    simpa only [Function.comp_def,neg_zero,path_zero] using ((continuous_path U).comp continuous_neg).tendsto 0
  have h1 := (ht.eventually h).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have h2 := (hn.eventually h).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, t < Real.pi :=
    (eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds
  exact (h0.and (hp.and (h1.and h2))).exists

theorem local_balance (U : Wave) (hu : IsUnitaryMatrix 2 U)
    (hm : IsLocalMaxOn (fourth 2) domain U) : p U = 1/2 := by
  have hv : ∀ᶠ V in 𝓝 U, V ∈ domain → fourth 2 V ≤ fourth 2 U :=
    eventually_nhdsWithin_iff.mp hm
  rcases lt_trichotomy (p U) (1/2) with h|h|h
  · have hlt : ∀ᶠ V in 𝓝 U, p V < 1/2 :=
      continuous_p.continuousAt.eventually (gt_mem_nhds h)
    have e : ∀ᶠ V in 𝓝 U, V ∈ domain → p V ≤ p U := by
      filter_upwards [hv,hlt] with V hV h' hmem
      have he := hV hmem
      rw [formula V hmem,formula U hu] at he
      by_contra! hc
      linarith [mul_pos (sub_pos.mpr hc) (show 0 < 1-p V-p U by linarith)]
    obtain ⟨t,ht,hp,h1,h2⟩ := lift_path U e
    have hs := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ht hp)
    linarith [sym_step U hu t,h1 (path_unitary U hu t),h2 (path_unitary U hu (-t)),
      mul_pos hs (show 0 < 1 - 2*p U by linarith)]
  · exact h
  · have hgt : ∀ᶠ V in 𝓝 U, 1/2 < p V :=
      continuous_p.continuousAt.eventually (lt_mem_nhds h)
    have e : ∀ᶠ V in 𝓝 U, V ∈ domain → p U ≤ p V := by
      filter_upwards [hv,hgt] with V hV h' hmem
      have he := hV hmem
      rw [formula V hmem,formula U hu] at he
      by_contra! hc
      linarith [mul_pos (sub_pos.mpr hc) (show 0 < p V+p U-1 by linarith)]
    obtain ⟨t,ht,hp,h1,h2⟩ := lift_path U e
    have hs := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ht hp)
    linarith [sym_step U hu t,h1 (path_unitary U hu t),h2 (path_unitary U hu (-t)),
      mul_pos hs (show 0 < 2*p U-1 by linarith)]

theorem no_spurious (U : Wave) (hu : IsUnitaryMatrix 2 U) :
    (IsLocalMaxOn (fourth 2) domain U ↔ p U = 1/2) ∧
    (IsLocalMaxOn (fourth 2) domain U ↔ IsMaxOn (fourth 2) domain U) := by
  have h (he : p U = 1/2) : IsMaxOn (fourth 2) domain U := by
    rw [isMaxOn_iff]
    intro V hV
    rw [formula V hV,formula U hu,he]
    linarith [sq_nonneg (p V - 1/2)]
  have g (hg : IsMaxOn (fourth 2) domain U) : IsLocalMaxOn (fourth 2) domain U := by
    rw [isMaxOn_iff] at hg
    exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun V hV => hg V hV)
  exact ⟨⟨local_balance U hu,fun he => g (h he)⟩,
    ⟨fun hm => h (local_balance U hu hm), g⟩⟩

end
end OFDMISAC.Paper1.Landscape

#print axioms OFDMISAC.Paper1.Landscape.local_balance
#print axioms OFDMISAC.Paper1.Landscape.no_spurious
