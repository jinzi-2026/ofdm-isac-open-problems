import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Combination

/-! # Exact barycenters without a closedness assumption
A supporting functional at a missing mean must be constant almost surely.
We then descend to a lower-dimensional affine subspace. -/
namespace OFDMISAC.Paper3.Population
open MeasureTheory Set Module
noncomputable section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : X → E} {s : Set E}

lemma reduce_dim (h : Integrable f μ) (hs : Convex ℝ s)
    (ha : ∀ᵐ x ∂μ, f x ∈ s) (hn : (∫ x, f x ∂μ) ∉ s) :
    ∃ (T : Submodule ℝ E) (b : E), T ≠ ⊤ ∧ ∀ᵐ x ∂μ, f x - b ∈ T := by
  by_cases hi : (interior s).Nonempty
  · let b := ∫ x, f x ∂μ
    obtain ⟨L,ne,hL⟩ := geometric_hahn_banach_of_nonempty_interior_point hs
      (fun hin => hn (interior_subset hin)) hi
    refine ⟨L.ker,b,?_,?_⟩
    · intro he
      apply ne
      ext x
      change L x = 0
      exact show x ∈ L.ker by rw [he]; trivial
    · have he : (fun x => L b - L (f x)) =ᵐ[μ] 0 := by
        apply (integral_eq_zero_iff_of_nonneg_ae _ ((integrable_const _).sub
          (L.integrable_comp h))).mp
        · change (∫ x, L b - L (f x) ∂μ) = 0
          rw [integral_sub (integrable_const _) (L.integrable_comp h),
            L.integral_comp_comm h]
          simp [b]
        · exact ha.mono fun x hx => sub_nonneg.mpr (hL _ hx)
      filter_upwards [he] with x hx
      change L (f x - b) = 0
      rw [map_sub,sub_eq_zero]
      exact (sub_eq_zero.mp hx).symm
  · obtain ⟨x,hx⟩ := ha.exists
    have hb := mem_affineSpan ℝ hx
    refine ⟨(affineSpan ℝ s).direction, f x,fun eq => hi ?_,?_⟩
    · exact hs.interior_nonempty_iff_affineSpan_eq_top.mpr
        ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨_,hb⟩).mp eq)
    · exact ha.mono fun _ hy => AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hy) hb

theorem barycenter {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : X → F} {s : Set F} (h : Integrable f μ) (hs : Convex ℝ s)
    (ha : ∀ᵐ x ∂μ, f x ∈ s) : (∫ x, f x ∂μ) ∈ s := by
  by_contra hn
  obtain ⟨T,b,ht,hf⟩ := reduce_dim h hs ha hn
  obtain ⟨p,hp⟩ := T.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr T.subtype_injective)
  let g := fun x => p (f x - b)
  have hg : Integrable g μ := p.toContinuousLinearMap.integrable_comp (h.sub (integrable_const b))
  have he : (fun x => (g x : F) + b) =ᵐ[μ] f := by
    filter_upwards [hf] with x hx
    have eq : g x = (⟨f x - b,hx⟩ : T) :=
      DFunLike.congr_fun hp (⟨f x - b,hx⟩ : T)
    rw [eq]
    exact sub_add_cancel _ _
  let t := {y : T | (y : F) + b ∈ s}
  have hc : Convex ℝ t := by
    intro x hx y hy u v hu hv huv
    change u • (x : F) + v • (y : F) + b ∈ s
    have hh := hs (show (x : F) + b ∈ s from hx) (show (y : F) + b ∈ s from hy) hu hv huv
    rwa [smul_add,smul_add,add_add_add_comm,← add_smul,huv,one_smul] at hh
  have ht' : ∀ᵐ x ∂μ, g x ∈ t := by
    filter_upwards [he,ha] with x hx hy
    exact show (g x : F) + b ∈ s from hx.symm ▸ hy
  have hm : ((∫ x, g x ∂μ) : T) ∈ t := barycenter hg hc ht'
  apply hn
  rw [← integral_congr_ae he]
  change (∫ x, T.subtypeL (g x) + b ∂μ) ∈ s
  rw [integral_add (T.subtypeL.integrable_comp hg) (integrable_const b),
    T.subtypeL.integral_comp_comm hg]
  simpa using (show T.subtypeL (∫ x, g x ∂μ) + b ∈ s from hm)
termination_by finrank ℝ F
decreasing_by exact Submodule.finrank_lt ht

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.reduce_dim
#print axioms OFDMISAC.Paper3.Population.barycenter
