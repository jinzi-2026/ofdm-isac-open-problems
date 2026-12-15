import SwapGradient
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The quadratic gradient estimate from the third derivative bound (Paper 2)

We use a uniform operator norm bound 2*K
for the third derivative. The value F(0) need not vanish.
-/

namespace OFDMISAC.Paper2.Ranging.Exchange
noncomputable section
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {F : E → ℝ} {K : ℝ}

def d₁ (F : E → ℝ) := fderiv ℝ F
def d₂ (F : E → ℝ) := fderiv ℝ (d₁ F)
def derivativeNorm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : E → G) (z : E) : ℝ := ‖fderiv ℝ g z‖

structure ThirdBound (F : E → ℝ) (s : Set E) (K : ℝ) : Prop where
  convex : Convex ℝ s
  origin : (0:E) ∈ s
  nonneg : 0 ≤ K
  diff : ∀ z ∈ s, DifferentiableAt ℝ F z
  diff₁ : ∀ z ∈ s, DifferentiableAt ℝ (d₁ F) z
  diff₂ : ∀ z ∈ s, DifferentiableAt ℝ (d₂ F) z
  zero₁ : d₁ F 0 = 0
  zero₂ : d₂ F 0 = 0
  bound : ∀ z ∈ s, derivativeNorm (d₂ F) z ≤ 2*K

theorem ThirdBound.hessian (a : ThirdBound F s K) {z : E} (hz : z ∈ s) :
    ‖d₂ F z‖ ≤ 2*K*‖z‖ := by
  have h := a.convex.norm_image_sub_le_of_norm_fderiv_le
    a.diff₂ (fun z hz => a.bound z hz) a.origin hz
  simpa only [a.zero₂,sub_zero] using h

theorem ThirdBound.gradient (a : ThirdBound F s K) : Gradient F s K := by
  refine ⟨a.convex,a.nonneg,a.diff,?_⟩
  intro z hz
  let r : ℝ → E := fun t => t • z
  let h := d₁ F ∘ r
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : r t ∈ s := by
    have h0 := a.convex a.origin hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simpa [r] using h0
  have deriv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt h (d₂ F (r t) z) t := by
    have hr : HasDerivAt r z t := by
      simpa [r] using (hasDerivAt_id' t).smul_const z
    exact (a.diff₁ _ (hs t ht)).hasFDerivAt.comp_hasDerivAt t hr
  have hc : ContinuousOn h (Icc (0:ℝ) 1) :=
    fun t ht => (deriv t ht).continuousAt.continuousWithinAt
  let B (t : ℝ) := K*‖z‖^2*t^2
  have dB (t : ℝ) : HasDerivAt B (K*‖z‖^2*(2*t)) t := by
    simpa [B] using ((hasDerivAt_id' t).pow 2).const_mul (K*‖z‖^2)
  have h0 : ‖h 0‖ ≤ B 0 := by simp [h,r,B,a.zero₁]
  have b (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖d₂ F (r t) z‖ ≤ K*‖z‖^2*(2*t) := by
    apply ((d₂ F (r t)).le_opNorm z).trans
    apply (mul_le_mul_of_nonneg_right (a.hessian (hs t (Ico_subset_Icc_self ht))) (norm_nonneg z)).trans
    rw [show r t = t • z from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact le_of_eq (by ring)
  have finish := image_norm_le_of_norm_deriv_right_le_deriv_boundary hc
    (fun t ht => (deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) h0 dB b
    (right_mem_Icc.mpr (by norm_num))
  simpa [h,r,B,d₁] using finish

end
end OFDMISAC.Paper2.Ranging.Exchange

#print axioms OFDMISAC.Paper2.Ranging.Exchange.ThirdBound.hessian
#print axioms OFDMISAC.Paper2.Ranging.Exchange.ThirdBound.gradient
