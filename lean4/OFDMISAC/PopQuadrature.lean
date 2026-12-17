import PopBarycenter
import SymbolLaw
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # A finite law matching every mixed moment of bidegree at most (k,k)
The nodes and weights depend only on the one-symbol law. -/
namespace OFDMISAC.Paper3.Population
open Finset MeasureTheory
open scoped ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
noncomputable section
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {N : ℕ} {A : Type} [Fintype A] {d : Law A}

def Moment (μ : Measure ℂ) (k : ℕ) := Integrable (fun z : ℂ => ‖z‖^(k+k)) μ
abbrev Eighth (μ : Measure ℂ) := Moment μ 4
def power (a b : ℕ) (z : ℂ) := z^a * conj z^b
def avg (d : Law A) (f : ℂ → ℂ) := ∑ i, (d.p i : ℂ) * f (d.sym i)
def Rule (μ : Measure ℂ) (k : ℕ) (d : Law A) : Prop :=
  ∀ a b : ℕ, a ≤ k → b ≤ k → avg d (power a b) = ∫ z, power a b z ∂μ

abbrev Matches (μ : Measure ℂ) (d : Law A) := Rule μ 4 d

variable {k : ℕ}
lemma power_bound {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) (z : ℂ) :
    ‖power a b z‖ ≤ 1 + ‖z‖^(k+k) := by
  rw [power,norm_mul,norm_pow,norm_pow,RCLike.norm_conj,← pow_add]
  rcases le_total ‖z‖ 1 with h|h
  · exact (pow_le_one₀ (norm_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h (show a + b ≤ k+k by omega)).trans (by linarith)

lemma power_int (h : Moment μ k) {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) :
    Integrable (power a b) μ := by
  have hc : Continuous (power a b) := by unfold power; fun_prop
  exact ((integrable_const (1:ℝ)).add h).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (power_bound ha hb))

theorem quadrature_order (h : Moment μ k) :
    ∃ (A : Type) (_ : Fintype A) (d : Law A), Rule μ k d := by
  let F : ℂ → (Fin (k+1) × Fin (k+1) → ℂ) := fun z i => power i.1.val i.2.val z
  have hc : Continuous F := by unfold F power; fun_prop
  have hi : Integrable F μ := by
    apply ((integrable_const (1:ℝ)).add h).mono' hc.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun z => ?_
    change ‖F z‖ ≤ 1 + ‖z‖^(k+k)
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      fun i => power_bound (Nat.le_of_lt_succ i.1.isLt) (Nat.le_of_lt_succ i.2.isLt) z
  have hm := barycenter hi (convex_convexHull ℝ (Set.range F))
    (Filter.Eventually.of_forall fun x => subset_convexHull ℝ _ (Set.mem_range_self x))
  obtain ⟨A,inst,w,z,hw,hs,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp hm
  choose nodes hn using hz
  refine ⟨A,inst,⟨nodes,w,hw,hs⟩,?_⟩
  intro a b ha hb
  let j : Fin (k+1) × Fin (k+1) := (⟨a,by omega⟩,⟨b,by omega⟩)
  let L : (Fin (k+1) × Fin (k+1) → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
  change (∑ i, (w i : ℂ) * power a b (nodes i)) = ∫ x, L (F x) ∂μ
  rw [L.integral_comp_comm hi,← he,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← hn i,map_smul]
  exact Complex.real_smul.symm

theorem quadrature (h : Eighth μ) :
    ∃ (A : Type) (_ : Fintype A) (d : Law A), Matches μ d :=
  quadrature_order h

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.power_int
#print axioms OFDMISAC.Paper3.Population.quadrature_order
#print axioms OFDMISAC.Paper3.Population.quadrature
