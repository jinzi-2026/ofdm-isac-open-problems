import WaveDirections
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Uniformity of the second-variation test
Positivity at one phase point is made uniform over the unit sphere of
mean-zero directions, by compactness. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Fourier (truncated)
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
open OFDMISAC.Paper3.Hoeffding
noncomputable section
variable {A : Type} [Fintype A] {N M : ℕ} (d : Law A)

open OFDMISAC.Paper3.Phase
open Real


def form (r : Fin N) (x v : Fin N → ℝ) :=
  (∑ d, kernel d * ∑ j,
    -cos (velocity x d j - angle r d) * velocity v d j ^ 2) / (N:ℝ)^2

lemma form_zero (r : Fin N) (v : Fin N → ℝ) : form r 0 v = curvature r v := by
  simp [form,curvature,tone,velocity]

lemma form_smul (r : Fin N) (x v : Fin N → ℝ) (c : ℝ) :
    form r x (c • v) = c^2 * form r x v := by
  rw [form,form,← mul_div_assoc]
  rw [mul_sum]
  refine congrArg (fun z : ℝ => z / (N:ℝ)^2) ?_
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (c^2)]
  refine congrArg (kernel i * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [velocity,Pi.smul_apply,smul_eq_mul]
  ring

theorem uniform (r : Fin N) (hp : ∀ v : Fin N → ℝ, (∑ i, v i) = 0 → v ≠ 0 →
    0 < curvature r v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin N → ℝ, ‖x‖ < ε →
      ∀ v : Fin N → ℝ, (∑ i, v i) = 0 → v ≠ 0 → 0 < form r x v := by
  let D := Metric.sphere (0 : Fin N → ℝ) 1 ∩ {v | (∑ i, v i) = 0}
  have hc : IsCompact D :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  let S := {p : (Fin N → ℝ) × (Fin N → ℝ) | 0 < form r p.1 p.2}
  have ho : IsOpen S := isOpen_lt continuous_const (by unfold form velocity; fun_prop)
  have hi : ({0} : Set (Fin N → ℝ)) ×ˢ D ⊆ S := by
    rintro ⟨x,v⟩ ⟨hx,hv,hz⟩
    change x = 0 at hx
    change 0 < form r x v
    rw [hx,form_zero]
    exact hp v hz (by intro he; simp [he] at hv)
  obtain ⟨U,V,hU,_,h0,hD,hUV⟩ := generalized_tube_lemma isCompact_singleton hc ho hi
  obtain ⟨ε,he,heU⟩ := Metric.isOpen_iff.mp hU 0 (h0 rfl)
  refine ⟨ε,he,?_⟩
  intro x hx v hz hv
  have hu : ‖v‖⁻¹ • v ∈ D := by
    constructor
    · simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    · change (∑ i, (‖v‖⁻¹ • v) i) = 0
      simp [← mul_sum,hz]
  have ht : 0 < form r x (‖v‖⁻¹ • v) :=
    hUV (a := (x,‖v‖⁻¹ • v)) ⟨heU (by simpa using hx),hD hu⟩
  rw [form_smul] at ht
  exact pos_of_mul_pos_right ht (sq_nonneg _)

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.form_smul
#print axioms OFDMISAC.Paper3.Wave.uniform
