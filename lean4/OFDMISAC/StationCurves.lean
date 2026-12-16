import StationFull
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Stationarity on arbitrary unitary curves
The velocity of a differentiable unitary curve is U X with X skew-Hermitian.
Consequently the differential criterion implies a vanishing first derivative
along every such curve. -/
namespace OFDMISAC.Paper3.Station
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper3.Hoeffding
open OFDMISAC.Paper3.Wave
open Real
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

lemma entrywise {g : ℝ → Entries N} {V : Entries N} :
    HasDerivAt g V 0 ↔ ∀ i j, HasDerivAt (fun t => g t i j) (V i j) 0 := by
  have h : HasDerivAt g V 0 ↔ ∀ i, HasDerivAt (fun t => g t i) (V i) 0 :=
    hasFDerivAtFilter_pi'
  rw [h]
  exact forall_congr' fun _ => hasFDerivAtFilter_pi'

lemma conj_deriv {f : ℝ → ℂ} {z : ℂ} (h : HasDerivAt f z 0) :
    HasDerivAt (fun t => conj (f t)) (conj z) 0 := by
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

theorem velocity_skew (g : ℝ → Entries N) (V : Entries N)
    (hg : ∀ t, IsUnitaryMatrix N (Matrix.of (g t))) (hv : HasDerivAt g V 0) :
    ((Matrix.of (g 0))ᴴ * Matrix.of V)ᴴ = -((Matrix.of (g 0))ᴴ * Matrix.of V) := by
  have h (i j : Fin N) := entrywise.mp hv i j
  rw [conjTranspose_mul,conjTranspose_conjTranspose]
  apply eq_neg_of_add_eq_zero_left
  ext i j
  have hf : HasDerivAt (fun t => ∑ k, conj (g t k i) * g t k j)
      (∑ k, (conj (V k i) * g 0 k j + conj (g 0 k i) * V k j)) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (conj_deriv (h k i)).mul (h k j)
  have he : (fun t => ∑ k, conj (g t k i) * g t k j) =
      (fun _ : ℝ => (1 : Mat N) i j) := by
    funext t
    rw [← (hg t).1]
    simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply,Complex.star_def]
  rw [he] at hf
  have hz := hf.unique (hasDerivAt_const 0 ((1 : Mat N) i j))
  simpa only [Matrix.add_apply,Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply,
    Complex.star_def,Matrix.zero_apply,sum_add_distrib] using hz

theorem on_unitary_curve {U : Mat N} (h : Stationary d U)
    (g : ℝ → Entries N) (V : Entries N) (h0 : g 0 = entries U)
    (hg : ∀ t, IsUnitaryMatrix N (Matrix.of (g t))) (hv : HasDerivAt g V 0) :
    HasDerivAt (fun t => cost d (g t)) 0 0 := by
  have hx := velocity_skew g V hg hv
  rw [h0] at hx
  have e : Matrix.of (entries U) = U := rfl
  rw [e] at hx
  have hz := h.2.2 _ hx
  rw [← Matrix.mul_assoc,h.1.2,Matrix.one_mul] at hz
  have he : entries (Matrix.of V) = V := rfl
  rw [he] at hz
  have hd : HasFDerivAt (cost d) (differential d (entries U)) (g 0) := by
    rw [h0]
    exact h.2.1.hasFDerivAt
  simpa only [hz,Function.comp_def] using hd.comp_hasDerivAt 0 hv

end
end OFDMISAC.Paper3.Station

#print axioms OFDMISAC.Paper3.Station.velocity_skew
#print axioms OFDMISAC.Paper3.Station.on_unitary_curve
