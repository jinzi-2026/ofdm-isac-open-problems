import FisherCentral

/-! # Conditional mean zero on each radius
For a finite law we use the unnormalized ring sum, so a zero-mass
radius never requires division. This is the weaker case of Lemma M3. -/
namespace OFDMISAC.Paper3.Population
open Finset MeasureTheory
open scoped ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
noncomputable section
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {N : ℕ} {A : Type} [Fintype A] {d : Law A}

open OFDMISAC.Paper1 OFDMISAC.Paper2.Ranging OFDMISAC.Paper2.Ranging.Third

def RingMeanZero (d : Law A) : Prop :=
  ∀ r : ℝ, ∑ i, (if ‖d.sym i‖^2 = r then (d.p i : ℂ)*d.sym i else 0) = 0

lemma ring_odd (hd : RingMeanZero d) : mix d 2 1 = 0 := by
  classical
  let R := univ.image (fun i => ‖d.sym i‖^2)
  have he : (∑ r ∈ R, (r:ℂ) *
      ∑ i, (if ‖d.sym i‖^2 = r then (d.p i : ℂ)*d.sym i else 0)) = 0 := by
    exact sum_eq_zero fun r _ => by rw [hd r,mul_zero]
  simp only [mul_sum,mul_ite,mul_zero] at he
  rw [sum_comm] at he
  refine Eq.trans (sum_congr rfl fun i _ => ?_) he
  have hi : ‖d.sym i‖^2 ∈ R := mem_image_of_mem _ (mem_univ _)
  simp only [sum_ite_eq,hi,↓reduceIte]
  rw [pow_one,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

theorem ring_correction (hs : Moments.Standard d) (hd : RingMeanZero d)
    (hn : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U)
    (n m p : Fin N) :
    tensor d U n m p =
      2*delta n m*delta n p - 2*(2-Moments.kurtosis d)*secondTensor (transform U) n m p +
      (sixth d-9*Moments.kurtosis d+12)*triples (transform U n) (transform U m) (transform U p) +
      ‖∑ i, (d.p i : ℂ)*d.sym i^3‖^2 *
        (‖cubic (transform U n) (transform U m) (transform U p)‖^2 -
          triples (transform U n) (transform U m) (transform U p)) := by
  simpa only [skew,mix,pow_zero,mul_one] using
    third_moment d ⟨hs,ring_odd hd⟩ hn U hu n m p

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.ring_odd
#print axioms OFDMISAC.Paper3.Population.ring_correction
