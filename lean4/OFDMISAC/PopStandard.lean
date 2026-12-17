import PopQuadrature
import SymbolMoments

/-! # Standardization and radial moments under finite quadrature -/
namespace OFDMISAC.Paper3.Population
open Finset MeasureTheory
open scoped ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
noncomputable section
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {N : ℕ} {A : Type} [Fintype A] {d : Law A}
open OFDMISAC.Paper1 OFDMISAC.Paper1.Moments

structure Normalized (μ : Measure ℂ) : Prop where
  mean : (∫ z : ℂ, z ∂μ) = 0
  second : (∫ z : ℂ, z^2 ∂μ) = 0
  energy : (∫ z : ℂ, ‖z‖^2 ∂μ) = 1

variable {k : ℕ}
omit [IsProbabilityMeasure μ] in
lemma diagonal {r : ℕ} (hd : Rule μ k d) (hr : r ≤ k) :
    (∑ i, d.p i * ‖d.sym i‖^(r+r)) = ∫ z : ℂ, ‖z‖^(r+r) ∂μ := by
  have e : power r r = (fun z : ℂ => ((‖z‖^(r+r) : ℝ) : ℂ)) := by
    funext z
    rw [power,← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_pow,← pow_mul,two_mul]
  have he := hd r r hr hr
  rw [e] at he
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  exact he.trans (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun z : ℂ => ‖z‖^(r+r)))

omit [IsProbabilityMeasure μ] in
lemma standard (hd : Rule μ k d) (hk : 2 ≤ k) (hn : Normalized μ) : Standard d := by
  refine ⟨?_,?_,?_⟩
  · simpa [avg,power,hn.mean] using hd 1 0 (by omega) (by omega)
  · simpa [avg,power,hn.second] using hd 2 0 hk (by omega)
  · exact (diagonal hd (show 1 ≤ k by omega)).trans hn.energy

omit [IsProbabilityMeasure μ] in
lemma kurt (hd : Rule μ k d) (hk : 2 ≤ k) :
    kurtosis d = ∫ z : ℂ, ‖z‖^4 ∂μ := diagonal hd hk

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.diagonal
#print axioms OFDMISAC.Paper3.Population.standard
#print axioms OFDMISAC.Paper3.Population.kurt
