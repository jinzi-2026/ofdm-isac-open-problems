import PopExpansion

/-! # Aperiodic energy on arbitrary complex input vectors
Both raw moments are covered by the coordinate bounds (4,4). -/
namespace OFDMISAC.Paper3.Population
open Finset
open scoped ComplexConjugate
noncomputable section
variable {N : ℕ}
open OFDMISAC.Paper1
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
open OFDMISAC.Paper3.Hoeffding
variable {A : Type} [Fintype A] (d : Law A)

variable (U : Matrix (Fin N) (Fin N) ℂ)

def samples (x : Fin N → ℂ) (n : ℕ) := ∑ j : Fin N, matEntry N U j.val n * x j

def energy (x : Fin N → ℂ) : ℝ :=
  ‖aperiodicACF N (samples U x) 0‖^2 +
    ∑ t ∈ Icc 1 (N-1), 2 * ‖aperiodicACF N (samples U x) t‖^2

lemma discrete_energy (x : Fin N → A) : energy U (d.sym ∘ x) = WA d U x := rfl

lemma energy_poly : Poly 2 2 (fun x => (energy U x : ℂ)) := by
  have hs (n : ℕ) : Poly 1 0 (fun x => samples U x n) :=
    Poly.sum univ (fun j x => matEntry N U j.val n * x j)
      (fun j => (Poly.coord j).scale _)
  have ha (t : ℕ) : Poly 1 1 (fun x => aperiodicACF N (samples U x) t) :=
    Poly.sum (range (N-t)) (fun s x => samples U x (s+t) * conj (samples U x s))
      (fun s => (hs (s+t)).mul (hs s).star)
  have hp (t : ℕ) :
      Poly 2 2 (fun x => ((‖aperiodicACF N (samples U x) t‖^2 : ℝ) : ℂ)) := by
    simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq] using (ha t).mul (ha t).star
  simp only [energy,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul]
  exact (hp 0).add (Poly.sum (Icc 1 (N-1)) _ fun t => (hp t).scale _)

lemma energy_sq_poly : Poly 4 4 (fun x => ((energy U x ^ 2 : ℝ) : ℂ)) := by
  simpa only [Complex.ofReal_mul,sq] using (energy_poly U).mul (energy_poly U)

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.discrete_energy
#print axioms OFDMISAC.Paper3.Population.energy_poly
#print axioms OFDMISAC.Paper3.Population.energy_sq_poly
