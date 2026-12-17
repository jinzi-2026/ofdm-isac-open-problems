import PopExpansion

/-! # Linear and quadratic observables shared by the three models -/
namespace OFDMISAC.Paper3.Population
open Finset
open scoped ComplexConjugate
noncomputable section
variable {N : ℕ}

open scoped Matrix
variable {f g : (Fin N → ℂ) → ℂ} {r s : ℕ}

lemma Poly.one : Poly (N := N) r s (fun _ => 1) := by
  have e : mon (fun _ : Fin N => 0) (fun _ => 0) = fun _ => 1 := by
    funext x
    simp [mon]
  rw [← e]
  exact Poly.atom _ _ (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)

lemma Poly.sub (hf : Poly r s f) (hg : Poly r s g) : Poly r s (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using hf.add (hg.scale (-1))

lemma Poly.norm_sq (hf : Poly r s f) :
    Poly (r+s) (s+r) (fun x => ((‖f x‖^2 : ℝ) : ℂ)) := by
  simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq] using hf.mul hf.star

theorem linear_poly (a : Fin N → ℂ) : Poly 1 0 (fun x => ∑ i, a i * x i) :=
  Poly.sum univ (fun i x => a i * x i) fun i => (Poly.coord i).scale _

theorem output_poly (U : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) :
    Poly 1 0 (fun x => (U *ᵥ x) j) := linear_poly (U j)

lemma Poly.test (p : Prop) [Decidable p] (hf : Poly r s f) :
    Poly r s (fun x => if p then f x else 0) := by
  by_cases h : p
  · simpa [h] using hf
  · simpa [h] using (Poly.zero (N := N) (r := r) (s := s))

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.Poly.norm_sq
#print axioms OFDMISAC.Paper3.Population.linear_poly
#print axioms OFDMISAC.Paper3.Population.output_poly
