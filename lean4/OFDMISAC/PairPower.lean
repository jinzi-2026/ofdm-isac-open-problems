import PowerFluctuations

/-! # Pair moments from the quadratic fluctuation identity -/
namespace OFDMISAC.Paper2.Ranging.Third
open Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper1.Moments (Standard kurtosis expect)
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

open OFDMISAC.Paper1.Ambiguity (frob)
open OFDMISAC.Paper1 (matEntry)
open OFDMISAC.Paper2 (meanFreq)
open Matrix

def overlap (u v : Fin N → ℂ) := ∑ i, ‖u i‖^2 * ‖v i‖^2

private lemma weighted (hd : Standard d) (hN : 2 ≤ N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) (c : ℕ → ℝ) :
    expect d (fun x => weightedPower d U c x ^ 2) =
      (∑ j : Fin N, c j.val)^2 + (∑ j : Fin N, c j.val ^2) +
        (kurtosis d - 2) * ∑ i, (∑ j : Fin N, c j.val * ‖transform U j i‖^2)^2 := by
  have e (i : Fin N) : meanFreq N (weights U) c i.val =
      ∑ n : Fin N, c n.val * ‖transform U n i‖^2 := by
    rw [meanFreq,← Fin.sum_univ_eq_sum_range]
    simp [weights,matEntry,mul_comm]
  rw [second_power d hd hN U hu,← Fin.sum_univ_eq_sum_range]
  simp_rw [e]
  simp [frob,Coupling.diagonalSample,Matrix.trace,Matrix.diagonal_apply,
    apply_ite (fun z : ℂ => ‖z‖),ite_pow,← Complex.ofReal_sum]

private def pick (n : Fin N) (k : ℕ) : ℝ := if k=n.val then 1 else 0

private lemma picks (n j : Fin N) : pick n j.val = if j=n then 1 else 0 := by
  simp [pick,Fin.ext_iff]

private lemma square (hd : Standard d) (hN : 2 ≤ N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) (n : Fin N) :
    expect d (fun x => powers d.sym U x n ^ 2) =
      2 + (kurtosis d-2)*overlap (transform U n) (transform U n) := by
  have h := weighted d hd hN U hu (pick n)
  simp [weightedPower,picks,ite_mul,ite_pow] at h
  simpa [overlap,← sq,← pow_mul,one_add_one_eq_two] using h

lemma pair_power (hd : Standard d) (hN : 2 ≤ N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) (n m : Fin N) :
    expect d (fun x => powers d.sym U x n * powers d.sym U x m) =
      1 + (if n=m then 1 else 0) + (kurtosis d-2)*overlap (transform U n) (transform U m) := by
  have h := weighted d hd hN U hu (fun j => pick n j + pick m j)
  have e (j : Fin N) : (pick n j.val + pick m j.val)^2 =
      pick n j.val + pick m j.val + 2*(if j=n then (if n=m then 1 else 0) else 0) := by
    rw [picks,picks]
    split_ifs <;> first | ring1 | grind
  simp only [e] at h
  simp only [weightedPower,picks,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
    ← mul_sum,sum_ite_eq',mem_univ,↓reduceIte] at h
  have hs (f g : Fin N → ℝ) :
      ∑ j, (f j + g j)^2 = (∑ j, f j^2) + (∑ j, g j^2) + 2*∑ j, f j*g j := by
    simp only [add_sq,sum_add_distrib, mul_assoc,← mul_sum]
    ring
  have he (f g : (Fin N → A) → ℝ) :
      expect d (fun x => (f x+g x)^2) =
      expect d (fun x => f x^2) + expect d (fun x => g x^2) + 2*expect d (fun x => f x*g x) := by
    simp only [OFDMISAC.Paper1.Moments.expect,add_sq,mul_add,sum_add_distrib,mul_assoc,
      mul_left_comm (wordMass d _) (2:ℝ),← mul_sum]
    ring
  rw [he,square d hd hN U hu,square d hd hN U hu,hs] at h
  simp only [overlap,← sq,← pow_mul] at h ⊢
  linarith

end
end OFDMISAC.Paper2.Ranging.Third
#print axioms OFDMISAC.Paper2.Ranging.Third.pair_power
