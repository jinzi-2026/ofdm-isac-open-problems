import WaveSelection

/-! # Phase dependence before specializing the matrix
Only the radial moments enter the phase-independent part. The selection
rule separates out the entire noncircular contribution to the raw second
moment, including all row cross terms. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Fourier (truncated)
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
open OFDMISAC.Paper3.Hoeffding
noncomputable section
variable {A : Type} [Fintype A] {N M : ℕ} (d : Law A)

open scoped Classical

lemma no_imbalance (a b : Fin N → ℕ) (h : a ≠ b) : radialJoint d a b = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (by simp [balanced,hi])

def extra (p : Fin N → ℂ) (r s t u : Duo N) : ℂ :=
  if concentrated r t ∧ concentrated s u ∧ r.1 ≠ s.1 then term d p r.1 s.1 else 0

theorem split_moment (hd : Fourfold d) (p : Fin N → ℂ) (hp : ∀ i, ‖p i‖ = 1)
    (r s t u : Duo N) :
    joint d p (occ r + occ t) (occ s + occ u) =
      radialJoint d (occ r + occ t) (occ s + occ u) + extra d p r s t u := by
  unfold extra
  split
  · rename_i he
    rcases r with ⟨i,k⟩
    rcases s with ⟨j,l⟩
    simp only [concentrated] at he
    rcases he with ⟨⟨h1,h2⟩,⟨h3,h4⟩,h⟩
    subst k l t u
    have ne : occ (i,i) + occ (i,i) ≠ occ (j,j) + occ (j,j) := by
      intro e
      have := congrFun e i
      simp [occ,h] at this
    rw [isolated d p h,no_imbalance d _ _ ne,zero_add]
  · rename_i he
    rw [add_zero]
    by_cases eq : occ r + occ t = occ s + occ u
    · rw [eq]
      refine prod_congr rfl fun i _ => ?_
      simp only [balanced,↓reduceIte,diagonal_moment d _ (hp i)]
    rw [no_imbalance d _ _ eq]
    exact Classical.byContradiction fun h => he (selection d hd p r t s u eq h)

lemma avg_sum {I : Type} [Fintype I] (f : I → (Fin N → A) → ℂ) :
    avg d (fun x => ∑ i, f i x) = ∑ i, avg d (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

lemma avg_mul (z : ℂ) (f : (Fin N → A) → ℂ) :
    avg d (fun x => z * f x) = z * avg d f := by
  simp only [avg,mul_sum,mul_left_comm (wordMass d _ : ℂ) z]

lemma real_avg (f : (Fin N → A) → ℝ) :
    (Moments.expect d f : ℂ) = avg d (fun x => (f x : ℂ)) := by
  simp only [Moments.expect,avg,Complex.ofReal_sum,Complex.ofReal_mul]

variable (V : Matrix (Fin M) (Fin N) ℂ)
def meanPart := ∑ r, ∑ s, energyCoeff V r s * radialJoint d (occ r) (occ s)
def secondPart := ∑ r, ∑ s, ∑ t, ∑ u, energyCoeff V r s * energyCoeff V t u *
    radialJoint d (occ r + occ t) (occ s + occ u)

theorem mean_formula (hd : Fourfold d) (p : Fin N → ℂ) (hp : ∀ i, ‖p i‖ = 1) :
    (Moments.expect d (W d (phased V p)) : ℂ) = meanPart d V := by
  rw [real_avg]
  simp only [expand,avg_sum,avg_mul,atom_avg,meanPart]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => congrArg (energyCoeff V r s * ·) ?_
  refine prod_congr rfl fun i _ => ?_
  have hr := occ_le r i
  have hs := occ_le s i
  exact balanced_moment d hd (hp i) (by omega) (by omega) (by omega) (by omega)

theorem second_formula (hd : Fourfold d) (p : Fin N → ℂ) (hp : ∀ i, ‖p i‖ = 1) :
    (Moments.expect d (fun x => W d (phased V p) x ^ 2) : ℂ) = secondPart d V +
      ∑ r, ∑ s, ∑ t, ∑ u, energyCoeff V r s * energyCoeff V t u * extra d p r s t u := by
  rw [real_avg]
  simp only [Complex.ofReal_pow,expand]
  simp only [pow_two,sum_mul]
  simp only [mul_sum,avg_sum,secondPart,← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ =>
    sum_congr rfl fun u _ => ?_
  simp_rw [mul_mul_mul_comm (energyCoeff V r s) _ (energyCoeff V t u),
    atom_mul,avg_mul,atom_avg]
  rw [← mul_add,← split_moment d hd p hp]
  rfl

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.split_moment
#print axioms OFDMISAC.Paper3.Wave.mean_formula
#print axioms OFDMISAC.Paper3.Wave.second_formula
