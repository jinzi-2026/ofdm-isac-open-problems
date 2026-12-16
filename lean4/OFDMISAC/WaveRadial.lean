import WaveVariance

/-! # Reality and radial dependence in the universal splitting

The background at a fixed modulator is the same for any two laws with
matching radial moments through order eight. No equality of their fourth
complex moments is required. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Fourier (truncated)
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
open OFDMISAC.Paper3.Hoeffding
noncomputable section
variable {A : Type} [Fintype A] {N M : ℕ} (d : Law A)


lemma off_flip (f : Fin N → Fin N → ℂ) :
    off (fun i j => f j i) = off f := by
  simp only [off,sum_erase_eq_sub (mem_univ _),sum_sub_distrib]
  rw [sum_comm]

lemma real_correction (V : Matrix (Fin M) (Fin N) ℂ) (p : Fin N → ℂ) :
    conj (off fun i j => Q V i j ^ 2 * term d p i j) =
      off fun i j => Q V i j ^ 2 * term d p i j := by
  conv_rhs => rw [← off_flip (fun i j => Q V i j ^ 2 * term d p i j)]
  simp only [off,map_sum,map_mul,map_pow,Q,term,map_natCast,Complex.conj_ofReal,
    starRingEnd_self_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mul_comm]

theorem background_real (hd : Fourfold d) (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ) :
    (background d U).im = 0 := by
  have hv := phase_identity d hd hN U (fun _ => 1) (fun _ => norm_one)
  have eq := congrArg (conj : ℂ →+* ℂ) hv
  rw [Complex.conj_ofReal,hv,map_add,real_correction] at eq
  have e := congrArg Complex.im (add_right_cancel eq)
  rw [Complex.conj_im] at e
  linarith

theorem radial_invariance {B : Type} [Fintype B] (e : Law B)
    (hr : ∀ k ≤ 4, radial d k = radial e k) (U : Matrix (Fin N) (Fin N) ℂ) :
    background d U = background e U := by
  have hj (a b : Fin N → ℕ) (h : ∀ i, a i ≤ 4) :
      radialJoint d a b = radialJoint e a b := by
    refine prod_congr rfl fun i _ => ?_
    rw [balanced,balanced,hr _ (h i)]
  unfold background radialPart meanPart secondPart
  simp_rw [fun r t s u : Duo N => hj (occ r + occ t) (occ s + occ u) (count_bound _ _),
    fun r s : Duo N => hj (occ r) (occ s) (fun i => (occ_le r i).trans (by decide))]

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.real_correction
#print axioms OFDMISAC.Paper3.Wave.background_real
#print axioms OFDMISAC.Paper3.Wave.radial_invariance
