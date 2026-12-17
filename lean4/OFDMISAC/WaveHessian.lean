import WaveModes

/-! # A real Hessian matrix with explicit unitary diagonalization

The matrix is characterized on every real direction by the second
derivative of the original variance. The two complex Fourier coordinates
at opposite frequencies have equal eigenvalues. -/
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

variable [NeZero N]

def hessian (r : Fin N) :=
  (idftMatrix N)ᴴ * (diagonal (fun q => (eig d r q : ℂ)) * idftMatrix N)

theorem diagonalize (r : Fin N) :
    idftMatrix N * hessian d r * (idftMatrix N)ᴴ =
      diagonal (fun q => (eig d r q : ℂ)) := by
  have hu := (L1_2_idft_is_unitary N (NeZero.pos N)).2
  rw [hessian,← Matrix.mul_assoc (idftMatrix N),hu,Matrix.one_mul,
    Matrix.mul_assoc,hu,Matrix.mul_one]

lemma idft_flip (q i : Fin N) :
    idftMatrix N (-q) i = conj (idftMatrix N q i) := by
  rw [idft_cis,idft_cis,map_mul,Complex.conj_ofReal,cis_conj]
  by_cases h : q = 0
  · simp [h,angle]
  have e : angle (-q) i = -angle q i + i.val * (2*π) := by
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    rw [angle,angle,Fin.val_neg,ite_eq_right h,Nat.cast_sub q.isLt.le,ang]
    field_simp
    ring
  rw [e,cis_add]
  have e' : cis (i.val * (2*π)) = 1 := by
    rw [cis,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_mul,
      Complex.ofReal_ofNat,mul_assoc]
    exact Complex.exp_nat_mul_two_pi_mul_I _
  rw [e',mul_one]

theorem real_matrix (r i j : Fin N) : (hessian d r i j).im = 0 := by
  have he (q : Fin N) : eig d r (-q) = eig d r q := by
    simp only [eig,symbol,sub_neg_eq_add,← sub_eq_add_neg]
    rw [add_comm (T N _)]
  have e : conj (hessian d r i j) = hessian d r i j := by
    simp only [hessian,Matrix.mul_apply,conjTranspose_apply,diagonal_apply]
    simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.neg (Fin N))]
    simp only [map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,
      Equiv.neg_apply,he,idft_flip,Complex.star_def]
  have t := congrArg Complex.im e
  rw [Complex.conj_im] at t
  linarith

theorem directional_form (hd : Fourfold d) (r : Fin N) (v : Fin N → ℝ) :
    HasDerivAt (deriv (perturb d r v))
      (∑ i, v i * ((hessian d r).mulVec (fun j => (v j : ℂ)) i).re) 0 := by
  have e : (∑ i, (v i : ℂ) * ((hessian d r).mulVec (fun j => (v j : ℂ)) i)) =
      (↑(∑ q, eig d r q * ‖coords v q‖^2) : ℂ) := by
    have ed (z : Fin N → ℂ) : (diagonal (fun q => (eig d r q : ℂ))).mulVec z =
        (fun q => (eig d r q : ℂ) * z q) := by
      ext i
      simp only [Matrix.mulVec_diagonal]
    simp only [hessian,← Matrix.mulVec_mulVec,ed]
    change (∑ i, (v i : ℂ) * ((idftMatrix N)ᴴ.mulVec
      (fun q => (eig d r q : ℂ) * coords v q) i)) = _
    simp only [Matrix.mulVec,dotProduct,conjTranspose_apply,mul_sum,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.star_def]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [Complex.sq_norm, ← Complex.mul_conj]
    have hw : conj (coords v q) = ∑ i, conj (idftMatrix N q i) * (v i : ℂ) := by
      simp only [coords,Matrix.mulVec,dotProduct,map_sum,map_mul,Complex.conj_ofReal]
    rw [hw,mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  have eq := congrArg Complex.re e
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at eq
  rw [eq]
  exact spectrum d hd r v

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.diagonalize
#print axioms OFDMISAC.Paper3.Wave.real_matrix
#print axioms OFDMISAC.Paper3.Wave.directional_form
