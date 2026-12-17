import WaveDirections

/-! # Exact flat direction at plain IDFT in dimension eight
The alternating phase vector is not a global phase. For odd displacements
a translation exchanges opposite velocities and the cosine prefactor
vanishes. Even displacements have zero velocity. -/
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

def alternating (j : Fin 8) : ℝ := (-1:ℝ)^j.val

lemma alternate_add (i j : Fin 8) :
    alternating (i+j) = alternating i * alternating j := by
  unfold alternating
  rw [← pow_add,Fin.val_add_eq_ite]
  split
  · rename_i h
    have e := pow_add (-1:ℝ) (i.val+j.val-8) 8
    rw [Nat.sub_add_cancel h] at e
    rw [show (-1:ℝ)^8 = 1 by norm_num,mul_one] at e
    exact e.symm
  · rfl

lemma alternating_mean : (∑ i, alternating i) = 0 ∧ alternating ≠ 0 := by
  constructor
  · norm_num [alternating,Fin.sum_univ_succ]
  · intro he
    have h := congrFun he 0
    norm_num [alternating] at h

lemma alternate_cos (i : Fin 8) :
    alternating i = 1 ∨ (alternating i = -1 ∧ cos (angle 2 i) = 0) := by
  have h : cos (2*angle 2 i) = alternating i := by
    rw [show 2 * angle (2:Fin 8) i = (i.val:ℝ)*π by norm_num [angle,ang]; ring,
      cos_nat_mul_pi]
    rfl
  have e : alternating i ^ 2 = 1 := by
    rw [alternating,← pow_mul,mul_comm,pow_mul]
    norm_num
  rw [cos_two_mul] at h
  rcases sq_eq_one_iff.mp e with he|he
  · exact .inl he
  · exact .inr ⟨he,by nlinarith⟩

theorem alternating_path (t : ℝ) : path alternating t = path alternating 0 := by
  rw [path_formula (2:Fin 8) rfl,path_formula (2:Fin 8) rfl]
  refine congrArg (fun z : ℝ => z / (8:ℝ)^2) (sum_congr rfl fun i _ => ?_)
  refine congrArg (kernel i * ·) ?_
  rcases alternate_cos i with hi|⟨hi,hc⟩
  · simp [velocity,alternate_add,hi]
  let f := fun j => cos (t * velocity alternating i j - angle 2 i)
  have hf (j : Fin 8) : f (i+j) = -f j := by
    have e : velocity alternating i (i+j) = -velocity alternating i j := by
      simp only [velocity,alternate_add,hi]
      ring
    simp only [f,e,mul_neg,cos_sub,hc,mul_zero,zero_add,sin_neg,neg_mul]
  have es : ∑ j, f (i+j) = ∑ j, f j := Equiv.sum_comp (Equiv.addLeft i) f
  simp_rw [hf,sum_neg_distrib] at es
  have hz : ∑ j, f j = 0 := by linarith
  rw [hz]
  simp [hc]

theorem flat_eight (hd : Fourfold d) (t : ℝ) :
    along d alternating t = variance d (WA d (idftMatrix 8)) := by
  rw [along,← vis_zero,variance_phase d hd (by decide),variance_phase d hd (by decide)]
  have h := alternating_path t
  simp only [path,zero_mul] at h
  rw [h]

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.alternating_mean
#print axioms OFDMISAC.Paper3.Wave.alternating_path
#print axioms OFDMISAC.Paper3.Wave.flat_eight
