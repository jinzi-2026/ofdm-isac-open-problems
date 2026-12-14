import GuardOne
import HouseholderFrame

/-! # A unitary waveform attaining the Householder value -/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

def waveform (N : ℕ) := (frame N)ᴴ * col N

theorem realization (hN : 0 < N) : frame N * waveform N = col N :=
  lift_frame _ (col_sum hN)

theorem waveform_unitary (hN : 0 < N) : IsUnitaryMatrix N (waveform N) := by
  have e : (waveform N)ᴴ * waveform N = 1 := by
    rw [show (waveform N)ᴴ = (col N)ᴴ * frame N from by
      rw [waveform,conjTranspose_mul,conjTranspose_conjTranspose],
      Matrix.mul_assoc,realization hN,col_gram hN]
  exact ⟨e,mul_eq_one_comm.mp e⟩

theorem waveform_value (hN : 0 < N) :
    objective (Nat.le_succ N) (waveform N) = householderG1Val N := by
  rw [objective_frame,realization hN,col_fourth hN]

theorem strict_guard_one (hN : 3 ≤ N) :
    IsUnitaryMatrix N (waveform N) ∧ objective (Nat.le_succ N) (idftMatrix N) <
      objective (Nat.le_succ N) (waveform N) := by
  have hn : 0 < N := by omega
  refine ⟨waveform_unitary hn,?_⟩
  rw [waveform_value hn,idft_value (by omega : 2 ≤ N) (Nat.lt_succ_self N)]
  simpa only [ofdmG1Val,Nat.cast_succ] using
    (L1_6_householder_G1_beats_ofdm_all_N N hN).1

theorem small_values :
    objective (Nat.le_succ 3) (waveform 3) = 59/36 ∧
    objective (Nat.le_succ 4) (waveform 4) = (17+3*Real.sqrt 5)/10 ∧
    objective (Nat.le_succ 8) (waveform 8) = 23/4 := by
  rw [waveform_value (by decide : 0 < 3),waveform_value (by decide : 0 < 4),
    waveform_value (by decide : 0 < 8)]
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 5 := by positivity
  norm_num [householderG1Val,show Real.sqrt 4 = 2 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num),
    show Real.sqrt 9 = 3 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  field_simp
  ring_nf
  simp only [show Real.sqrt 5 ^ 5 = Real.sqrt 5 * (Real.sqrt 5 ^ 2)^2 by ring,
    show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2)^2 by ring,
    show Real.sqrt 5 ^ 3 = Real.sqrt 5 * Real.sqrt 5 ^ 2 by ring,hs]
  ring

/- The right-translated quartic gradient, with its common factor four removed.
   Hermiticity is the first-order stationarity equation on U(N). -/
def projectedGradient (Y : Matrix (Fin (N+1)) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Yᴴ * Matrix.of (fun i j => ((‖Y i j‖^2 : ℝ) : ℂ) * Y i j)

private lemma col_real (i : Fin (N+1)) (j : Fin N) : conj (col N i j) = col N i j :=
  Complex.conj_ofReal _

theorem first_order (hN : 0 < N) :
    (projectedGradient (frame N * waveform N))ᴴ = projectedGradient (frame N * waveform N) := by
  rw [realization hN]
  ext j k
  simp only [projectedGradient,Matrix.of_apply,Matrix.conjTranspose_apply,Matrix.mul_apply,Complex.star_def,
    map_sum,map_mul,Complex.conj_ofReal,col_real]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  congr 1
  refine Fintype.sum_equiv (Equiv.swap j k) _ _ ?_
  intro i
  have h1 : Equiv.swap j k i = j ↔ i = k := by
    rw [← Equiv.eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_left]
  have h2 : Equiv.swap j k i = k ↔ i = j := by
    rw [← Equiv.eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_right]
  simp only [col,Fin.cases_succ,h1,h2]


end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.waveform_unitary
#print axioms OFDMISAC.Paper1.Guard.waveform_value
#print axioms OFDMISAC.Paper1.Guard.strict_guard_one
#print axioms OFDMISAC.Paper1.Guard.small_values
#print axioms OFDMISAC.Paper1.Guard.first_order
