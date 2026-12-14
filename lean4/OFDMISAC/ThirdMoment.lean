import TripleRows
import PairPower

/-! # The exact third moment of the centered power vector

The rows below are those of V = F U. The paper uses Q = Vᴴ and
B(k,n) = |V(n,k)|². Conjugation of the entire cubic sum does not
affect its absolute square.
-/
namespace OFDMISAC.Paper2.Ranging.Third
open Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper1.Moments (Standard kurtosis expect)
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

def delta (n m : Fin N) : ℝ := if n=m then 1 else 0
def secondTensor (V : Matrix (Fin N) (Fin N) ℂ) (n m p : Fin N) :=
  delta m p * overlap (V n) (V m) + delta n p * overlap (V n) (V m) +
  delta n m * overlap (V n) (V p)

def tensor (U : Matrix (Fin N) (Fin N) ℂ) (n m p : Fin N) :=
  expect d (fun x => (powers d.sym U x n-1) * (powers d.sym U x m-1) *
    (powers d.sym U x p-1))

private lemma row_dot (V : Matrix (Fin N) (Fin N) ℂ) (hv : IsUnitaryMatrix N V)
    (n m : Fin N) : dot (V n) (V m) = (delta n m : ℂ) := by
  have h := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ => X n m) hv.2
  simpa [dot,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply,
    delta,apply_ite Complex.ofReal] using h

private lemma four_eq (u v : Row N) : four u v u v = (overlap u v : ℂ) := by
  simp only [four,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,mul_pow,overlap,
    Complex.ofReal_sum,Complex.ofReal_mul]

private lemma four_swap (u v : Row N) : four u v v u = (overlap u v : ℂ) := by
  rw [← four_eq]
  unfold four
  simp only [mul_comm]

private lemma pair_rows (V : Matrix (Fin N) (Fin N) ℂ) (hv : IsUnitaryMatrix N V)
    (n m p : Fin N) : pairTerm (V n) (V m) (V p) =
      ((overlap (V n) (V m) * (1 + delta m p + delta n p) : ℝ) : ℂ) := by
  simp only [pairTerm,row_dot V hv,four_eq,delta]
  by_cases h : n=p
  · subst p
    by_cases e : m=n
    · subst m
      simp [four_eq]
      ring
    · simp [e,Ne.symm e,four_swap]; ring
  by_cases e : m=p
  · subst p
    simp [h,Ne.symm h,four_eq]
    ring
  simp [h,e,Ne.symm h,Ne.symm e]

private lemma base_rows (V : Matrix (Fin N) (Fin N) ℂ) (hv : IsUnitaryMatrix N V)
    (n m p : Fin N) : baseTerm (V n) (V m) (V p) =
      ((1+delta n m+delta n p+delta m p + 2*delta n m*delta n p : ℝ) : ℂ) := by
  simp only [baseTerm,row_dot V hv,delta]
  split_ifs <;> first | (push_cast; ring1) | grind

private lemma pair_sum (V : Matrix (Fin N) (Fin N) ℂ) (hv : IsUnitaryMatrix N V)
    (n m p : Fin N) :
    pairTerm (V n) (V m) (V p) + pairTerm (V n) (V p) (V m) + pairTerm (V m) (V p) (V n) =
      ((overlap (V n) (V m) + overlap (V n) (V p) + overlap (V m) (V p) +
        2*secondTensor V n m p : ℝ):ℂ) := by
  simp only [pair_rows V hv,← Complex.ofReal_add,Complex.ofReal_inj,secondTensor,delta]
  have hs (u v : Row N) : overlap u v = overlap v u := by simp only [overlap,mul_comm]
  split_ifs <;> first
    | ring1
    | (subst_vars
       simp only [hs]
       ring1)
    | grind

private lemma center (hd : Balanced d) (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnitaryMatrix N U) (n m p : Fin N) :
    tensor d U n m p =
      rawPower d (transform U n) (transform U m) (transform U p) -
      expect d (fun x => powers d.sym U x n * powers d.sym U x m) -
      expect d (fun x => powers d.sym U x n * powers d.sym U x p) -
      expect d (fun x => powers d.sym U x m * powers d.sym U x p) + 2 := by
  have e (x y z : ℝ) : (x-1)*(y-1)*(z-1) =
      x*y*z-x*y-x*z-y*z+x+y+z-1 := by ring
  have hr (i : Fin N) (x : Fin N → A) :
      ‖signal d (transform U i) x‖^2 = powers d.sym U x i := rfl
  simp only [tensor,e]
  simp only [rawPower,OFDMISAC.Paper1.Moments.expect,hr,mul_sub,mul_add,
    sum_sub_distrib,sum_add_distrib,mul_one,mean_power d hd.centered hd.power hN U hu,
    word_sum_one]
  ring

theorem third_moment (hd : Balanced d) (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnitaryMatrix N U) (n m p : Fin N) :
    tensor d U n m p =
      2*delta n m*delta n p - 2*(2-kurtosis d)*secondTensor (transform U) n m p +
      (sixth d-9*kurtosis d+12)*triples (transform U n) (transform U m) (transform U p) +
      skew d * (‖cubic (transform U n) (transform U m) (transform U p)‖^2 -
        triples (transform U n) (transform U m) (transform U p)) := by
  have hv := transform_unitary hN U hu
  rw [center d hd hN U hu]
  simp only [pair_power d hd.toStandard hN U hu]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_sub]
  rw [full_expansion d hd,base_rows _ hv,pair_sum _ hv]
  unfold delta
  push_cast
  ring

theorem phase_invariant (hd : Admissible d) (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnitaryMatrix N U) (n m p : Fin N) :
    tensor d U n m p =
      2*delta n m*delta n p - 2*(2-kurtosis d)*secondTensor (transform U) n m p +
      (sixth d-9*kurtosis d+12)*triples (transform U n) (transform U m) (transform U p) := by
  rw [third_moment d (balanced d hd) hN U hu,skew_zero d hd,zero_mul,add_zero]

end
end OFDMISAC.Paper2.Ranging.Third
#print axioms OFDMISAC.Paper2.Ranging.Third.third_moment
#print axioms OFDMISAC.Paper2.Ranging.Third.phase_invariant
