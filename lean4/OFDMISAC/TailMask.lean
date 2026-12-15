import TailProduct
import SampledPower
import SwapMoments
import Mathlib.Analysis.Convex.Jensen

/-! # An independent coin mask for the centered quadratic form

Each diagonal entry is selected with probability 1/2. Each ordered
off-diagonal pair is selected with probability 1/4. Conditioning on a
mask makes the selected rows independent given the other symbols.
-/

namespace OFDMISAC.Paper2.Ranging.Tail
open Finset hiding expect
open OFDMISAC.Paper1.Moments (expect)
open OFDMISAC.Paper2.Ranging.Fourth
open scoped ComplexConjugate
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)
open Matrix Real
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper2.Coupling (conjugated diagonalSample)
variable (M : Matrix (Fin N) (Fin N) ℂ)

def coin : Law Bool where
  sym _ := 0
  p _ := 1/2
  nonneg _ := by norm_num
  sum_one := by simp

def active (w : Word N Bool) := univ.filter (fun i => w i = true)
def outside (w : Word N Bool) (x : Word N A) (j : Fin N) :=
  if w j then (0 : ℂ) else d.sym (x j)

def piece (w : Word N Bool) (i : Fin N) (x : Word N A) (a : A) :=
  2*(M i i).re*(‖d.sym a‖^2-1) +
    4*((M *ᵥ outside d w x) i * conj (d.sym a)).re

def masked (w : Word N Bool) (x : Word N A) :=
  ∑ i ∈ active w, piece d M w i x (x i)

theorem avg_one (i : Fin N) (z : ℝ) :
    expect coin (fun w : Word N Bool => if w i then 2*z else 0) = z := by
  rw [resample coin i]
  simp only [Function.update_self,constant,Fintype.sum_bool,coin]
  norm_num
  ring

theorem avg_two (i j : Fin N) (z : ℝ) :
    expect coin (fun w : Word N Bool => if w i then (if w j then 0 else 4*z) else 0) =
      if i = j then 0 else z := by
  split
  · subst j
    have e (w : Word N Bool) : (if w i then (if w i then 0 else 4*z) else 0) = 0 := by cases w i <;> simp
    simp only [e,constant]
  · rename_i h
    rw [resample coin i]
    simp only [Function.update_self,Function.update_of_ne (Ne.symm h),Fintype.sum_bool,ite_true,
      Bool.false_eq_true,ite_false,constant,mul_zero,add_zero]
    rw [resample coin j]
    simp only [Function.update_self,constant,Fintype.sum_bool,coin]
    norm_num
    ring

lemma sum_expect {ι : Type} [Fintype ι] (f : ι → Word N A → ℝ) :
    expect d (fun x => ∑ i, f i x) = ∑ i, expect d (f i) := by
  simp only [expect,mul_sum]
  rw [sum_comm]

lemma column (w : Word N Bool) (x : Word N A) (i : Fin N) (a : A) :
    ((M *ᵥ outside d w x) i * conj (d.sym a)).re =
      ∑ j, if w j then 0 else entry d M i j a (x j) := by
  rw [mulVec,dotProduct,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold outside entry
  split <;> simp [mul_assoc]

theorem average (x : Word N A) :
    expect coin (fun w => masked d M w x) = blockSum d M univ x := by
  let z (i j : Fin N) := entry d M i j (x i) (x j)
  have step (i : Fin N) (w : Word N Bool) :
      (if w i then piece d M w i x (x i) else 0) =
        (if w i then 2*(z i i-(M i i).re) else 0) +
          ∑ j, if w i then (if w j then 0 else 4*z i j) else 0 := by
    cases h : w i
    · simp
    · simp only [piece,column,ite_true,z,entry_diag,mul_sum,mul_ite,mul_zero]
      ring
  have e (i : Fin N) :
      (∑ j, if i = j then 0 else z i j) = (∑ j, z i j) - z i i := by
    have t (j : Fin N) : (if i = j then 0 else z i j) =
        z i j - (if i = j then z i j else 0) := by split <;> simp
    simp only [t,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte]
  simp only [masked,active,sum_filter,step]
  rw [sum_expect]
  simp_rw [plus,avg_one,sum_expect,avg_two,e]
  simp only [blockSum,sum_add_distrib,sum_sub_distrib,z]
  ring

theorem average_exp (x : Word N A) (t : ℝ) :
    exp (t * blockSum d M univ x) ≤ expect coin (fun w => exp (t * masked d M w x)) := by
  rw [← average,← times]
  simpa only [expect,smul_eq_mul] using convexOn_exp.map_sum_le
    (fun w _ => word_nonneg coin w) (word_sum_one coin N)
    (fun w _ => Set.mem_univ (t * masked d M w x))

end
end OFDMISAC.Paper2.Ranging.Tail

#print axioms OFDMISAC.Paper2.Ranging.Tail.avg_two
#print axioms OFDMISAC.Paper2.Ranging.Tail.average
#print axioms OFDMISAC.Paper2.Ranging.Tail.average_exp
