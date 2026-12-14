import GuardFold

/-! # Real plane rotations on two rows of a complex unitary -/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

def turn (z g : Fin N) (c s : ℝ) (U : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun k j => U k j +
    (if k=z then ((c:ℂ)-1)*U z j + s*U g j else 0) +
    (if k=g then ((c:ℂ)-1)*U g j - s*U z j else 0)

theorem turn_unitary (z g : Fin N) (hne : z ≠ g) (c s : ℝ) (hc : c^2+s^2=1)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) :
    IsUnitaryMatrix N (turn z g c s U) := by
  let V := turn z g c s U
  have gram : Vᴴ * V = 1 := by
    refine Eq.trans ?_ hu.1
    ext i j
    let e := fun (X : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) => conj (X k i) * X k j
    have h (k : Fin N) : e V k = e U k + (if k=z then e V z-e U z else 0) +
        (if k=g then e V g-e U g else 0) := by
      by_cases hz : k=z
      · subst k; simp [hne]
      by_cases hg : k=g
      · subst k; simp [hne.symm]
      simp [hz,hg,V,turn,e]
    change ∑ k, e V k = ∑ k, e U k
    conv_lhs => enter [2,k]; rw [h]
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
    have hc' : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast hc
    have he : (e V z-e U z) + (e V g-e U g) = 0 := by
      simp only [V,e,turn,hne,hne.symm,↓reduceIte,add_zero,map_add,
        map_mul,map_sub,map_one,Complex.conj_ofReal]
      linear_combination (conj (U z i)*U z j + conj (U g i)*U g j)*hc'
    rw [add_assoc,he,add_zero]
  exact ⟨gram,mul_eq_one_comm.mp gram⟩

lemma turn_spectrum (h : N ≤ M) (z g : Fin N) (c s : ℝ)
    (U : Matrix (Fin N) (Fin N) ℂ) (d : Fin M) (j : Fin N) :
    (rect h * turn z g c s U) d j = (rect h * U) d j +
      rect h d z * (((c:ℂ)-1)*U z j + s*U g j) +
      rect h d g * (((c:ℂ)-1)*U g j - s*U z j) := by
  simp only [Matrix.mul_apply,turn,mul_add,mul_ite,mul_zero,sum_add_distrib,
    sum_ite_eq',mem_univ,↓reduceIte]

lemma ascend_circle (x y : ℝ) (hy : 0 < y) :
    ∃ c s : ℝ, c^2+s^2=1 ∧ 0 < (c-1)*x + s*y := by
  let t := y/(|x|+1)
  have ht : 0 < t := by unfold t; positivity
  have h : t*x < y := by
    rw [show t = _ from (rfl : t = y/(|x|+1)),div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith [le_abs_self x]) hy
  refine ⟨(1-t^2)/(1+t^2),2*t/(1+t^2),?_,?_⟩
  · field_simp; ring
  · have e : 0 < 2*t*(y-t*x) := mul_pos (by positivity) (by linarith)
    field_simp
    linarith


end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.turn_unitary
