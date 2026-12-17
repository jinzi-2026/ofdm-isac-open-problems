import GuardQuartic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # The midpoint-rotated real frame for (N,M) = (4,6)

In the ordering of verify_guard_bounds.py the row phases are (-i)^k and
the column phases are (1,i,i,1). The two missing directions are the
doubled cosine and sine rows at kπ/6.
-/

namespace OFDMISAC.Paper1.GuardQuartic
open Matrix Real
open scoped Matrix
noncomputable section
abbrev Frame := Matrix (Fin 6) (Fin 4) ℝ

def rows (a b c d e f : ℝ) : Frame :=
  !![a, b, 0, -b;
    -d, e, c, f;
    -c, e, d, -f;
    0, b, -a, b;
    c, -f, d, e;
    d, f, c, e]

def missing (s : ℝ) : Matrix (Fin 2) (Fin 6) ℝ :=
  !![2,s,1,0,-1,-s;
    0,1,s,2,s,1]

def value (A : Frame) := ∑ i, ∑ j, A i j ^ 4

set_option maxHeartbeats 1800000 in
theorem gram (a b c d e f : ℝ)
    (h1 : a^2+2*c^2+2*d^2 = 1) (h2 : 2*b^2+2*e^2+2*f^2 = 1)
    (h3 : a*b-c*e-c*f-d*e+d*f = 0) :
    (rows a b c d e f)ᵀ * rows a b c d e f = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Matrix.one_apply,rows,Fin.sum_univ_succ]
  all_goals linarith

set_option maxHeartbeats 1000000 in
theorem annihilate (a b c d e f s : ℝ)
    (h1 : 2*a-2*c-2*d*s = 0) (h2 : 2*b+e*s+e-f*s+f = 0) :
    missing s * rows a b c d e f = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,rows,missing,Fin.sum_univ_succ]
  all_goals linarith

theorem fourth (a b c d e f : ℝ) :
    value (rows a b c d e f) =
      2*(a^4+2*c^4+2*d^4)+2*(2*b^4+2*e^4+2*f^4) := by
  norm_num [value,rows,Fin.sum_univ_succ]
  ring

def family (s t u v : ℝ) : Frame :=
  rows ((u+v)*s/3) ((u-v)*s*t/6) ((2*u-v)*s/6) (v/2)
    (t*(s*(u+2*v)-3*u)/12) (t*(s*(u+2*v)+3*u)/12)

theorem orthogonal (s t u v : ℝ) (hs : s^2 = 3) (ht : t^2 = 2)
    (hu : u^2+v^2 = 1) :
    (family s t u v)ᵀ * family s t u v = 1 ∧
    missing s * family s t u v = 0 := by
  unfold family
  constructor
  · apply gram
    all_goals ring_nf
    all_goals simp only [hs,ht]
    all_goals linarith
  · apply annihilate
    all_goals ring

set_option maxHeartbeats 1400000 in
theorem polynomial (s t u v : ℝ) (hs : s^2 = 3) (ht : t^2 = 2)
    (hu : u^2+v^2 = 1) :
    value (family s t u v) = score (u^2-v^2) (2*u*v) := by
  have hs4 : s^4 = 9 := by rw [show 4 = 2*2 by decide,pow_mul,hs]; norm_num
  have ht4 : t^4 = 4 := by rw [show 4 = 2*2 by decide,pow_mul,ht]; norm_num
  rw [family,fourth,score]
  ring_nf
  simp only [hs,hs4,ht4]
  linear_combination (10*u^2 + 4*u*v + 8*v^2 + 9)/6 * hu

def C (θ : ℝ) := family (√3) (√2) (cos θ) (sin θ)

theorem realization (θ : ℝ) :
    (C θ)ᵀ * C θ = 1 ∧ missing (√3) * C θ = 0 ∧ value (C θ) = J θ := by
  have a := orthogonal (√3) (√2) _ _ (sq_sqrt (by norm_num))
    (sq_sqrt (by norm_num)) (cos_sq_add_sin_sq θ)
  refine ⟨a.1,a.2,?_⟩
  rw [C,polynomial _ _ _ _ (sq_sqrt (by norm_num)) (sq_sqrt (by norm_num))
    (cos_sq_add_sin_sq θ),double_angle,cos_two_mul,sin_two_mul]
  rw [show 2*cos θ^2 - 1 = cos θ^2 - sin θ^2 by linarith [cos_sq_add_sin_sq θ]]
  rw [show 2 * sin θ * cos θ = 2 * cos θ * sin θ by ring]

/-- A maximizing frame in this family and the exact largest real root. -/
theorem family_maximum :
    ∃ θ : ℝ, (C θ)ᵀ * C θ = 1 ∧ missing (√3) * C θ = 0 ∧
      (∀ φ : ℝ, value (C φ) ≤ value (C θ)) ∧ poly (value (C θ)) = 0 ∧
      (∀ z : ℝ, poly z = 0 → z ≤ value (C θ)) ∧
      184373978766/10^11 < value (C θ) ∧ value (C θ) < 184373978767/10^11 := by
  obtain ⟨θ, best, root, largest, bounds⟩ := maximum
  obtain ⟨h1,h2,he⟩ := realization θ
  refine ⟨θ,h1,h2,?_⟩
  rw [he]
  refine ⟨fun φ => ?_,root,largest,bounds⟩
  rw [(realization φ).2.2]
  exact best φ

end
end OFDMISAC.Paper1.GuardQuartic

#print axioms OFDMISAC.Paper1.GuardQuartic.orthogonal
#print axioms OFDMISAC.Paper1.GuardQuartic.polynomial
#print axioms OFDMISAC.Paper1.GuardQuartic.realization
#print axioms OFDMISAC.Paper1.GuardQuartic.family_maximum
