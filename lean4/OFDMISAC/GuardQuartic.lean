import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! # The exact one-parameter maximum in Paper 1, guard (4,6)

The Lagrange multiplier gives a global supporting quadratic on the circle.
The proof of maximality does not require a numerical root finder.
-/
namespace OFDMISAC.Paper1.GuardQuartic
noncomputable section
open Real

def J (θ : ℝ) : ℝ :=
  5/4 + cos (2*θ)/6 + sin (2*θ)/3 - cos (4*θ)/4

def score (u v : ℝ) : ℝ := 3/2 + u/6 + v/3 - u^2/2

def poly (z : ℝ) : ℝ :=
  186624*z^4 - 917568*z^3 + 1636452*z^2 - 1259208*z + 353071

private def q (x : ℝ) : ℝ := 36*x^4 - 12*x^3 - 31*x^2 + 12*x - 1

theorem double_angle (θ : ℝ) : J θ = score (cos (2*θ)) (sin (2*θ)) := by
  unfold J score
  rw [show 4*θ = 2*(2*θ) by ring, cos_two_mul (2*θ)]
  ring

private theorem root_exists : ∃ x ∈ Set.Icc (1/9 : ℝ) (1/7), q x = 0 := by
  have h : Continuous q := by
    unfold q
    fun_prop
  exact intermediate_value_Icc (f := q) (by norm_num : (1/9 : ℝ) ≤ 1/7)
    h.continuousOn (show (0 : ℝ) ∈ Set.Icc (q (1/9)) (q (1/7)) by
      norm_num [Set.mem_Icc,q])

theorem supporting_gap (x y u v : ℝ) (hxy : x^2+y^2=1)
    (huv : u^2+v^2=1) (ht : (1-6*x)*y=2*x) :
    12*x*(score x y - score u v) = (u-x)^2 + (1-6*x)*(v-y)^2 := by
  unfold score
  linear_combination (1-6*x) * (hxy - huv) + 2*(v-y)*ht

private lemma root_value (x y : ℝ) (hx : 0 < x) (hxy : x^2+y^2=1)
    (ht : (1-6*x)*y=2*x) :
    score x y = 1/2 + x^2/2 + 1/(6*x) := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show 6*x*(score x y - (1/2 + x^2/2 + 1/(6*x))) = 0 from ?_)).resolve_left (by positivity)
  rw [mul_sub,mul_add (6*x),mul_one_div,div_self (by positivity)]
  unfold score
  linear_combination (1-6*x)*hxy - y*ht

private lemma polynomial_certificate (x : ℝ) (hx : 0 < x) (h : q x = 0) :
    poly (1/2 + x^2/2 + 1/(6*x)) = 0 := by
  have e : poly (1/2 + x^2/2 + 1/(6*x)) * x^4 =
      q x * (324*x^8 + 108*x^7 - 1575*x^6 - 108*x^5 + 2331*x^4 -
        678*x^3 - 1033*x^2 + 792*x - 144) := by
    unfold poly q
    field_simp
    ring
  rw [h,zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_right (by positivity)

private lemma translate (r : ℝ) :
    poly r = 186624*(r-11/6)^4 + 451008*(r-11/6)^3 + 353412*(r-11/6)^2 +
      88908*(r-11/6) - 964 := by
  unfold poly
  ring

theorem increasing {r s : ℝ} (hr : 11/6 ≤ r) (hrs : r < s) : poly r < poly s := by
  rw [translate,translate]
  have h0 : 0 ≤ r - 11/6 := by linarith
  gcongr

/-- Sharp family maximum and largest real root of the stated quartic. -/
theorem maximum :
    ∃ θ : ℝ, (∀ φ : ℝ, J φ ≤ J θ) ∧ poly (J θ) = 0 ∧
      (∀ z : ℝ, poly z = 0 → z ≤ J θ) ∧
      184373978766/10^11 < J θ ∧ J θ < 184373978767/10^11 := by
  obtain ⟨x,⟨h1,h2⟩,h⟩ := root_exists
  have hx : 0 < x := by linarith
  have hd : 0 < 1-6*x := by linarith
  let y := 2*x/(1-6*x)
  have ht : (1-6*x)*y = 2*x := by
    unfold y
    field_simp
  have hxy : x^2+y^2=1 := by
    have a : ((1-6*x)*y)^2 = (2*x)^2 := congrArg (· ^ 2) ht
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (1-6*x)^2 * (x^2+y^2-1) = 0 from ?_)).resolve_left (by positivity)
    unfold q at h
    linear_combination h + a
  let θ := arccos x/2
  have hθ : J θ = score x y := by
    have hy : 0 ≤ y := by unfold y; positivity
    rw [double_angle,show 2*θ = arccos x by unfold θ; ring,
      cos_arccos (by linarith) (by linarith),sin_arccos,
      show 1-x^2 = y^2 by linarith, Real.sqrt_sq hy]
  have opt : ∀ φ : ℝ, J φ ≤ J θ := by
    intro φ
    rw [hθ,double_angle]
    have hp := supporting_gap x y (cos (2*φ)) (sin (2*φ)) hxy
      (cos_sq_add_sin_sq _) ht
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hp.symm ▸
      (show 0 ≤ (cos (2*φ)-x)^2 + (1-6*x)*(sin (2*φ)-y)^2 by positivity))
      (by positivity : 0 < 12*x))
  have he : poly (J θ) = 0 := by
    rw [hθ,root_value x y hx hxy ht]
    exact polynomial_certificate x hx h
  have hlo : 11/6 ≤ J θ := by
    have ha := opt (π/4)
    rw [double_angle,show 2*(π/4) = π/2 by ring,cos_pi_div_two,sin_pi_div_two] at ha
    norm_num [score] at ha
    exact ha
  refine ⟨θ,opt,he,?_,?_,?_⟩
  · intro z hz
    by_contra! hh
    have := increasing hlo hh
    linarith
  · by_contra! hh
    rcases hh.eq_or_lt with h'|h'
    · rw [h'] at he
      norm_num [poly] at he
    · have := increasing hlo h'
      rw [he] at this
      norm_num [poly] at this
  · by_contra! hh
    rcases hh.eq_or_lt with h'|h'
    · rw [← h'] at he
      norm_num [poly] at he
    · have := increasing (by norm_num) h'
      rw [he] at this
      norm_num [poly] at this

end
end OFDMISAC.Paper1.GuardQuartic

#print axioms OFDMISAC.Paper1.GuardQuartic.supporting_gap
#print axioms OFDMISAC.Paper1.GuardQuartic.maximum
