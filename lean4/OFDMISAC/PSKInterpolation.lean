import TwoSamplePSK

/-! # Extracting the second harmonic of a constant quartic

The extraction uses only the first three pure moments and the strict
fourth-moment inequality. Quadratics on the alphabet extend to the
whole complex plane by a reproducing formula of degree two.
-/
namespace OFDMISAC.Paper3.ConstantModulus
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper2.Ranging (Law wordMass word_sum_one word_nonneg)
open OFDMISAC.Paper3.Hoeffding (W variance)
open OFDMISAC.Paper3.Two (gamma)
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

def UnitLaw := ∀ a, ‖d.sym a‖ = 1
structure Symmetry : Prop where
  unit : UnitLaw d
  vanish : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∑ a, (d.p a:ℂ)*d.sym a^k = 0
  gap : ‖gamma d‖ < 1

lemma one (hd : UnitLaw d) (a : A) : d.sym a * conj (d.sym a) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hd a,one_pow,Complex.ofReal_one]

private lemma product_sq (u v z : ℂ) (hz : z*conj z=1) :
    z^2 * ((‖u+v*z‖^4:ℝ):ℂ) =
      (u*conj v + (u*conj u+v*conj v)*z + v*conj u*z^2)^2 := by
  have e (w : ℂ) : ((‖w‖^2:ℝ):ℂ) = w*conj w := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.ofReal_pow,e,← mul_pow]
  congr 1
  rw [map_add,map_mul]
  linear_combination (u+v*z)*conj v*hz

lemma row_average (hd : Symmetry d) (u v : ℂ) :
    ∑ a, (d.p a:ℂ) * (d.sym a^2 * ((‖u+v*d.sym a‖^4:ℝ):ℂ)) =
      (u*conj v)^2 + gamma d * conj ((u*conj v)^2) := by
  have h (x y z : ℂ) :
      ∑ a, (d.p a:ℂ) * (x+y*d.sym a+z*(d.sym a)^2)^2 = x^2 + gamma d*z^2 := by
    have e (t : ℂ) : (x+y*t+z*t^2)^2 =
        x^2 + (2*x*y)*t^1 + (y^2+2*x*z)*t^2 + (2*y*z)*t^3 + z^2*t^4 := by ring
    simp only [e,mul_add,sum_add_distrib,
      mul_left_comm (d.p _ : ℂ) (2*x*y),mul_left_comm (d.p _ : ℂ) (y^2+2*x*z),
      mul_left_comm (d.p _ : ℂ) (2*y*z),mul_left_comm (d.p _ : ℂ) (z^2),
      ← mul_sum,← sum_mul,hd.vanish 1 (by decide) (by decide),
      hd.vanish 2 (by decide) (by decide),hd.vanish 3 (by decide) (by decide),
      ← Complex.ofReal_sum,d.sum_one,Complex.ofReal_one]
    unfold gamma
    ring
  simp_rw [fun a => product_sq u v _ (one d hd.unit a)]
  rw [h,map_pow,map_mul,starRingEnd_self_apply,mul_comm v]

theorem extract (hd : Symmetry d) (u v : Fin N → ℂ) (C : ℝ)
    (h : ∀ a, 0 < d.p a → ∑ r, ‖u r + v r*d.sym a‖^4 = C) :
    ∑ r, (u r*conj (v r))^2 = 0 := by
  let z := ∑ r, (u r*conj (v r))^2
  have he : z + gamma d * conj z = 0 := by
    unfold z
    rw [map_sum,mul_sum,← sum_add_distrib]
    simp_rw [← row_average d hd]
    rw [sum_comm]
    have e (a : A) :
        ∑ r, (d.p a:ℂ)*(d.sym a^2*((‖u r+v r*d.sym a‖^4:ℝ):ℂ)) =
        (d.p a:ℂ)*d.sym a^2*C := by
      by_cases hp : 0 < d.p a
      · rw [← mul_sum,← mul_sum,← Complex.ofReal_sum,h a hp,mul_assoc]
      simp [le_antisymm (not_lt.mp hp) (d.nonneg a)]
    simp_rw [e]
    rw [← sum_mul,hd.vanish 2 (by decide) (by decide),zero_mul]
  have h1 := congrArg norm (eq_neg_of_add_eq_zero_left he)
  rw [norm_neg,norm_mul,Complex.norm_conj] at h1
  by_contra hn
  exact (ne_of_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (show z ≠ 0 from hn)) hd.gap)) h1.symm

private def weight (z w : ℂ) := 1+z*conj w+z^2*(conj w)^2

lemma reproduce (hd : Symmetry d) (z u v : ℂ) :
    ∑ a, (d.p a:ℂ) * (weight z (d.sym a) * (u+v*d.sym a)^2) = (u+v*z)^2 := by
  have e (w : ℂ) (hw : w*conj w=1) :
      weight z w * (u+v*w)^2 =
        (u+v*z)^2 + (2*u*v+v^2*z)*w + v^2*w^2 +
        (u^2*z+2*u*v*z^2)*conj w + (u^2*z^2)*(conj w)^2 := by
    unfold weight
    linear_combination (2*u*v*z+v^2*z*w+2*u*v*z^2*conj w+
      v^2*z^2*(w*conj w+1))*hw
  have h1 : ∑ a, (d.p a:ℂ) * d.sym a = 0 := by simpa using hd.vanish 1 (by decide) (by decide)
  have h2 := hd.vanish 2 (by decide) (by decide)
  have c1 := congrArg (conj : ℂ → ℂ) h1
  have c2 := congrArg (conj : ℂ → ℂ) h2
  simp only [map_sum,map_mul,map_pow,Complex.conj_ofReal,map_zero] at c1 c2
  simp_rw [fun a => e _ (one d hd.unit a)]
  simp only [mul_add,sum_add_distrib,mul_left_comm (d.p _ : ℂ) (2*u*v+v^2*z),
    mul_left_comm (d.p _ : ℂ) (v^2),mul_left_comm (d.p _ : ℂ) (u^2*z+2*u*v*z^2),
    mul_left_comm (d.p _ : ℂ) (u^2*z^2),← mul_sum,← sum_mul,h1,h2,c1,c2,
    ← Complex.ofReal_sum,d.sum_one,Complex.ofReal_one,one_mul,mul_zero,add_zero]

theorem interpolate (hd : Symmetry d) (z : ℂ) (u v : Fin N → ℂ)
    (h : ∀ a, 0 < d.p a → ∑ r, (u r+v r*d.sym a)^2 = 0) :
    ∑ r, (u r+v r*z)^2 = 0 := by
  conv_lhs =>
    enter [2,r]
    rw [← reproduce d hd z (u r) (v r)]
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  by_cases hp : 0 < d.p a
  · rw [← mul_sum,← mul_sum,h a hp,mul_zero,mul_zero]
  simp [le_antisymm (not_lt.mp hp) (d.nonneg a)]

end
end OFDMISAC.Paper3.ConstantModulus
#print axioms OFDMISAC.Paper3.ConstantModulus.extract
#print axioms OFDMISAC.Paper3.ConstantModulus.interpolate
