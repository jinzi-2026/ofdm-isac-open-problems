import AperiodicSymmetry

/-! # The actual aperiodic objective with two samples -/
namespace OFDMISAC.Paper3.Two
open Finset
open Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix idftMatrix matEntry aperiodicACF)
open OFDMISAC.Paper1.Signal (signal)
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper3.Hoeffding (WA variance variance_two)
noncomputable section
variable {A : Type} [Fintype A] (d : Law A)
abbrev Wave := Matrix (Fin 2) (Fin 2) ℂ

def p (U : Wave) := ‖U 0 0‖^2
def q (U : Wave) := ‖U 0 1‖^2
def rel (U : Wave) := U 0 0 * conj (U 0 1)
def mix (U : Wave) := p U * q U
def xval (U : Wave) := 4 * mix U
def radius (a : A) := ‖d.sym a‖^2
def cross (w : ℂ) (a b : A) := w * d.sym a * conj (d.sym b)

lemma row_one (U : Wave) (hu : IsUnitaryMatrix 2 U) : p U + q U = 1 := by
  have h := congrArg (fun V : Wave => (V 0 0).re) hu.2
  simpa only [p,q,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.add_re,Complex.ofReal_re,
    Matrix.one_apply_eq,Complex.one_re] using h

lemma cross_norm (U : Wave) (a b : A) :
    ‖cross d (rel U) a b‖^2 = mix U * radius d a * radius d b := by
  simp only [cross,rel,mix,p,q,radius,norm_mul,Complex.norm_conj,mul_pow]

lemma x_bounds (U : Wave) (hu : IsUnitaryMatrix 2 U) : 0 ≤ xval U ∧ xval U ≤ 1 := by
  have h := row_one U hu
  rw [xval,mix]
  constructor
  · unfold p q; positivity
  · nlinarith [sq_nonneg (p U-q U)]

private lemma word_energy (U : Wave) (hu : IsUnitaryMatrix 2 U) (x : Fin 2 → A) :
    ‖signal d U x 0‖^2 + ‖signal d U x 1‖^2 = radius d (x 0) + radius d (x 1) := by
  let y := fun i => d.sym (x i)
  have e : star (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = star y ⬝ᵥ y := by
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hu.1,Matrix.one_mulVec]
  have g (z : Fin 2 → ℂ) : (star z ⬝ᵥ z).re = ‖z 0‖^2 + ‖z 1‖^2 := by
    simp only [dotProduct,Fin.sum_univ_two,Pi.star_apply,Complex.star_def,mul_comm (conj _),
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.add_re,Complex.ofReal_re]
  have h := congrArg Complex.re e
  rw [g,g] at h
  have he (k : Fin 2) : signal d U x k.val = (U *ᵥ y) k := by
    simp [signal,matEntry,Matrix.mulVec,dotProduct,y,show k.val ≤ 1 by omega]
  exact (show ‖signal d U x (0 : Fin 2).val‖^2 + ‖signal d U x (1 : Fin 2).val‖^2 =
    radius d (x 0) + radius d (x 1) from by rw [he,he]; exact h)

lemma left_power (U : Wave) (x : Fin 2 → A) :
    ‖signal d U x 0‖^2 = p U*radius d (x 0) + q U*radius d (x 1) +
      2*(cross d (rel U) (x 0) (x 1)).re := by
  have h : signal d U x 0 = U 0 0*d.sym (x 0) + U 0 1*d.sym (x 1) := by
    rw [signal,Fin.sum_univ_two]
    rfl
  have e (z w : ℂ) : ‖z+w‖^2 = ‖z‖^2 + ‖w‖^2 + 2*(z*conj w).re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [h,e,norm_mul,norm_mul,mul_pow,mul_pow,map_mul]
  unfold p q radius cross rel
  congr 3
  ring

lemma two_lags (U : Wave) (x : Fin 2 → A) :
    WA d U x = (‖signal d U x 0‖^2 + ‖signal d U x 1‖^2)^2 +
      2*‖signal d U x 0‖^2*‖signal d U x 1‖^2 := by
  have he : Icc (1 : ℕ) (2-1) = {1} := by decide
  simp only [WA,he,sum_singleton,aperiodicACF,Nat.sub_zero,show 2-1=1 by decide,
    sum_range_succ,Finset.range_zero,sum_empty,zero_add,add_zero,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,norm_mul,Complex.norm_conj,mul_pow]
  ring

def radial (t X Y : ℝ) := (1+2*t)*(X^2+Y^2)+(4-8*t)*X*Y
def linear (U : Wave) (X Y : ℝ) := 4*(q U-p U)*(X-Y)

lemma decompose (U : Wave) (hu : IsUnitaryMatrix 2 U) (x : Fin 2 → A) :
    WA d U x = radial (mix U) (radius d (x 0)) (radius d (x 1)) +
      linear U (radius d (x 0)) (radius d (x 1)) * (cross d (rel U) (x 0) (x 1)).re -
      4*((cross d (rel U) (x 0) (x 1))^2).re := by
  let z := cross d (rel U) (x 0) (x 1)
  have h2 : (z^2).re = 2*z.re^2 - mix U * radius d (x 0) * radius d (x 1) := by
    rw [← cross_norm d U,show cross d (rel U) (x 0) (x 1) = z from rfl]
    rw [Complex.sq_norm,Complex.normSq_apply,pow_two z,Complex.mul_re]
    ring
  have h := word_energy d U hu x
  have he := row_one U hu
  rw [two_lags,h,show ‖signal d U x 1‖^2 = _ from eq_sub_of_add_eq' h,left_power,h2]
  unfold radial linear mix
  rw [show q U = 1-p U from by linarith]
  dsimp [z]
  ring

end
end OFDMISAC.Paper3.Two
#print axioms OFDMISAC.Paper3.Two.decompose
