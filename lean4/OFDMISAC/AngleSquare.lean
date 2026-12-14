import TwoSample

/-! # Harmonic decomposition of the square of the two-sample score -/
namespace OFDMISAC.Paper3.Two
open Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix idftMatrix matEntry aperiodicACF)
open OFDMISAC.Paper1.Signal (signal)
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper3.Hoeffding (WA variance variance_two)
noncomputable section
variable {A : Type} [Fintype A] (d : Law A)

def B1 (t : ℝ) := (1+2*t)^2
def B2 (t : ℝ) := 2*(1+2*t)*(4-8*t)+8*(1-4*t)*t
def B3 (t : ℝ) := 2*(1+2*t)^2 + (4-8*t)^2 - 16*(1-4*t)*t + 8*t^2

def poly (t X Y : ℝ) := B1 t*(X^4*Y^0+X^0*Y^4) + B2 t*(X^3*Y^1+X^1*Y^3) +
    B3 t*(X^2*Y^2)

def H1 (U : Wave) (X Y : ℝ) :=
  2*radial (mix U) X Y*linear U X Y - 4*linear U X Y*mix U*X*Y
def H2 (U : Wave) (X Y : ℝ) := (linear U X Y)^2/2 - 8*radial (mix U) X Y
def H3 (U : Wave) (X Y : ℝ) := -4*linear U X Y

private lemma squared (R L : ℝ) (z : ℂ) :
    (R + L*z.re - 4*(z^2).re)^2 =
      (R^2+L^2/2*‖z‖^2+8*(‖z‖^2)^2) +
      (2*R*L-4*L*‖z‖^2)*(z^1).re +
      (L^2/2-8*R)*(z^2).re + (-4*L)*(z^3).re + 8*(z^4).re := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im]
  ring

lemma poly_eq (U : Wave) (hu : IsUnitaryMatrix 2 U) (X Y : ℝ) :
    radial (mix U) X Y ^ 2 + linear U X Y ^ 2/2*(mix U*X*Y) + 8*(mix U*X*Y)^2 =
      poly (mix U) X Y := by
  have h : (q U-p U)^2 = 1-4*mix U := by
    unfold mix
    nlinarith [congrArg (fun t : ℝ => t^2) (row_one U hu)]
  rw [linear,mul_pow,mul_pow,h]
  unfold radial poly B1 B2 B3
  ring

theorem square_decomp (U : Wave) (hu : IsUnitaryMatrix 2 U) (x : Fin 2 → A) :
    WA d U x ^ 2 =
      poly (mix U) (radius d (x 0)) (radius d (x 1)) +
      H1 U (radius d (x 0)) (radius d (x 1)) * (cross d (rel U) (x 0) (x 1)^1).re +
      H2 U (radius d (x 0)) (radius d (x 1)) * (cross d (rel U) (x 0) (x 1)^2).re +
      H3 U (radius d (x 0)) (radius d (x 1)) * (cross d (rel U) (x 0) (x 1)^3).re +
      8*(cross d (rel U) (x 0) (x 1)^4).re := by
  rw [decompose d U hu,squared,cross_norm,poly_eq U hu]
  unfold H1 H2 H3
  ring

end
end OFDMISAC.Paper3.Two
#print axioms OFDMISAC.Paper3.Two.square_decomp
