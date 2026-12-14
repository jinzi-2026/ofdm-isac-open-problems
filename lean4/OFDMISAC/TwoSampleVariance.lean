import PairAverage
import AngleSquare

/-! # The exact two-sample aperiodic VISML formula

Here x = 4 |U₀₀|² |U₀₁|². The Cartesian term 8 Re((U₀₀ conj U₀₁)^4)
equals x² cos(4φ)/2 and remains defined even at a zero entry.
-/
namespace OFDMISAC.Paper3.Two
open Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix idftMatrix matEntry aperiodicACF)
open OFDMISAC.Paper1.Signal (signal)
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper3.Hoeffding (WA variance variance_two)
noncomputable section
variable {A : Type} [Fintype A] (d : Law A)

open OFDMISAC.Paper1.Moments (expect)

def C0 (a b c : ℝ) := 2*c+16*b+14*a^2-16*a-16
def C2 (a b c : ℝ) := 2*c+4*b-22*a^2+16
def C4 (a b c : ℝ) := c/2-8*b+8*a^2+4*a-4

lemma zeroth : moment d 0 = 1 := by simp [moment,d.sum_one]

private lemma avg_radial (ht : moment d 1 = 1) (t : ℝ) :
    avg d (fun a b => radial t (radius d a) (radius d b)) =
      2*(1+2*t)*moment d 2 + (4-8*t) := by
  have he (X Y : ℝ) : radial t X Y =
      (1+2*t)*(X^2*Y^0+X^0*Y^2)+(4-8*t)*(X^1*Y^1) := by unfold radial; ring
  simp only [he,avg_add,avg_const,avg_prod,ht,zeroth]
  ring

theorem mean (hd : Silent d) (ht : moment d 1 = 1) (U : Wave)
    (hu : IsUnitaryMatrix 2 U) :
    expect d (WA d U) = 2*(1+2*mix U)*moment d 2 + (4-8*mix U) := by
  let f := fun a b => radial (mix U) (radius d a) (radius d b) +
    linear U (radius d a) (radius d b) * (cross d (rel U) a b^1).re -
    4*(1 * (cross d (rel U) a b^2).re)
  have he : WA d U = fun x => f (x 0) (x 1) := by
    funext x
    simp only [f,decompose d U hu,pow_one,one_mul]
  rw [he,expectation]
  unfold f
  rw [avg_sub,avg_add,avg_radial d ht,harmonic d hd _ 1 (by decide) (by decide) (linear U),
    avg_const,harmonic d hd _ 2 (by decide) (by decide) (fun _ _ => 1)]
  ring

theorem second (hd : Silent d) (ht : moment d 1 = 1) (U : Wave)
    (hu : IsUnitaryMatrix 2 U) :
    expect d (fun x => WA d U x ^2) =
      2*B1 (mix U)*moment d 4 + 2*B2 (mix U)*moment d 3 + B3 (mix U)*moment d 2^2 +
        8*(rel U ^ 4).re * ‖gamma d‖^2 := by
  let f := fun a b => poly (mix U) (radius d a) (radius d b) +
    H1 U (radius d a) (radius d b)*(cross d (rel U) a b^1).re +
    H2 U (radius d a) (radius d b)*(cross d (rel U) a b^2).re +
    H3 U (radius d a) (radius d b)*(cross d (rel U) a b^3).re +
    8*(cross d (rel U) a b^4).re
  have he : (fun x => WA d U x ^ 2) = (fun x => f (x 0) (x 1)) :=
    funext (square_decomp d U hu)
  rw [he,expectation]
  unfold f
  simp only [avg_add,harmonic d hd _ 1 (by decide) (by decide) (H1 U),
    harmonic d hd _ 2 (by decide) (by decide) (H2 U),
    harmonic d hd _ 3 (by decide) (by decide) (H3 U),
    poly,avg_const,avg_prod,ht,zeroth,fourth_harmonic]
  ring

theorem formula (hd : Silent d) (ht : moment d 1 = 1) (U : Wave)
    (hu : IsUnitaryMatrix 2 U) :
    variance d (WA d U) =
      C0 (moment d 2) (moment d 3) (moment d 4) +
      C2 (moment d 2) (moment d 3) (moment d 4) * xval U +
      C4 (moment d 2) (moment d 3) (moment d 4) * xval U ^ 2 +
      8*(rel U ^ 4).re * ‖gamma d‖^2 := by
  rw [variance_two,second d hd ht U hu,mean d hd ht U hu]
  unfold xval B1 B2 B3 C0 C2 C4
  ring

end
end OFDMISAC.Paper3.Two
#print axioms OFDMISAC.Paper3.Two.mean
#print axioms OFDMISAC.Paper3.Two.second
#print axioms OFDMISAC.Paper3.Two.formula
