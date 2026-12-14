import ThreeMatrices
import ThreeSamples

/-! # Connecting the integer and quadratic-integer tables to actual waveforms -/

namespace OFDMISAC.Paper3.Three
open Finset hiding expect
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (aperiodicACF matEntry idftMatrix)
open OFDMISAC.Paper1.Signal (signal)
open OFDMISAC.Paper2.Ranging (wordMass)
open OFDMISAC.Paper2.Ranging.Example (law symbol)
open OFDMISAC.Paper3.Hoeffding (WA variance)
open OFDMISAC.Paper1.Moments (expect)
noncomputable section

open Complex (I)

private def cart (u v p q r s : ℝ) :=
  let a := u*u + v*v + (p*p + q*q) + (r*r + s*s)
  let b := (p*u+q*v) + (r*p+s*q)
  let c := (q*u-p*v) + (s*p-r*q)
  let d := r*u+s*v
  let e := s*u-r*v
  a*a + 2*((b*b+c*c)+(d*d+e*e))

private lemma coordinates (a b c : ℂ) :
    energy a b c = cart a.re a.im b.re b.im c.re c.im := by
  have r (x y : ℂ) : (x * conj y).re = x.re*y.re + x.im*y.im := by
    simp [Complex.mul_re]
  have s (x y : ℂ) : (x * conj y).im = x.im*y.re - x.re*y.im := by
    simp [Complex.mul_im]
    ring
  simp only [energy,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    r,s,cart]
  rw [pow_two]

private lemma scaled (t : ℝ) (U R : Wave) (h : (t : ℂ) • U = R) (a b c : Fin 4) :
    t^4 * WA law U ![a,b,c] = energy
      (R 0 0 * symbol a + R 0 1 * symbol b + R 0 2 * symbol c)
      (R 1 0 * symbol a + R 1 1 * symbol b + R 1 2 * symbol c)
      (R 2 0 * symbol a + R 2 1 * symbol b + R 2 2 * symbol c) := by
  rw [energy_eq,← scale_energy,← h]
  have e (i : Fin 3) :
      (t : ℂ) * signal law U ![a,b,c] i.val =
        (t:ℂ) * U i 0 * symbol a + (t:ℂ) * U i 1 * symbol b + (t:ℂ) * U i 2 * symbol c := by
    rw [sample,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
    rfl
  congr 1
  · exact e 0
  · exact e 1
  · exact e 2

theorem candidate_table (a b c : Fin 4) :
    4 * WA law candidate ![a,b,c] = (WA_U3Star_scaled4 a b c : ℝ) := by
  have h : (Real.sqrt 2 : ℂ) • candidate = raw := by
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
    rw [candidate,smul_smul,mul_one_div_cancel hn,one_smul]
  have ht : (Real.sqrt 2)^4 = 4 := by
    rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← ht,scaled _ _ _ h,coordinates]
  change cart (0*symbol a+1*symbol b+1*symbol c).re (0*symbol a+1*symbol b+1*symbol c).im
    ((1+I)*symbol a+0*symbol b+0*symbol c).re ((1+I)*symbol a+0*symbol b+0*symbol c).im
    (0*symbol a+ -1*symbol b+1*symbol c).re (0*symbol a+ -1*symbol b+1*symbol c).im = _
  simp [Complex.mul_re,Complex.mul_im,symbol_re,symbol_im,sub_eq_add_neg,add_comm]
  unfold cart WA_U3Star_scaled4
  push_cast
  ring

private lemma real_scale (k : ℤ) (u : ℤ × ℤ) :
    toRealZ3 (scaleZ3 k u) = k * toRealZ3 u := by
  simp [scaleZ3,toRealZ3]
  ring

set_option maxHeartbeats 1200000 in
theorem fourier_table (a b c : Fin 4) :
    144 * WA law (idftMatrix 3) ![a,b,c] = toRealZ3 (WA_F3H_scaled144 a b c) := by
  have ht : (2*Real.sqrt 3)^4 = 144 := by
    rw [mul_pow,show 4 = 2*2 by decide,pow_mul (Real.sqrt 3),Real.sq_sqrt (by norm_num)]
    norm_num
  have h : ((2*Real.sqrt 3 : ℝ):ℂ) • idftMatrix 3 = fourierRaw := by
    push_cast
    exact idft_exact
  rw [← ht,scaled _ _ _ h,coordinates]
  have add (u v) := (toRealZ3_hom u v).1
  have sub (u v) := (toRealZ3_hom u v).2.1
  have mul (u v) := (toRealZ3_hom u v).2.2
  let u : ℂ := -1 + Real.sqrt 3 * I
  let v : ℂ := -1 - Real.sqrt 3 * I
  change cart (2*symbol a+2*symbol b+2*symbol c).re (2*symbol a+2*symbol b+2*symbol c).im
    (2*symbol a+u*symbol b+v*symbol c).re (2*symbol a+u*symbol b+v*symbol c).im
    (2*symbol a+v*symbol b+u*symbol c).re (2*symbol a+v*symbol b+u*symbol c).im = _
  simp only [WA_F3H_scaled144,add,sub,mul,real_scale]
  let R (k : Fin 4) : ℝ := qpskReZ k
  let J (k : Fin 4) : ℝ := qpskImZ k
  let t : ℝ := Real.sqrt 3
  trans cart (2*(R a+R b+R c)) (2*(J a+J b+J c))
    (2*R a-R b-R c+(-J b+J c)*t) (2*J a-J b-J c+(R b-R c)*t)
    (2*R a-R b-R c+(J b-J c)*t) (2*J a-J b-J c+(-R b+R c)*t)
  · congr 1 <;>
      simp [u,v,Complex.mul_re,Complex.mul_im,symbol_re,symbol_im,R,J,t] <;> ring
  · simp [cart,toRealZ3,R,J,t]

#print axioms OFDMISAC.Paper3.Three.candidate_table
#print axioms OFDMISAC.Paper3.Three.fourier_table

end
end OFDMISAC.Paper3.Three
