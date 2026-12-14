import TwoSample

/-! # Finite independent pair averages and the fourth complex moment -/
namespace OFDMISAC.Paper3.Two
open Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix idftMatrix matEntry aperiodicACF)
open OFDMISAC.Paper1.Signal (signal)
open OFDMISAC.Paper2.Ranging (Law wordMass)
open OFDMISAC.Paper3.Hoeffding (WA variance variance_two)
noncomputable section
variable {A : Type} [Fintype A] (d : Law A)

def moment (r : ℕ) := ∑ a, d.p a * radius d a ^ r
def gamma := ∑ a, (d.p a : ℂ) * d.sym a ^ 4

/-- Vanishing of the first three angular harmonics at each radius. -/
def Silent : Prop := ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ f : ℝ → ℂ,
  ∑ a, (d.p a : ℂ) * (f (radius d a) * d.sym a ^ k) = 0

lemma quarter (e : Equiv.Perm A) (he : ∀ a, d.sym (e a) = Complex.I * d.sym a)
    (hp : ∀ a, d.p (e a) = d.p a) : Silent d := by
  intro k hk hk' f
  let g := fun a => (d.p a : ℂ)*(f (radius d a)*d.sym a^k)
  have h : ∑ a, g a = Complex.I^k * ∑ a, g a := by
    rw [mul_sum]
    refine (Fintype.sum_equiv e (fun a => Complex.I^k * g a) g fun a => ?_).symm
    simp only [g,radius,hp,he,norm_mul,Complex.norm_I,one_mul,mul_pow]
    ring
  have hn : Complex.I^k ≠ 1 := by
    have hx : k=1 ∨ k=2 ∨ k=3 := by omega
    rcases hx with rfl|rfl|rfl <;> norm_num [Complex.ext_iff,Complex.I_sq,
      show Complex.I^3 = -Complex.I from by rw [pow_succ,Complex.I_sq,neg_one_mul]]
  exact (mul_eq_zero.mp (show (Complex.I^k-1)*(∑ a, g a) = 0 from by
    rw [sub_mul,one_mul,← h,sub_self])).resolve_left (sub_ne_zero.mpr hn)

def avg (f : A → A → ℝ) := ∑ a, ∑ b, d.p a * d.p b * f a b

lemma expectation (f : A → A → ℝ) :
    OFDMISAC.Paper1.Moments.expect d (fun x : Fin 2 → A => f (x 0) (x 1)) = avg d f := by
  let e : (Fin 2 → A) ≃ A × A :=
    ⟨fun x => (x 0,x 1),fun t => ![t.1,t.2],
      by
        intro x
        funext i
        fin_cases i <;> rfl,by intro t; rfl⟩
  unfold avg OFDMISAC.Paper1.Moments.expect
  rw [← Fintype.sum_prod_type (fun t => d.p t.1 * d.p t.2 * f t.1 t.2)]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [wordMass,Fin.prod_univ_two]
  rfl

lemma avg_add (f g : A → A → ℝ) : avg d (fun a b => f a b + g a b) = avg d f + avg d g :=
  by simp only [avg,mul_add,sum_add_distrib]

lemma avg_sub (f g : A → A → ℝ) : avg d (fun a b => f a b - g a b) = avg d f - avg d g :=
  by simp only [avg,mul_sub,sum_sub_distrib]

lemma avg_const (c : ℝ) (f : A → A → ℝ) :
    avg d (fun a b => c*f a b) = c * avg d f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_prod (r s : ℕ) :
    avg d (fun a b => radius d a ^ r * radius d b ^ s) = moment d r * moment d s := by
  rw [avg,moment,moment,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma re_scale (r : ℝ) (z : ℂ) : ((r:ℂ)*z).re = r*z.re := by simp [Complex.mul_re]

lemma harmonic (hd : Silent d) (w : ℂ) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 3)
    (g : ℝ → ℝ → ℝ) :
    avg d (fun a b => g (radius d a) (radius d b) * (cross d w a b ^ k).re) = 0 := by
  rw [avg,sum_comm]
  refine sum_eq_zero fun b _ => ?_
  have h := hd k h1 h2 (fun t => (g t (radius d b) : ℂ))
  have he := congrArg (fun z : ℂ => ((d.p b:ℂ) * w^k * conj (d.sym b)^k * z).re) h
  simp only [mul_zero,Complex.zero_re,mul_sum,Complex.re_sum] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun a _ => ?_
  rw [← re_scale,← re_scale,Complex.ofReal_mul,cross,mul_pow,mul_pow]
  congr 1
  ring

lemma fourth_harmonic (w : ℂ) :
    avg d (fun a b => (cross d w a b ^ 4).re) = (w^4).re * ‖gamma d‖^2 := by
  have h : (w^4).re * ‖gamma d‖^2 = (w^4*(gamma d * conj (gamma d))).re := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm (w^4),re_scale,mul_comm]
  rw [h,avg,gamma,map_sum,sum_mul_sum]
  simp only [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← re_scale,Complex.ofReal_mul,cross,mul_pow,mul_pow,map_mul,map_pow,Complex.conj_ofReal]
  congr 1
  ring

end
end OFDMISAC.Paper3.Two
#print axioms OFDMISAC.Paper3.Two.quarter
#print axioms OFDMISAC.Paper3.Two.fourth_harmonic
