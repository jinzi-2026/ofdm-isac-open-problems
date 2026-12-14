import SixContractions

/-! # From six-symbol moments to the three receive rows -/
namespace OFDMISAC.Paper2.Ranging.Third
open Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper1.Moments (Standard kurtosis expect)
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

abbrev Row (N : ℕ) := Fin N → ℂ
def triple (u v w : Row N) (f : Fin N → Fin N → Fin N → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, u i * v j * w k * f i j k

def negRow (u : Row N) : Row N := fun i => conj (u i)

lemma triple_add (u v w : Row N) (f g : Fin N → Fin N → Fin N → ℂ) :
    triple u v w (fun i j k => f i j k + g i j k) =
      triple u v w f + triple u v w g := by simp only [triple,mul_add,sum_add_distrib]

lemma triple_const (u v w : Row N) (z : ℂ) (f : Fin N → Fin N → Fin N → ℂ) :
    triple u v w (fun i j k => z * f i j k) = z * triple u v w f := by
  simp only [triple,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    mul_left_comm _ _ _

lemma triple_pin (u v w : Row N) (i j k : Fin N) :
    triple u v w (pin i j k) = u i*v j*w k := by
  simp [triple,pin,ite_and,mul_ite,sum_ite_irrel]

def hc (u v w : Row N) (i j k : Fin N) := conj (u i * v j * w k)
def hcPair (u v w : Row N) (i k : Fin N) :=
  hc u v w i i k + hc u v w i k i + hc u v w k i i
def hcAll (u v w : Row N) (i j k : Fin N) :=
  hc u v w i j k + hc u v w i k j + hc u v w j i k +
  hc u v w j k i + hc u v w k i j + hc u v w k j i

def cubic (u v w : Row N) := ∑ i, u i*v i*w i

lemma inner (hd : Balanced d) (u v w : Row N) (i j k : Fin N) :
    triple (negRow u) (negRow v) (negRow w) (six d i j k) =
      hcAll u v w i j k +
      ((kurtosis d : ℂ)-2) * ((if i=j then hcPair u v w i k else 0) +
        (if i=k then hcPair u v w i j else 0) + (if j=k then hcPair u v w j i else 0)) +
      ((sixth d : ℂ)-9*kurtosis d+12-skew d) *
        (if i=j ∧ i=k then hc u v w i i i else 0) +
      (skew d : ℂ) * (if i=j ∧ i=k then conj (cubic u v w) else 0) := by
  have hp (f : Fin N → Fin N → Fin N → ℂ) (p : Prop) [Decidable p] :
      triple (negRow u) (negRow v) (negRow w) (fun a b c => if p then f a b c else 0) =
        if p then triple (negRow u) (negRow v) (negRow w) f else 0 := by
    by_cases h : p <;> simp [triple,h]
  have he : triple (negRow u) (negRow v) (negRow w)
      (fun a b c => if a=b ∧ a=c then 1 else 0) = conj (cubic u v w) := by
    simp [triple,negRow,cubic,ite_and,mul_ite,sum_ite_irrel]
  have hae (a b c : Fin N) :
      (if i=j ∧ i=k ∧ a=b ∧ a=c then (1:ℂ) else 0) =
        if i=j ∧ i=k then (if a=b ∧ a=c then 1 else 0) else 0 := by
    grind
  rw [show six d i j k = rhs d i j k from by funext a b c; exact wick_six d hd i j k a b c]
  unfold rhs allPairs pair
  simp only [hae,triple_add,triple_const,hp,triple_pin,he]
  simp only [hcAll,hcPair,hc,negRow,map_mul]

def signal (u : Row N) (x : Fin N → A) := ∑ i, u i*d.sym (x i)
def rawPower (u v w : Row N) :=
  expect d (fun x => ‖signal d u x‖^2 * ‖signal d v x‖^2 * ‖signal d w x‖^2)

private lemma split_signal (u v w : Row N) (x : Fin N → A) :
    signal d u x * signal d v x * signal d w x =
      triple u v w (fun i j k => d.sym (x i) * d.sym (x j) * d.sym (x k)) := by
  unfold signal triple
  rw [sum_mul_sum]
  simp only [sum_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def ce (f : (Fin N → A) → ℂ) := ∑ x, (wordMass d x : ℂ) * f x

private lemma move_out (u v w : Row N) (f : (Fin N → A) → Fin N → Fin N → Fin N → ℂ) :
    ce d (fun x => triple u v w (f x)) =
      triple u v w (fun i j k => ce d (fun x => f x i j k)) := by
  simp only [ce,triple,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma raw_eq (u v w : Row N) :
    (rawPower d u v w : ℂ) =
    triple u v w (fun i j k => triple (negRow u) (negRow v) (negRow w) (six d i j k)) := by
  let f := fun (x : Fin N → A) (i j k : Fin N) => d.sym (x i)*d.sym (x j)*d.sym (x k)
  have e (x : Fin N → A) :
      ((‖signal d u x‖^2 * ‖signal d v x‖^2 * ‖signal d w x‖^2 : ℝ) : ℂ) =
      triple u v w (fun i j k => triple (negRow u) (negRow v) (negRow w) (fun a b c =>
        f x i j k * (conj (d.sym (x a)) * conj (d.sym (x b)) * conj (d.sym (x c))))) := by
    have p (z : ℂ) : ((‖z‖^2 : ℝ):ℂ) = z*conj z := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul,Complex.ofReal_mul,p,p,p,mul_mul_mul_comm (signal d u x),
      mul_mul_mul_comm (signal d u x * signal d v x),← map_mul,← map_mul,split_signal]
    simp only [triple,negRow,map_sum,map_mul,f]
    simp only [sum_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold rawPower OFDMISAC.Paper1.Moments.expect
  simp only [Complex.ofReal_sum,Complex.ofReal_mul (wordMass d _),e]
  change ce d _ = _
  simp_rw [move_out]
  rfl

end
end OFDMISAC.Paper2.Ranging.Third
#print axioms OFDMISAC.Paper2.Ranging.Third.raw_eq
