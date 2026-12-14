import RangingProbability

/-! # Finite-law regularization bridge

Fill rejected words with the conditional mean. The resulting score
has exactly that unconditional mean and agrees with the regularized
score on the good event. Nonnegativity gives a single maximum of
the pointwise bounds in front of the bad-event probability.

The concentration estimate and spectral bounds are explicit inputs.
-/
namespace OFDMISAC.Paper2.Ranging.Bridge
open Finset
noncomputable section
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] {N : ℕ}
variable (D : Design N I) (d : Law A) (ρ : ℝ) (U : Matrix (Fin N) (Fin N) ℂ)

def tail (G : (Fin N → ℝ) → Bool) :=
  average d U (fun w => if G w then 0 else 1)

private lemma mono (f g : (Fin N → ℝ) → ℝ)
    (h : ∀ x, f (powers d.sym U x) ≤ g (powers d.sym U x)) :
    average d U f ≤ average d U g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (word_nonneg d _)

private lemma constant (c : ℝ) : average d U (fun _ => c) = c := by
  rw [average,← sum_mul,word_sum_one,one_mul]

private lemma add (f g : (Fin N → ℝ) → ℝ) :
    average d U (fun w => f w + g w) = average d U f + average d U g :=
  by simp only [average,mul_add,sum_add_distrib]

private lemma sub (f g : (Fin N → ℝ) → ℝ) :
    average d U (fun w => f w - g w) = average d U f - average d U g :=
  by simp only [average,mul_sub,sum_sub_distrib]

private lemma scale (c : ℝ) (f : (Fin N → ℝ) → ℝ) :
    average d U (fun w => c*f w) = c * average d U f := by
  simp only [average,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma mass (G : (Fin N → ℝ) → Bool)
    (hg : ∀ x, G (powers d.sym U x) → accepted D ρ (powers d.sym U x)) :
    1 - tail d U G ≤ probability D d ρ U := by
  rw [← constant d U 1,tail,probability,← sub]
  apply mono
  intro x
  by_cases h : G (powers d.sym U x)
  · simp [h,hg x h]
  simp [h]
  split <;> norm_num

lemma cost_bound (F : ℝ) (hp : 0 < probability D d ρ U)
    (hf : ∀ x, accepted D ρ (powers d.sym U x) →
      cost D (powers d.sym U x) ∈ Set.Icc 0 F) :
    objective D d ρ U ∈ Set.Icc 0 F := by
  constructor
  · apply div_nonneg _ hp.le
    rw [← constant d U 0,numerator]
    apply mono
    intro x
    split
    · next h => exact (hf x h).1
    · exact le_rfl
  · rw [objective,div_le_iff₀ hp,numerator,probability,← scale]
    apply mono
    intro x
    by_cases h : accepted D ρ (powers d.sym U x)
    · simpa only [h,↓reduceIte,mul_one] using (hf x h).2
    simp [h]

def fill (w : Fin N → ℝ) := if accepted D ρ w then cost D w else objective D d ρ U

lemma fill_mean (hp : 0 < probability D d ρ U) :
    average d U (fill D d ρ U) = objective D d ρ U := by
  let c := objective D d ρ U
  have he : fill D d ρ U = fun w =>
      (if accepted D ρ w then cost D w else 0) +
        c * (1-(if accepted D ρ w then 1 else 0)) := by
    funext w
    unfold fill c
    split <;> ring
  rw [he,add,scale,sub,constant]
  change numerator D d ρ U + c*(1-probability D d ρ U) = c
  unfold c objective
  field_simp
  ring

structure Control (G : (Fin N → ℝ) → Bool) (g : (Fin N → ℝ) → ℝ) (F P ε : ℝ) : Prop where
  tail_le : tail d U G ≤ ε
  small : ε ≤ 1/2
  good : ∀ x, G (powers d.sym U x) → accepted D ρ (powers d.sym U x)
  agree : ∀ x, G (powers d.sym U x) → cost D (powers d.sym U x) = g (powers d.sym U x)
  cost_le : ∀ x, accepted D ρ (powers d.sym U x) → cost D (powers d.sym U x) ∈ Set.Icc 0 F
  regular_le : ∀ x, g (powers d.sym U x) ∈ Set.Icc 0 P

variable {G : (Fin N → ℝ) → Bool} {g : (Fin N → ℝ) → ℝ} {F P ε : ℝ}

theorem bridge (h : Control D d ρ U G g F P ε) :
    1/2 ≤ probability D d ρ U ∧
    |objective D d ρ U - average d U g| ≤ max F P * ε := by
  have hp : 1/2 ≤ probability D d ρ U := by
    linarith [mass D d ρ U G h.good,h.tail_le,h.small]
  have hpos : 0 < probability D d ρ U := by linarith
  have hc := cost_bound D d ρ U F hpos h.cost_le
  have hF : 0 ≤ F := hc.1.trans hc.2
  have hB : 0 ≤ max F P := hF.trans (le_max_left _ _)
  refine ⟨hp,?_⟩
  rw [← fill_mean D d ρ U hpos,← sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.tail_le hB)
  rw [tail,← scale]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro x _
  rw [abs_mul,abs_of_nonneg (word_nonneg d x)]
  apply mul_le_mul_of_nonneg_left _ (word_nonneg d x)
  by_cases he : G (powers d.sym U x)
  · simp [fill,he,h.good x he,h.agree x he]
  have hc' : fill D d ρ U (powers d.sym U x) ∈ Set.Icc 0 F := by
    unfold fill
    split
    · next hf => exact h.cost_le x hf
    · exact hc
  dsimp only
  rw [show (if G (powers d.sym U x) then (0:ℝ) else 1) = 1 from by simp [he],mul_one,abs_le]
  constructor
  · linarith [hc'.1,(h.regular_le x).2,le_max_right F P]
  · linarith [hc'.2,(h.regular_le x).1,le_max_left F P]

theorem exponential_bridge (C c : ℝ) (Bf Bp : ℝ)
    (h : Control D d ρ U G g (Bf/N) (Bp/N) (C * Real.exp (-c*N))) :
    1/2 ≤ probability D d ρ U ∧
    |objective D d ρ U - average d U g| ≤
      (max Bf Bp * C) * (N:ℝ)⁻¹ * Real.exp (-c*N) := by
  obtain ⟨hp,he⟩ := bridge D d ρ U h
  refine ⟨hp,he.trans_eq ?_⟩
  have hmax : max (Bf/N) (Bp/N) = max Bf Bp / N := by
    rcases le_total Bf Bp with hh|hh
    · rw [max_eq_right hh,max_eq_right (div_le_div_of_nonneg_right hh (by positivity))]
    · rw [max_eq_left hh,max_eq_left (div_le_div_of_nonneg_right hh (by positivity))]
  rw [hmax,div_eq_mul_inv]
  ring

theorem transfer (V : Matrix (Fin N) (Fin N) ℂ) (h : Control D d ρ U G g F P ε)
    (hv : Control D d ρ V G g F P ε) (gap : ℝ)
    (hreg : gap ≤ average d U g - average d V g) :
    gap - 2*max F P * ε ≤ objective D d ρ U - objective D d ρ V ∧
    (2*max F P * ε < gap → objective D d ρ V < objective D d ρ U) := by
  have hu := (abs_le.mp (bridge D d ρ U h).2).1
  have hw := (abs_le.mp (bridge D d ρ V hv).2).2
  constructor
  · linarith
  intro _
  linarith

end
end OFDMISAC.Paper2.Ranging.Bridge

#print axioms OFDMISAC.Paper2.Ranging.Bridge.fill_mean
#print axioms OFDMISAC.Paper2.Ranging.Bridge.bridge
#print axioms OFDMISAC.Paper2.Ranging.Bridge.exponential_bridge
#print axioms OFDMISAC.Paper2.Ranging.Bridge.transfer
