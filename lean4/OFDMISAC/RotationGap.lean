import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # The polynomial comparison and limiting ratios in Paper 3, N = 4K

The two polynomial expressions are inputs. Their identification with the
waveform variances is a separate problem.
-/
namespace OFDMISAC.Paper3.Rotation
open Filter Topology
noncomputable section

def p (k u : ℝ) :=
  ((16*k^2-1)*(48*k^2-7)/60 - 2*(246*k^4+235*k^2-31)/15*u
    + 2*(606*k^4+170*k^2+139)/5*u^2 - 8*(511*k^4+350*k^2+219)/15*u^3
    + 4*(384*k^4+400*k^2+251)/15*u^4)/k

def q (k u : ℝ) :=
  ((4*k^2-1)*(52*k^2-1)/18 - 2*(917*k^4+785*k^2-82)/45*u
    + 4*(173*k^4+35*k^2+41)/3*u^2 - 16*(42*k^4+25*k^2+23)/3*u^3
    + 8*(144*k^4+160*k^2+131)/15*u^4)/k

theorem p_gap (k : ℝ) :
    p k 0 - p k (1/12) = (93528*k^4 + 174320*k^2 - 51803)/(77760*k) := by
  unfold p
  ring

theorem q_gap (k : ℝ) :
    q k 0 - q k (1/12) = (74664*k^4 + 103280*k^2 - 23939)/(38880*k) := by
  unfold q
  ring

theorem improvement {k : ℝ} (hk : 1 ≤ k) :
    p k (1/12) < p k 0 ∧ q k (1/12) < q k 0 := by
  have h2 : 1 ≤ k^2 := one_le_pow₀ hk
  constructor
  · rw [← sub_pos,p_gap]
    exact div_pos (by nlinarith [sq_nonneg (k^2)]) (by linarith)
  · rw [← sub_pos,q_gap]
    exact div_pos (by nlinarith [sq_nonneg (k^2)]) (by linarith)

private def P (x : ℝ) := (180360 - 76336*x^2 + 12175*x^4)/15552
private def P₀ (x : ℝ) := 64/5 - 8*x^2/3 + 7*x^4/60
private def Q (x : ℝ) := (374616 - 224240*x^2 + 26099*x^4)/38880
private def Q₀ (x : ℝ) := 104/9 - 28*x^2/9 + x^4/18

private theorem limit (f : ℝ → ℝ → ℝ) (a b : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hb0 : b 0 ≠ 0)
    (e : ∀ k : ℝ, k ≠ 0 → f k (1/12) = a k⁻¹ * k^3 ∧ f k 0 = b k⁻¹ * k^3) :
    Tendsto (fun k : ℕ => f k (1/12) / f k 0) atTop (𝓝 (a 0/b 0)) := by
  have h : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply ((ha.continuousAt.tendsto.comp h).div
    (hb.continuousAt.tendsto.comp h) hb0).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hn : (k:ℝ) ≠ 0 := by positivity
  rw [(e _ hn).1,(e _ hn).2,mul_div_mul_right _ _ (pow_ne_zero 3 hn)]
  rfl

theorem p_limit :
    Tendsto (fun k : ℕ => p k (1/12) / p k 0) atTop (𝓝 (4175/4608)) := by
  rw [show (4175/4608:ℝ) = P 0/P₀ 0 by norm_num [P,P₀]]
  apply limit p P P₀ (by unfold P; fun_prop)
    (by unfold P₀; fun_prop) (by norm_num [P₀])
  intro k hk
  unfold p P P₀
  constructor <;> field_simp
  all_goals ring

theorem q_limit :
    Tendsto (fun k : ℕ => q k (1/12) / q k 0) atTop (𝓝 (5203/6240)) := by
  rw [show (5203/6240:ℝ) = Q 0/Q₀ 0 by norm_num [Q,Q₀]]
  apply limit q Q Q₀ (by unfold Q; fun_prop)
    (by unfold Q₀; fun_prop) (by norm_num [Q₀])
  intro k hk
  unfold q Q Q₀
  constructor <;> field_simp
  all_goals ring

end
end OFDMISAC.Paper3.Rotation

#print axioms OFDMISAC.Paper3.Rotation.improvement
#print axioms OFDMISAC.Paper3.Rotation.p_limit
#print axioms OFDMISAC.Paper3.Rotation.q_limit
