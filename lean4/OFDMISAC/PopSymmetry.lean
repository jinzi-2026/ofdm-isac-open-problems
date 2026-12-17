import PopQuadrature
import StationMirror

/-! # Preserving the exact moments when averaging over symmetries -/
namespace OFDMISAC.Paper3.Population
open Finset MeasureTheory
open scoped ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
noncomputable section
variable {μ : Measure ℂ} {A : Type} [Fintype A] {d : Law A}
open OFDMISAC.Paper3.Station OFDMISAC.Paper3.Wave

def blend (d : Law A) (T : ℂ → ℂ) : Law (Bool × A) where
  sym i := if i.1 then T (d.sym i.2) else d.sym i.2
  p i := d.p i.2 / 2
  nonneg i := div_nonneg (d.nonneg _) (by norm_num)
  sum_one := by simp [Fintype.sum_prod_type,← sum_div,d.sum_one]

lemma blend_avg (d : Law A) (T f : ℂ → ℂ) :
    avg (blend d T) f = (avg d (f ∘ T) + avg d f) / 2 := by
  simp only [blend,avg,Fintype.sum_prod_type,Fintype.sum_bool,Bool.false_eq_true,↓reduceIte,
    Function.comp_apply,Complex.ofReal_div,Complex.ofReal_ofNat,add_div,sum_div]
  congr 1
  all_goals exact sum_congr rfl fun _ _ => by ring

theorem blend_matches (h : Matches μ d) {T : ℂ → ℂ} (ht : MeasurePreserving T μ μ)
    (hp : ∀ a b, ∃ c : ℂ, (power a b ∘ T = fun z => c * power a b z) ∨
                            (power a b ∘ T = fun z => c * power b a z)) :
    Matches μ (blend d T) := by
  intro a b ha hb
  have hc : Continuous (power a b) := by unfold power; fun_prop
  have he : (∫ z, (power a b ∘ T) z ∂μ) = ∫ z, power a b z ∂μ := by
    change (∫ z, power a b (T z) ∂μ) = _
    rw [← integral_map ht.measurable.aemeasurable hc.aestronglyMeasurable,ht.map_eq]
  have scale (c : ℂ) (l k : ℕ) (hl : l ≤ 4) (hk : k ≤ 4) :
      avg d (fun z => c * power l k z) = ∫ z, c * power l k z ∂μ := by
    rw [integral_const_mul,← h l k hl hk,avg,avg,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have ee : avg d (power a b ∘ T) = ∫ z, (power a b ∘ T) z ∂μ := by
    obtain ⟨c,e|e⟩ := hp a b
    · rw [e]
      exact scale _ _ _ ha hb
    · rw [e]
      exact scale _ _ _ hb ha
  rw [blend_avg,ee,he,h a b ha hb]
  ring

theorem blend_rotate (h : Matches μ d) {r : ℂ}
    (ht : MeasurePreserving (fun z => r*z) μ μ) : Matches μ (blend d (fun z => r*z)) := by
  apply blend_matches h ht
  intro a b
  refine ⟨r^a * conj r^b,Or.inl ?_⟩
  funext z
  simp only [Function.comp_apply,power,map_mul,mul_pow]
  ring

theorem blend_reflect (h : Matches μ d) (ht : MeasurePreserving (conj : ℂ → ℂ) μ μ) :
    Matches μ (blend d conj) := by
  apply blend_matches h ht
  intro a b
  refine ⟨1,Or.inr ?_⟩
  funext z
  simp [power,mul_comm]

theorem blend_mirrors (d : Law A) : Mirrors (blend d conj) := by
  intro f
  change avg (blend d conj) (f ∘ conj) = avg (blend d conj) f
  rw [blend_avg,blend_avg,add_comm]
  simp [Function.comp_def]

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.blend_matches
#print axioms OFDMISAC.Paper3.Population.blend_rotate
#print axioms OFDMISAC.Paper3.Population.blend_reflect
#print axioms OFDMISAC.Paper3.Population.blend_mirrors
