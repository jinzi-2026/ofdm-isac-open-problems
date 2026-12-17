import PopSymmetry

/-! # Finite quadrature with conjugation and quarter-turn invariance -/
namespace OFDMISAC.Paper3.Population
open Finset MeasureTheory
open scoped ComplexConjugate
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
noncomputable section
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {N : ℕ} {A : Type} [Fintype A] {d : Law A}
open OFDMISAC.Paper3.Station OFDMISAC.Paper3.Wave

def rot (z : ℂ) := Complex.I*z
def second (z : ℂ) := (Complex.I*Complex.I)*z

lemma sym_four (d : Law A) : Fourfold (blend (blend d second) rot) := by
  intro f
  change avg (blend (blend d second) rot) (f ∘ rot) = avg (blend (blend d second) rot) f
  have e : rot ∘ rot = second := by funext z; simp only [Function.comp_apply,rot,second,mul_assoc]
  have ee : second ∘ second = id := by
    funext z
    simp [second,← sq,Complex.I_sq]
  rw [blend_avg,blend_avg _ _ f]
  have e1 : (f ∘ rot) ∘ rot = f ∘ second := by rw [Function.comp_assoc,e]
  rw [e1,blend_avg,blend_avg _ _ f,Function.comp_assoc f second,ee,Function.comp_id]
  ring

lemma reflect_four (hd : Fourfold d) : Fourfold (blend d conj) := by
  intro f
  change avg (blend d conj) (f ∘ rot) = avg (blend d conj) f
  have h (g : ℂ → ℂ) : avg d (g ∘ rot) = avg d g := hd g
  have e : ((f ∘ rot) ∘ conj) ∘ rot = f ∘ conj := by
    funext z
    simp only [Function.comp_apply,rot,map_mul,Complex.conj_I,mul_neg,neg_mul,
      ← mul_assoc,← sq,Complex.I_sq,neg_neg,one_mul]
  rw [blend_avg,blend_avg _ _ f,h f,← h ((f ∘ rot) ∘ conj),e]

theorem quarter_rule (h : Eighth μ) (hr : MeasurePreserving rot μ μ) :
    ∃ (B : Type) (_ : Fintype B) (q : Law B), Matches μ q ∧ Fourfold q := by
  obtain ⟨B,i,q,hq⟩ := quadrature h
  have hs : MeasurePreserving second μ μ := by
    have e : rot ∘ rot = second := by funext z; simp only [Function.comp_apply,rot,second,mul_assoc]
    rw [← e]
    exact hr.comp hr
  have hm := blend_rotate hq (r := Complex.I*Complex.I) hs
  exact ⟨_,_,_,blend_rotate hm (r := Complex.I) hr,sym_four q⟩

theorem dihedral_rule (h : Eighth μ) (hc : MeasurePreserving (conj : ℂ → ℂ) μ μ)
    (hr : MeasurePreserving rot μ μ) :
    ∃ (B : Type) (_ : Fintype B) (q : Law B), Matches μ q ∧ Mirrors q ∧ Fourfold q := by
  obtain ⟨B,i,q,hq,h4⟩ := quarter_rule h hr
  exact ⟨_,_,_,blend_reflect hq hc,blend_mirrors q,reflect_four h4⟩

end
end OFDMISAC.Paper3.Population

#print axioms OFDMISAC.Paper3.Population.sym_four
#print axioms OFDMISAC.Paper3.Population.reflect_four
#print axioms OFDMISAC.Paper3.Population.quarter_rule
#print axioms OFDMISAC.Paper3.Population.dihedral_rule
