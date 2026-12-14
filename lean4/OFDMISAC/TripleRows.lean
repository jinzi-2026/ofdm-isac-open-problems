import TriplePower

/-! # Factorizing the row contractions -/
namespace OFDMISAC.Paper2.Ranging.Third
open Finset
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper1.Moments (Standard kurtosis expect)
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)

def dot (u v : Row N) := ∑ i, u i * conj (v i)
def four (u v a b : Row N) := ∑ i, u i*v i * conj (a i*b i)
def triples (u v w : Row N) := ∑ i, ‖u i‖^2 * ‖v i‖^2 * ‖w i‖^2

def baseTerm (u v w : Row N) :=
      dot u u*dot v v*dot w w +
      dot u u*dot v w*dot w v +
      dot u v*dot v u*dot w w +
      dot u w*dot v u*dot w v +
      dot u v*dot v w*dot w u +
      dot u w*dot v v*dot w u

def pairTerm (u v w : Row N) := four u v u v * dot w w +
    four u v u w * dot w v + four u v v w * dot w u

private lemma all_term (u v w : Row N) :
    triple u v w (hcAll u v w) = baseTerm u v w := by
  unfold hcAll baseTerm
  simp only [triple_add]
  have e (x y z : Row N) : dot u x * dot v y * dot w z =
      ∑ i, ∑ j, ∑ k, (u i * conj (x i)) * (v j * conj (y j)) * (w k * conj (z k)) := by
    unfold dot
    rw [sum_mul_sum]
    simp only [sum_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [mul_sum]
  simp only [e,triple,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [hc,map_mul]
  ring

private lemma double_term (u v w : Row N) :
    ∑ i, ∑ k, u i*v i*w k*hcPair u v w i k = pairTerm u v w := by
  unfold pairTerm four dot
  rw [sum_mul_sum,sum_mul_sum,sum_mul_sum]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  simp only [hcPair,hc,map_mul]
  ring

private lemma pair1 (u v w : Row N) :
    triple u v w (fun i j k => if i=j then hcPair u v w i k else 0) = pairTerm u v w := by
  simp [triple,mul_ite,sum_ite_irrel,← double_term]

private lemma pair2 (u v w : Row N) :
    triple u v w (fun i j k => if i=k then hcPair u v w i j else 0) = pairTerm u w v := by
  rw [← double_term]
  simp only [triple,mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [hcPair,hc,map_mul]
  ring

private lemma pair3 (u v w : Row N) :
    triple u v w (fun i j k => if j=k then hcPair u v w j i else 0) = pairTerm v w u := by
  rw [← double_term,sum_comm]
  simp only [triple,mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [hcPair,hc,map_mul]
  ring

private lemma diag3 (u v w : Row N) (f : Fin N → ℂ) :
    triple u v w (fun i j k => if i=j ∧ i=k then f i else 0) =
    ∑ i, u i*v i*w i * f i := by
  simp [triple,ite_and,mul_ite,sum_ite_irrel]

lemma full_expansion (hd : Balanced d) (u v w : Row N) :
    (rawPower d u v w : ℂ) = baseTerm u v w +
      ((kurtosis d : ℂ)-2)*(pairTerm u v w + pairTerm u w v + pairTerm v w u) +
      ((sixth d : ℂ)-9*kurtosis d+12-skew d)*triples u v w +
      (skew d : ℂ) * (‖cubic u v w‖^2 : ℝ) := by
  have e1 : triple u v w (fun i j k => if i=j ∧ i=k then hc u v w i i i else 0) =
      (triples u v w : ℂ) := by
    rw [diag3]
    simp only [hc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,mul_pow,triples,
      Complex.ofReal_sum,Complex.ofReal_mul]
  have e2 : triple u v w (fun i j k => if i=j ∧ i=k then conj (cubic u v w) else 0) =
      ((‖cubic u v w‖^2 : ℝ) : ℂ) := by
    rw [diag3,← sum_mul,← cubic,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [raw_eq]
  simp_rw [inner d hd]
  simp only [triple_add,triple_const,all_term,pair1,pair2,pair3,e1,e2]

end
end OFDMISAC.Paper2.Ranging.Third
#print axioms OFDMISAC.Paper2.Ranging.Third.full_expansion
