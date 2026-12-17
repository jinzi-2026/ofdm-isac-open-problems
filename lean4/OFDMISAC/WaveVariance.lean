import WaveLaw

/-! # Paper 3, exact variance splitting for any fixed matrix

The terms of the fourth-order noncircular moment are indexed by ordered
pairs of distinct columns. The factor from aperiodic Parseval is absorbed
into Q, including when the two rows of the squared energy differ. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Fourier (truncated)
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
open OFDMISAC.Paper3.Hoeffding
noncomputable section
variable {A : Type} [Fintype A] {N M : ℕ} (d : Law A)


def off (f : Fin N → Fin N → ℂ) := ∑ i, ∑ j ∈ univ.erase i, f i j

lemma collapse (p : Fin N → ℂ) (K : Duo N → Duo N → ℂ) :
    (∑ r, ∑ s, ∑ t, ∑ u, K r s * K t u * extra d p r s t u) =
    off fun i j => K (i,i) (j,j)^2 * term d p i j := by
  have e (r s : Duo N) : (∑ t, ∑ u, K r s * K t u * extra d p r s t u) =
      if r.2 = r.1 then (if s.2 = s.1 then (if s.1 = r.1 then 0 else
        K r s ^ 2 * term d p r.1 s.1) else 0) else 0 := by
    rcases r with ⟨i,k⟩
    rcases s with ⟨j,l⟩
    by_cases hk : k = i
    · subst k
      by_cases hl : l = j
      · subst l
        by_cases h : j = i
        · simp [extra, concentrated, h]
        rw [sum_eq_single_of_mem (i,i) (mem_univ _)]
        · rw [sum_eq_single_of_mem (j,j) (mem_univ _)]
          · simp [extra,concentrated,h,Ne.symm h,pow_two]
          · intro b _ hb
            simp [extra,concentrated,hb]
        · intro a _ ha
          simp [extra,concentrated,ha]
      · simp [extra,concentrated,hl]
    · simp [extra,concentrated,hk]
  simp_rw [e]
  rw [Fintype.sum_prod_type,off]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [Fintype.sum_prod_type]
    simp only [↓reduceIte,sum_ite_eq',mem_univ]
    rw [← sum_erase_add _ _ (mem_univ i),ite_eq_left rfl,add_zero]
    exact sum_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj)
  · intro k _ hk
    simp [hk]

def radialPart (V : Matrix (Fin M) (Fin N) ℂ) := secondPart d V - meanPart d V ^ 2

theorem variance_formula (hd : Fourfold d) (V : Matrix (Fin M) (Fin N) ℂ)
    (p : Fin N → ℂ) (hp : ∀ i, ‖p i‖ = 1) :
    (variance d (W d (phased V p)) : ℂ) = radialPart d V +
      off fun i j => energyCoeff V (i,i) (j,j)^2 * term d p i j := by
  rw [variance_two,Complex.ofReal_sub,Complex.ofReal_pow,mean_formula d V hd p hp,
    second_formula d V hd p hp,collapse,radialPart]
  ring

def background (U : Matrix (Fin N) (Fin N) ℂ) :=
  (2 * (N:ℂ))^2 * radialPart d (truncated N * U)

theorem phase_identity (hd : Fourfold d) (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ)
    (p : Fin N → ℂ) (hp : ∀ i, ‖p i‖ = 1) :
    (variance d (WA d (U * diagonal p)) : ℂ) = background d U +
      off fun i j => Q (truncated N * U) i j ^ 2 * term d p i j := by
  have he : truncated N * (U * diagonal p) = phased (truncated N * U) p := by
    rw [← Matrix.mul_assoc]
    ext
    simp [phased]
  rw [aperiodic_parseval d hN,variance_scale,he,Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast,Complex.ofReal_ofNat,
    variance_formula d hd _ p hp,mul_add,background]
  congr 1
  simp only [off,mul_sum,Q_eq,Nat.cast_mul,Nat.cast_ofNat]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.collapse
#print axioms OFDMISAC.Paper3.Wave.variance_formula
#print axioms OFDMISAC.Paper3.Wave.phase_identity
