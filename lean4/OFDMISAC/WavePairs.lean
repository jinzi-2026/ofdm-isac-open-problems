import MixedMoments

/-! # A pair-indexed expansion of the original fourth-power statistic

The column-pair coefficient is summed over output rows first. Its
diagonal-pair restriction yields the matrix Q in the manuscript. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Fourier (truncated)
open OFDMISAC.Paper2.Ranging (Law wordMass independent)
open OFDMISAC.Paper3.Hoeffding
noncomputable section
variable {A : Type} [Fintype A] {N M : ℕ} (d : Law A)

abbrev Duo (N : ℕ) := Fin N × Fin N
def occ (r : Duo N) (i : Fin N) : ℕ :=
  (if i = r.1 then 1 else 0) + (if i = r.2 then 1 else 0)

lemma occ_le (r : Duo N) (i : Fin N) : occ r i ≤ 2 := by unfold occ; split_ifs <;> decide

lemma occ_total (r : Duo N) : ∑ i, occ r i = 2 := by
  simp [occ,sum_add_distrib]

def energyCoeff (V : Matrix (Fin M) (Fin N) ℂ) (r s : Duo N) : ℂ :=
  ∑ m, V m r.1 * V m r.2 * conj (V m s.1 * V m s.2)

def Q (V : Matrix (Fin M) (Fin N) ℂ) (i j : Fin N) : ℂ :=
  M * ∑ m, V m i ^ 2 * conj (V m j) ^ 2

lemma Q_eq (V : Matrix (Fin M) (Fin N) ℂ) (i j : Fin N) :
    Q V i j = M * energyCoeff V (i,i) (j,j) := by
  simp only [Q,energyCoeff,pow_two,map_mul]

def atom (p : Fin N → ℂ) (a b : Fin N → ℕ) (x : Fin N → A) : ℂ :=
  ∏ i, (p i * d.sym (x i)) ^ a i * conj (p i * d.sym (x i)) ^ b i

def avg (f : (Fin N → A) → ℂ) : ℂ := ∑ x, (wordMass d x : ℂ) * f x

lemma atom_avg (p : Fin N → ℂ) (a b : Fin N → ℕ) :
    avg d (atom d p a b) = ∏ i, mixed d (p i) (a i) (b i) :=
  independent d (fun i x => (p i * d.sym x) ^ a i * conj (p i * d.sym x) ^ b i)

lemma atom_mul (p : Fin N → ℂ) (a b c e : Fin N → ℕ) (x : Fin N → A) :
    atom d p a b x * atom d p c e x = atom d p (a+c) (b+e) x := by
  rw [atom,atom,atom,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply,pow_add]
  ring

lemma pair_prod (x : Fin N → ℂ) (r : Duo N) :
    ∏ i, x i ^ occ r i = x r.1 * x r.2 := by
  have h (j : Fin N) : ∏ i, x i ^ (if i = j then 1 else 0 : ℕ) = x j := by
    rw [prod_eq_single_of_mem j (mem_univ _)]
    · simp
    · intro i _ hi
      simp [hi]
  simp only [occ,pow_add,prod_mul_distrib,h]

theorem expand (V : Matrix (Fin M) (Fin N) ℂ) (p : Fin N → ℂ) (x : Fin N → A) :
    (W d (phased V p) x : ℂ) =
      ∑ r, ∑ s, energyCoeff V r s * atom d p (occ r) (occ s) x := by
  let y (i : Fin N) := p i * d.sym (x i)
  have e (m : Fin M) :
      (∑ i, phased V p m i * d.sym (x i))^2 =
        ∑ r : Duo N, V m r.1 * y r.1 * (V m r.2 * y r.2) := by
    rw [sq,sum_mul_sum,Fintype.sum_prod_type]
    simp only [phased,y,mul_assoc]
  have h (z : ℂ) : ((‖z‖^4 : ℝ) : ℂ) = z^2 * conj (z^2) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,← pow_mul]
  simp only [W,Complex.ofReal_sum,h,e,map_sum,sum_mul_sum]
  simp only [energyCoeff,sum_mul]
  conv_rhs =>
    enter [2,r]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  rw [atom,prod_mul_distrib,pair_prod y r,pair_prod (fun i => conj (y i)) s]
  simp only [map_mul]
  ring

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.atom_avg
#print axioms OFDMISAC.Paper3.Wave.Q_eq
#print axioms OFDMISAC.Paper3.Wave.expand
