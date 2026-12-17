import TailMatrix
import RangingProbability
import PowerFluctuations

/-! Paper 2. Specialize the sampled tail to the original Fisher design.
P is a whitening factor. The identities used below specify precisely
what is needed of the factors and the uniform norm bound. -/
namespace OFDMISAC.Paper2.Ranging.Tail
open Finset hiding expect
open OFDMISAC.Paper1.Moments (expect)
open OFDMISAC.Paper2.Ranging.Fourth
open scoped ComplexConjugate
noncomputable section
variable {A : Type} [Fintype A] {N : ℕ} (d : Law A)
open Matrix Real
open OFDMISAC.Paper1 (IsUnitaryMatrix)
open OFDMISAC.Paper2.Coupling (conjugated diagonalSample)

open scoped Matrix.Norms.L2Operator
variable {L : ℕ} (D : Design N (Coord L)) (P : Matrix (Coord L) (Coord L) ℝ)
    (U : Matrix (Fin N) (Fin N) ℂ)

def coeff (j : Entry L) (n : ℕ) :=
  if h : n < N then (N:ℝ) * (P * D.C ⟨n,h⟩ * P) j.1 j.2 else 0

def whiten (w : Fin N → ℝ) := P * (fisher D w - reference D) * P

def size (Z : Matrix (Coord L) (Coord L) ℝ) := √(∑ j : Entry L, Z j.1 j.2 ^ 2)

theorem l2_bound (Z : Matrix (Coord L) (Coord L) ℝ) : ‖Z‖ ≤ size Z := by
  have hn : 0 ≤ size Z := sqrt_nonneg _
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hn fun x => ?_
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Coord L) Z (WithLp.toLp 2 x.ofLp)‖ ≤ size Z * ‖x‖
  rw [Matrix.toEuclideanCLM_toLp]
  have he : ‖WithLp.toLp 2 (Z *ᵥ x.ofLp)‖ ^ 2 ≤ (size Z * ‖x‖)^2 := by
    rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,size,
      sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)]
    conv_rhs => rw [Fintype.sum_prod_type, sum_mul]
    simp only [Real.norm_eq_abs,sq_abs]
    exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (Z i) x.ofLp
  exact le_of_sq_le_sq he (mul_nonneg hn (norm_nonneg _))

lemma expand (w : Fin N → ℝ) :
    whiten D P w = ∑ n, (w n - 1) • (P * D.C n * P) := by
  have h : fisher D w - reference D = ∑ n, (w n - 1) • D.C n := by
    ext i j
    simp only [reference,fisher,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,sub_mul,sum_sub_distrib]
  simp only [whiten,h,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

theorem whiten_entry (hN : 0 < N) (x : Word N A) (j : Entry L) :
    whiten D P (powers d.sym U x) j.1 j.2 =
      fluct d (transform U)ᴴ (coeff D P j) x := by
  rw [expand,fluct,conjTranspose_conjTranspose,Matrix.sum_apply,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply,smul_eq_mul,coeff,dite_eq_left i.isLt]
  change (powers d.sym U x i - 1) * (P * D.C i * P) j.1 j.2 =
    (powers d.sym U x i - 1) * (N * (P * D.C i * P) j.1 j.2) / N
  field_simp

theorem whiten_size (hN : 0 < N) (x : Word N A) :
    size (whiten D P (powers d.sym U x)) =
      frobenius d (transform U)ᴴ (coeff D P) x := by
  simp only [size,whiten_entry d D P U hN x,frobenius]

theorem similarity (H : Matrix (Coord L) (Coord L) ℝ)
    (hp : P * P = (reference D)⁻¹) (hi : P * H = 1)
    {K : ℝ} (hk : ‖P‖*‖H‖ ≤ K) (w : Fin N → ℝ) :
    ‖perturbation D w‖ ≤ K * size (whiten D P w) := by
  have eq : perturbation D w = P * whiten D P w * H := by
    simp only [perturbation,whiten,← hp,Matrix.mul_assoc,hi,mul_one]
  rw [eq]
  calc
    _ ≤ ‖P‖ * ‖whiten D P w‖ * ‖H‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖P‖ * ‖H‖ * ‖whiten D P w‖ := by ring
    _ ≤ _ := mul_le_mul hk (l2_bound _) (norm_nonneg _) ((by positivity : 0 ≤ ‖P‖*‖H‖).trans hk)

end
end OFDMISAC.Paper2.Ranging.Tail

#print axioms OFDMISAC.Paper2.Ranging.Tail.l2_bound
#print axioms OFDMISAC.Paper2.Ranging.Tail.whiten_entry
#print axioms OFDMISAC.Paper2.Ranging.Tail.whiten_size
#print axioms OFDMISAC.Paper2.Ranging.Tail.similarity
