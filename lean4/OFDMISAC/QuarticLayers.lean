import Hoeffding
import ExpectedEISL

/-! # Orthogonal layers for the two VISML objectives

The real and imaginary coordinates of each output give an expansion of
its fourth power into tensors supported on at most four symbols. Indices
are allowed to repeat. The matrix may be rectangular.
-/

namespace OFDMISAC.Paper3.Hoeffding
open Finset Matrix
open scoped Matrix
open OFDMISAC.Paper2.Ranging (Law)
open OFDMISAC.Paper1 OFDMISAC.Paper1.Fourier
noncomputable section

variable {A : Type} [Fintype A] {N M : ℕ} (d : Law A)
variable (V : Matrix (Fin M) (Fin N) ℂ)

def W (x : Fin N → A) := ∑ n, ‖∑ i, V n i * d.sym (x i)‖^4

private abbrev Pair (N : ℕ) := Bool × Fin N × Fin N

private def coordinate (n : Fin M) (b : Bool) (i : Fin N) (a : A) : ℝ :=
  if b then (V n i * d.sym a).re else (V n i * d.sym a).im

private def pairFactor (n : Fin M) (p : Pair N) (i : Fin N) (a : A) : ℝ :=
  (if i = p.2.1 then coordinate d V n p.1 i a else 1) *
    (if i = p.2.2 then coordinate d V n p.1 i a else 1)

private lemma power_two (n : Fin M) (x : Fin N → A) :
    ‖∑ i, V n i * d.sym (x i)‖^2 =
      ∑ p : Pair N, ∏ i, pairFactor d V n p i (x i) := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pairFactor, coordinate,
    prod_mul_distrib,prod_ite_eq',mem_univ,↓reduceIte,sum_mul_sum]
  simp

def quarticTensor (q : Fin M × Pair N × Pair N) (i : Fin N) (a : A) : ℝ :=
  pairFactor d V q.1 q.2.1 i a * pairFactor d V q.1 q.2.2 i a

theorem quartic_expansion : W d V = score (quarticTensor d V) := by
  funext x
  unfold score W
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  rw [show (4 : ℕ) = 2*2 by decide,pow_mul,power_two,sq,sum_mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [quarticTensor,prod_mul_distrib]

theorem order_four : fourthOrder (quarticTensor d V) := by
  rintro ⟨n,⟨b,i,j⟩,⟨c,k,l⟩⟩
  refine ⟨{i,j,k,l},?_,?_⟩
  · have ha := card_insert_le i {j,k,l}
    have hb := card_insert_le j {k,l}
    have hc := card_insert_le k {l}
    have hd := card_singleton l
    omega
  · intro m hm a
    simp at hm
    simp [quarticTensor,pairFactor,hm]

def Wlayer (r : ℕ) := layer d (quarticTensor d V) r

theorem four_layers :
    (∀ x, W d V x - Moments.expect d (W d V) = ∑ r ∈ Icc 1 4, Wlayer d V r x) ∧
    (∀ r > 0, Moments.expect d (Wlayer d V r) = 0) ∧
    (∀ r k, r ≠ k → Moments.expect d (fun x => Wlayer d V r x * Wlayer d V k x) = 0) ∧
    variance d (W d V) = ∑ r ∈ Icc 1 4, variance d (Wlayer d V r) := by
  rw [quartic_expansion]
  exact ⟨decomposition d _ (order_four d V), layer_centered d _,
    fun _ _ h => layers_orthogonal d _ h, variance_layers d _ (order_four d V)⟩

theorem W_mean (hd : Moments.Standard d) :
    Moments.expect d (W d V) = 2 * (∑ n, (∑ i, ‖V n i‖^2)^2) +
      (Moments.kurtosis d - 2) * ∑ n, ∑ i, ‖V n i‖^4 := by
  unfold W
  rw [avg_sum d univ (fun n x => ‖∑ i, V n i * d.sym (x i)‖^4)]
  simp_rw [Moments.fourth_moment d hd, sum_add_distrib, ← mul_sum]

theorem periodic_mean (hd : Moments.Standard d) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnitaryMatrix N U) :
    Moments.expect d (W d U) = 2 * (N : ℝ) +
      (Moments.kurtosis d - 2) * ∑ n, ∑ i, ‖U n i‖^4 := by
  have he (n : Fin N) : ∑ i, ‖U n i‖^2 = 1 := by
    have h := congrArg (fun B : Matrix (Fin N) (Fin N) ℂ => (B n n).re) hu.2
    simp only [Matrix.mul_apply,Complex.re_sum, Matrix.conjTranspose_apply,
      Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
      Matrix.one_apply_eq, Complex.one_re] at h
    exact h
  rw [W_mean d U hd]
  simp [he]

def WA (U : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → A) :=
  ‖aperiodicACF N (Signal.signal d U x) 0‖^2 +
    ∑ t ∈ Icc 1 (N-1), 2 * ‖aperiodicACF N (Signal.signal d U x) t‖^2

theorem aperiodic_parseval (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ) :
    WA d U = fun x => 2 * (N : ℝ) * W d (truncated N * U) x := by
  funext x
  have hs (k : Fin (2*N)) : transform N (Signal.signal d U x) k =
      ∑ j, (truncated N * U) k j * d.sym (x j) := by
    let y := fun j => d.sym (x j)
    change _ = ((truncated N * U) *ᵥ y) k
    rw [← Matrix.mulVec_mulVec]
    unfold transform
    refine sum_congr rfl fun n _ => congrArg _ ?_
    change Signal.signal d U x n.val = (U *ᵥ y) n
    simp [Signal.signal,matEntry,Matrix.mulVec,dotProduct,y]
  have e := column_fourth_eq hN (Signal.signal d U x)
  simp_rw [hs] at e
  unfold W WA
  rw [e, ← mul_assoc, mul_one_div_cancel (by positivity : 2 * (N : ℝ) ≠ 0),one_mul]

lemma variance_scale (c : ℝ) (f : (Fin N → A) → ℝ) :
    variance d (fun x => c * f x) = c^2 * variance d f := by
  have e : Moments.expect d (fun x => c * f x) = c * Moments.expect d f := by
    rw [Moments.expect,Moments.expect,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold variance
  rw [e]
  simp only [← mul_sub, mul_pow]
  simp only [Moments.expect]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem aperiodic_visml (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ) :
    variance d (WA d U) =
      (2 * (N : ℝ))^2 * ∑ r ∈ Icc 1 4, variance d (Wlayer d (truncated N * U) r) := by
  rw [aperiodic_parseval d hN U,variance_scale,(four_layers d (truncated N * U)).2.2.2]

theorem periodic_visml (U : Matrix (Fin N) (Fin N) ℂ) :
    (N : ℝ)^2 * variance d (W d ((idftMatrix N)ᴴ * U)) =
      (N : ℝ)^2 * ∑ r ∈ Icc 1 4, variance d (Wlayer d ((idftMatrix N)ᴴ * U) r) := by
  rw [(four_layers d ((idftMatrix N)ᴴ * U)).2.2.2]

end
end OFDMISAC.Paper3.Hoeffding

#print axioms OFDMISAC.Paper3.Hoeffding.four_layers
#print axioms OFDMISAC.Paper3.Hoeffding.periodic_mean
#print axioms OFDMISAC.Paper3.Hoeffding.periodic_visml
#print axioms OFDMISAC.Paper3.Hoeffding.aperiodic_visml
