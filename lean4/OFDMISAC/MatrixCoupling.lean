import GridCoupling
import QuadraticForms

/-! # The matrix coupling estimates of Lemma F6_L1

The entries of B are squared moduli of Q. We separate the actual
off-diagonal terms from the diagonal of Q diag(c) Q^H and control
both with the same finite-grid estimate.
-/

namespace OFDMISAC.Paper2.Coupling
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1
open OFDMISAC.Paper1.Ambiguity (frob frob_rotation)
noncomputable section

variable {N : ℕ}

def prob (Q : Matrix (Fin N) (Fin N) ℂ) (i k : ℕ) := ‖matEntry N Q k i‖^2
def diagonalSample (N : ℕ) (c : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal fun i => (c i.val : ℂ)
def conjugated (Q : Matrix (Fin N) (Fin N) ℂ) (c : ℕ → ℝ) := Q * diagonalSample N c * Qᴴ
def offSq (T : Matrix (Fin N) (Fin N) ℂ) :=
  ∑ i, ∑ j, if i = j then (0 : ℝ) else ‖T i j‖^2

lemma ds (hN : 2 ≤ N) (Q : Matrix (Fin N) (Fin N) ℂ) (hq : IsUnitaryMatrix N Q) :
    IsDoublyStochastic N (prob Q) := by
  have h := L1_1_unitary_matrix_cp_free_bound N hN Q hq
  exact ⟨fun _ _ _ _ => sq_nonneg _, h.2.1, h.1⟩

lemma diag_conjugated (Q : Matrix (Fin N) (Fin N) ℂ) (c : ℕ → ℝ) (i : Fin N) :
    conjugated Q c i i = (meanFreq N (prob Q) c i.val : ℂ) := by
  rw [conjugated, Matrix.mul_apply, meanFreq, ← Fin.sum_univ_eq_sum_range, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [diagonalSample, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.ofReal_mul, prob, matEntry, i.isLt, k.isLt, ↓reduceDIte]
  rw [mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma diagSplit (T : Matrix (Fin N) (Fin N) ℂ) :
    frob T = offSq T + ∑ i, ‖T i i‖^2 := by
  rw [frob,offSq,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : ‖T i i‖^2 = ∑ j, if i = j then ‖T i j‖^2 else 0 := by simp
  rw [e,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

theorem offdiag_variance (hN : 2 ≤ N) (Q : Matrix (Fin N) (Fin N) ℂ)
    (hq : IsUnitaryMatrix N Q) (c : ℕ → ℝ) :
    offSq (conjugated Q c) = sRmsDispersion N (prob Q) c := by
  have he : frob (conjugated Q c) = ∑ i ∈ range N, c i^2 := by
    have hv : IsUnitaryMatrix N Qᴴ := by
      unfold IsUnitaryMatrix
      rw [conjTranspose_conjTranspose]
      exact ⟨hq.2,hq.1⟩
    have h := frob_rotation Qᴴ (diagonalSample N c) hv
    rw [conjTranspose_conjTranspose] at h
    rw [conjugated, h, ← Fin.sum_univ_eq_sum_range _ N]
    unfold frob
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · simp [diagonalSample, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro j _ hij
      simp [diagonalSample, diagonal_apply_ne _ hij.symm]
    · simp
  have ht := transport (ds hN Q hq) c (fun _ => 0)
  simp only [sub_zero] at ht
  rw [sum_comm] at ht
  have col (j : ℕ) (hj : j ∈ range N) :
      ∑ i ∈ range N, prob Q i j * c j^2 = c j^2 := by
    rw [← sum_mul, (ds hN Q hq).2.2 _ (mem_range.mp hj), one_mul]
  rw [sum_congr rfl col] at ht
  rw [diagSplit] at he
  simp only [diag_conjugated, Complex.norm_real, Real.norm_eq_abs, sq_abs] at he
  rw [Fin.sum_univ_eq_sum_range (fun i => meanFreq N (prob Q) c i ^ 2)] at he
  linarith

lemma distance (hN : 2 ≤ N) (Q : Matrix (Fin N) (Fin N) ℂ)
    (hq : IsUnitaryMatrix N Q) (c : ℕ → ℝ) :
    frob (conjugated Q c - diagonalSample N c) =
      sRmsDispersion N (prob Q) c + ∑ i ∈ range N, (meanFreq N (prob Q) c i - c i)^2 := by
  rw [diagSplit,← offdiag_variance hN Q hq, ← Fin.sum_univ_eq_sum_range _ N]
  congr 1
  · unfold offSq
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h]
    simp [diagonalSample,h]
  · refine sum_congr rfl fun i _ => ?_
    rw [Matrix.sub_apply, diag_conjugated, diagonalSample, diagonal_apply_eq,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Both diagonal and total squared errors satisfy the stronger coefficient
2 L^2. No bound on the second derivative is needed. -/
theorem F6_L1 (hN : 2 ≤ N) (Q : Matrix (Fin N) (Fin N) ℂ)
    (hq : IsUnitaryMatrix N Q) (f c : ℕ → ℝ) (L : ℝ)
    (hf : Increasing N f) (hm : Increasing N (meanFreq N (prob Q) f))
    (hc : GridLip N f c L) :
    let B := prob Q
    let S := sRmsDispersion N B f
    (∑ i ∈ range N, (meanFreq N B f i - f i)^2) ≤ S ∧
    offSq (conjugated Q c) = sRmsDispersion N B c ∧
    offSq (conjugated Q c) ≤ L^2*S ∧
    (∑ i ∈ range N, (meanFreq N B c i - c i)^2) ≤ 2*L^2*S ∧
    frob (conjugated Q c - diagonalSample N c) ≤ 2*L^2*S := by
  dsimp only
  have hb := ds hN Q hq
  have h := coupled_energy hb hf hm hc
  rw [offdiag_variance hN Q hq, distance hN Q hq]
  exact ⟨(L2_5_birkhoff_rearrangement_and_commutator N _ _ hb hf hm).2.1, rfl,
    variance_contraction hb hc, by linarith [nonneg hb c], h⟩

end
end OFDMISAC.Paper2.Coupling

#print axioms OFDMISAC.Paper2.Coupling.offdiag_variance
#print axioms OFDMISAC.Paper2.Coupling.distance
#print axioms OFDMISAC.Paper2.Coupling.F6_L1
