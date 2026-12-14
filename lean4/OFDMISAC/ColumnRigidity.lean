import FourierBridge

/-! # Rigidity of the sharp autocorrelation bound

The even and odd square terms control every centered prefix of the
column powers. Equality therefore forces constant magnitude. Equality
in the first lag then forces a common phase increment within each column.
-/

namespace OFDMISAC.Paper1.Fourier
open Finset Matrix
open scoped Matrix ComplexConjugate
noncomputable section

variable {N : ℕ}

private lemma tight {ι : Type} {s : Finset ι} {a b : ι → ℝ}
    (h : ∀ i ∈ s, a i ≤ b i) (e : ∑ i ∈ s, a i = ∑ i ∈ s, b i) :
    ∀ i ∈ s, a i = b i := by
  have ht := (sum_eq_zero_iff_of_nonneg (fun i hi => sub_nonneg.mpr (h i hi))).mp
    (by rw [sum_sub_distrib, e, sub_self])
  exact fun i hi => (sub_eq_zero.mp (ht i hi)).symm

private def lagSum (N L : ℕ) (u : ℕ → ℂ) :=
  ∑ k ∈ Icc 1 L, 2 * ‖aperiodicACF N u k‖ ^ 2

private def weightedPower (N L : ℕ) (u : ℕ → ℂ) :=
  ∑ k ∈ Icc 1 L, ∑ m ∈ range N, dLag N k m * ‖u m‖ ^ 2

private lemma column_bound {L : ℕ} (hN : 2 ≤ N) (hL1 : 1 ≤ L) (hL : L < N) (u : ℕ → ℂ)
    (hcol : ∑ n ∈ range N, ‖u n‖ ^ 2 = 1) :
    lagSum N L u ≤ weightedPower N L u ∧ (lagSum N L u = weightedPower N L u →
    (∀ n < N, ‖u n‖ ^ 2 = 1 / (N : ℝ)) ∧
    ‖aperiodicACF N u 1‖ = ∑ s ∈ range (N-1), ‖u (s+1)‖ * ‖u s‖) := by
  let g := fun t => ∑ s ∈ range (N-t), ‖u (s+t)‖ * ‖u s‖
  have hle (t : ℕ) (_ : t ∈ Icc 1 L) :
      2 * ‖aperiodicACF N u t‖ ^ 2 ≤ 2 * g t ^ 2 := by
    have ht : ‖aperiodicACF N u t‖ ≤ g t := norm_aperiodicACF_le N u t
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) (by norm_num)
  obtain ⟨hp,hr⟩ := prefix_all_zero N L hN hL1 hL (fun m => ‖u m‖)
  have e : PNL N L (fun m => ‖u m‖) =
      weightedPower N L u - ∑ t ∈ Icc 1 L, 2 * g t ^ 2 := by
    simp only [PNL, PLag, hcol, mul_one, sum_sub_distrib, weightedPower, g]
  have he : lagSum N L u ≤ ∑ t ∈ Icc 1 L, 2 * g t ^ 2 := sum_le_sum hle
  refine ⟨by linarith, fun hz => ?_⟩
  have pre := hr (by linarith)
  constructor
  · intro n hn
    have h1 := pre (n+1) hn
    have h2 := pre n hn.le
    unfold prefP at h1 h2
    rw [sum_range_succ, h2, zero_add, hcol] at h1
    exact sub_eq_zero.mp h1
  · have eq : lagSum N L u = ∑ t ∈ Icc 1 L, 2 * g t ^ 2 := by linarith
    have ht := tight hle eq 1 (mem_Icc.mpr (by omega))
    change ‖aperiodicACF N u 1‖ = g 1
    nlinarith [norm_nonneg (aperiodicACF N u 1),
      show 0 ≤ g 1 from sum_nonneg fun _ _ => by positivity]

theorem prefix_column_rigidity {L : ℕ} (hN : 2 ≤ N) (hL1 : 1 ≤ L) (hL : L < N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnitaryMatrix N U)
    (heq : ∑ i ∈ range N, ∑ t ∈ Icc 1 L, 2 * ‖aperiodicACF N (matEntry N U i) t‖^2 =
      (2 / (N : ℝ)) * ∑ t ∈ Icc 1 L, ((N : ℝ) - (t : ℝ))^2)
    (j : ℕ) (hj : j < N) :
    let u := matEntry N U j
    (∀ n < N, ‖u n‖ ^ 2 = 1 / (N : ℝ)) ∧
    ‖aperiodicACF N u 1‖ = ∑ s ∈ range (N-1), ‖u (s+1)‖ * ‖u s‖ := by
  let A := matEntry N U
  obtain ⟨hc,hr,_⟩ := L1_1_unitary_matrix_cp_free_bound N hN U hU
  have bsum : ∑ i ∈ range N, weightedPower N L (A i) =
      (2 / (N : ℝ)) * ∑ t ∈ Icc 1 L, ((N : ℝ) - (t : ℝ)) ^ 2 := by
    unfold weightedPower
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    rw [sum_comm]
    calc
      _ = ∑ m ∈ range N, dLag N k m := by
        refine sum_congr rfl fun m hm => ?_
        rw [← mul_sum, show ∑ i ∈ range N, ‖A i m‖ ^ 2 = 1 from hr m (mem_range.mp hm), mul_one]
      _ = _ := by rw [sum_dLag_eq N k hN hk1 (by omega)]; ring
  have es : ∑ i ∈ range N, lagSum N L (A i) = ∑ i ∈ range N, weightedPower N L (A i) :=
    heq.trans bsum.symm
  apply (column_bound hN hL1 hL (A j) (hc j hj)).2
  exact tight (fun i hi => (column_bound hN hL1 hL (A i) (hc i (mem_range.mp hi))).1)
    es j (mem_range.mpr hj)

theorem column_rigidity (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnitaryMatrix N U)
    (heq : fourth N U = (2 * (N : ℝ)^2 + 1) / (6 * (N : ℝ)))
    (j : ℕ) (hj : j < N) :
    let u := matEntry N U j
    (∀ n < N, ‖u n‖ ^ 2 = 1 / (N : ℝ)) ∧
    ‖aperiodicACF N u 1‖ = ∑ s ∈ range (N-1), ‖u (s+1)‖ * ‖u s‖ := by
  let A := matEntry N U
  obtain ⟨hc,_,_⟩ := L1_1_unitary_matrix_cp_free_bound N hN U hU
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have z (i : ℕ) (hi : i ∈ range N) : ‖aperiodicACF N (A i) 0‖ ^ 2 = 1 := by
    have h : aperiodicACF N (A i) 0 = 1 := by
      simp only [aperiodicACF, Nat.sub_zero, add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_sum, A, hc i (mem_range.mp hi), Complex.ofReal_one]
    simp [h]
  apply prefix_column_rigidity (L := N-1) hN (by omega) (by omega) U hU _ j hj
  change ∑ i ∈ range N, lagSum N (N-1) (A i) = _
  rw [fourth_eq_cpFreeL4Mat N (by omega), cpFreeL4Mat, sum_add_distrib] at heq
  change (1 / (2 * (N : ℝ))) * ((∑ i ∈ range N, ‖aperiodicACF N (A i) 0‖ ^ 2) +
    ∑ i ∈ range N, lagSum N (N-1) (A i)) = _ at heq
  rw [sum_congr rfl z, sum_const, card_range, nsmul_eq_mul] at heq
  rw [sum_sub_sq_Icc N hN]
  field_simp at heq ⊢
  linarith

private lemma aligned (m : ℕ) (z : ℕ → ℂ)
    (h : ‖∑ k ∈ range m, z k‖ = ∑ k ∈ range m, ‖z k‖) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ k < m, z k = (‖z k‖ : ℂ) * q := by
  let w := ∑ k ∈ range m, z k
  let q := Complex.exp ((w.arg : ℂ) * Complex.I)
  have hq : ‖q‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h1 : q * conj q = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hq]; norm_num
  have eq : ∑ k ∈ range m, (z k * conj q).re = ∑ k ∈ range m, ‖z k‖ := by
    rw [← Complex.re_sum, ← sum_mul, ← h]
    change (w * conj q).re = ‖w‖
    have e : (‖w‖ : ℂ) * q = w := Complex.norm_mul_exp_arg_mul_I _
    exact congrArg Complex.re (show w * conj q = (‖w‖ : ℂ) by
      calc
        _ = (‖w‖ : ℂ) * q * conj q := congrArg (· * conj q) e.symm
        _ = _ := by rw [mul_assoc, h1, mul_one])
  refine ⟨q, hq, fun k hk => ?_⟩
  have hn (j : ℕ) : ‖z j * conj q‖ = ‖z j‖ := by rw [norm_mul, Complex.norm_conj, hq, mul_one]
  have ht := tight (fun j _ => (Complex.re_le_norm (z j * conj q)).trans_eq (hn j)) eq k
    (mem_range.mpr hk)
  have hz : z k * conj q = (‖z k‖ : ℂ) := by
    apply Complex.ext
    · exact ht
    · have hh := Complex.normSq_eq_norm_sq (z k * conj q)
      rw [Complex.normSq_apply, hn, ht] at hh
      rw [Complex.ofReal_im]
      nlinarith
  rw [← hz, mul_assoc, mul_comm (conj q), h1, mul_one]

theorem geometric_of_rigidity (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (j : Fin N) (hrig :
      let u := matEntry N U j.val
      (∀ n < N, ‖u n‖ ^ 2 = 1 / (N : ℝ)) ∧
      ‖aperiodicACF N u 1‖ = ∑ s ∈ range (N-1), ‖u (s+1)‖ * ‖u s‖) :
    ∃ a q : ℂ, ‖a‖ = 1 / Real.sqrt N ∧ ‖q‖ = 1 ∧ ∀ i : Fin N, U i j = a * q ^ i.val := by
  let u := matEntry N U j.val
  obtain ⟨hflat,htri⟩ := hrig
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let c : ℝ := 1 / Real.sqrt N
  have hnorm (n : ℕ) (h : n < N) : ‖u n‖ = c := by
    have e : c ^ 2 = 1 / (N : ℝ) := by unfold c; rw [div_pow, one_pow, Real.sq_sqrt hn.le]
    have hu : ‖u n‖ ^ 2 = 1 / (N : ℝ) := hflat n h
    nlinarith [show 0 < c by unfold c; positivity, norm_nonneg (u n)]
  let z := fun n => u (n+1) * conj (u n)
  have hz : ‖∑ n ∈ range (N-1), z n‖ = ∑ n ∈ range (N-1), ‖z n‖ := by
    simpa only [z, norm_mul, Complex.norm_conj] using
      (show ‖∑ n ∈ range (N-1), z n‖ = ∑ n ∈ range (N-1), ‖u (n+1)‖ * ‖u n‖ from htri)
  obtain ⟨q,hq,hzq⟩ := aligned _ _ hz
  have recu (n : ℕ) (h : n+1 < N) : u (n+1) = u n * q := by
    have e := hzq n (by omega)
    have ne : conj (u n) ≠ 0 := by
      have : 0 < ‖u n‖ := by
        rw [hnorm _ (by omega)]
        unfold c
        positivity
      exact norm_pos_iff.mp (by rw [Complex.norm_conj]; exact this)
    apply mul_right_cancel₀ ne
    unfold z at e
    rw [e, norm_mul, Complex.norm_conj, hnorm _ h, ← hnorm n (by omega)]
    rw [mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_two]
  have geom (i : ℕ) (hi : i < N) : u i = u 0 * q ^ i := by
    induction i with
    | zero => simp
    | succ i ih => rw [recu i hi, ih (by omega), pow_succ, mul_assoc]
  refine ⟨u 0, q, hnorm 0 (by omega), hq, fun i => ?_⟩
  simpa only [u, matEntry, i.isLt, j.isLt, ↓reduceDIte] using geom i.val i.isLt

/-- All columns of an extremizer have unit-modulus geometric increments. -/
theorem geometric_columns (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnitaryMatrix N U)
    (heq : fourth N U = (2 * (N : ℝ)^2 + 1) / (6 * (N : ℝ))) (j : Fin N) :
    ∃ a q : ℂ, ‖a‖ = 1 / Real.sqrt N ∧ ‖q‖ = 1 ∧ ∀ i : Fin N, U i j = a * q ^ i.val := by
  exact geometric_of_rigidity hN U j (column_rigidity hN U hU heq j.val j.isLt)

end
end OFDMISAC.Paper1.Fourier

#print axioms OFDMISAC.Paper1.prefix_rigidity
#print axioms OFDMISAC.Paper1.Fourier.column_rigidity
#print axioms OFDMISAC.Paper1.Fourier.geometric_columns

#print axioms OFDMISAC.Paper1.Fourier.prefix_column_rigidity
