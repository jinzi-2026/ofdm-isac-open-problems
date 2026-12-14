import Paper1_CPFreeComplete

/-! # Testing the real equality clause in Theorem 2d_all_N

The polynomial uses signed products. Constant absolute values alone
allow cancellation. For the application to column magnitudes all inputs
are nonnegative.
-/

namespace OFDMISAC.Paper1
open Finset
noncomputable section

def signedExample (n : ℕ) : ℝ := if n = 2 then -1 else 1

theorem sign_cancellation :
    (∀ n < 3, |signedExample n| = 1) ∧ PNL 3 1 signedExample = 8 := by
  constructor
  · intro n _
    unfold signedExample
    split <;> norm_num
  · norm_num [PNL, PLag, dLag, signedExample, sum_range_succ, Nat.reduceSub]

/-- This value only needs the sum of the weights printed in the paper.
It is independent of how the individual stationary weights are specified. -/
theorem any_weights (d : ℕ → ℝ) (hd : (∑ m ∈ range 3, d m) =
    (2/3) * ∑ k ∈ Icc (1 : ℕ) 1, (3 - (k : ℝ))^2) :
    (∑ m ∈ range 3, d m * signedExample m^2) * (∑ n ∈ range 3, signedExample n^2) -
      2 * (∑ k ∈ Icc (1 : ℕ) 1, (∑ n ∈ Ico k 3, signedExample n * signedExample (n-k))^2) = 8 := by
  have e : Ico (1 : ℕ) 3 = {1,2} := by decide
  norm_num [sum_range_succ,signedExample,e] at hd ⊢
  linarith

theorem abs_only_false :
    ¬ (∀ N L : ℕ, 2 ≤ N → 1 ≤ L → L < N → ∀ x : ℕ → ℝ,
       PNL N L x = 0 ↔ ∀ i < N, ∀ j < N, |x i| = |x j|) := by
  intro h
  have e := (h 3 1 (by decide) (by decide) (by decide) signedExample).mpr
    (fun i hi j hj => (sign_cancellation.1 i hi).trans (sign_cancellation.1 j hj).symm)
  linarith [sign_cancellation.2]

variable {N L : ℕ}

theorem equal_power (hN : 2 ≤ N) (hL : 1 ≤ L) (hl : L < N) (x : ℕ → ℝ)
    (hz : PNL N L x = 0) : ∀ n < N, x n ^ 2 = x 0 ^ 2 := by
  have h := (prefix_all_zero N L hN hL hl x).2 hz
  have eq (n : ℕ) (hn : n < N) : x n ^ 2 = (∑ i ∈ range N, x i ^ 2) / (N : ℝ) := by
    have hp := h (n+1) hn
    have hp' := h n hn.le
    unfold prefP at hp hp'
    rw [sum_range_succ, hp', zero_add] at hp
    exact sub_eq_zero.mp hp
  exact fun n hn => (eq n hn).trans (eq 0 (by omega)).symm

private lemma flat_lag (hN : 2 ≤ N) (x : ℕ → ℝ)
    (hf : ∀ n < N, x n ^ 2 = x 0 ^ 2) (k : ℕ) (hk : 1 ≤ k) (hkN : k < N) :
    PLag N k x =
      2 * (((N-k : ℕ) : ℝ) * x 0 ^ 2)^2 - 2 * (∑ i ∈ range (N-k), x (i+k)*x i)^2 := by
  have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold PLag
  have h1 := sum_congr (show range N = range N from rfl) (fun i hi =>
    congrArg (dLag N k i * ·) (hf i (mem_range.mp hi)))
  rw [h1, ← sum_mul, sum_dLag_eq N k hN hk hkN,
    sum_congr rfl (fun i hi => hf i (mem_range.mp hi)), sum_const, card_range, nsmul_eq_mul,
    Nat.cast_sub hkN.le]
  field_simp

/-- Corrected real equality criterion. The common ratio can be +1 or -1. -/
theorem signed_equality (hN : 2 ≤ N) (hL : 1 ≤ L) (hl : L < N) (x : ℕ → ℝ) :
    PNL N L x = 0 ↔ ∃ q : ℝ, (q = 1 ∨ q = -1) ∧
      ∀ n < N, x n = x 0 * q^n := by
  constructor
  · intro hz
    have hf := equal_power hN hL hl x hz
    have hnn (k : ℕ) (hk : k ∈ Icc 1 L) : 0 ≤ PLag N k x := by
      obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
      rw [flat_lag hN x hf k hk1 (by omega)]
      have hsq : |∑ i ∈ range (N-k), x (i+k)*x i| ≤ ((N-k : ℕ) : ℝ) * x 0 ^ 2 := by
        apply (abs_sum_le_sum_abs _ _).trans
        have he (i : ℕ) (hi : i ∈ range (N-k)) : |x (i+k) * x i| = x 0 ^ 2 := by
          have h := mem_range.mp hi
          have e : |x (i+k)*x i| ^ 2 = (x 0 ^ 2)^2 := by
            rw [sq_abs,mul_pow,hf (i+k) (by omega),hf i (by omega),pow_two (x 0 ^ 2)]
          nlinarith [abs_nonneg (x (i+k)*x i),sq_nonneg (x 0)]
        rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]
      have he := pow_le_pow_left₀ (abs_nonneg _) hsq 2
      rw [sq_abs] at he
      linarith
    have h1 := (sum_eq_zero_iff_of_nonneg hnn).mp hz 1 (mem_Icc.mpr ⟨le_rfl,hL⟩)
    rw [flat_lag hN x hf 1 le_rfl (by omega)] at h1
    have ex : ∃ q : ℝ, (q = 1 ∨ q = -1) ∧
        (∑ i ∈ range (N-1), x (i+1)*x i) = q * (((N-1 : ℕ) : ℝ) * x 0 ^ 2) := by
      let z := ∑ i ∈ range (N-1), x (i+1)*x i
      let b := ((N-1 : ℕ) : ℝ) * x 0 ^ 2
      have e : (z-b)*(z+b) = 0 := by unfold z b; nlinarith
      rcases mul_eq_zero.mp e with h|h
      · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact sub_eq_zero.mp h⟩
      exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left h⟩
    obtain ⟨q,hq,he⟩ := ex
    have hq2 : q^2 = 1 := by rcases hq with rfl|rfl <;> norm_num
    have hz2 : ∑ i ∈ range (N-1), (x (i+1) - q * x i)^2 = 0 := by
      have hh (i : ℕ) (hi : i ∈ range (N-1)) :
          (x (i+1) - q * x i)^2 = 2*x 0 ^ 2 - 2*q*(x (i+1)*x i) := by
        have h := mem_range.mp hi
        rw [sub_sq, mul_pow, hq2, hf (i+1) (by omega), hf i (by omega)]
        ring
      rw [sum_congr rfl hh, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, he]
      nlinarith [congrArg (fun r : ℝ => r * ((N-1 : ℕ) : ℝ) * x 0 ^ 2) hq2]
    refine ⟨q,hq,fun n hn => ?_⟩
    induction n with
    | zero => simp
    | succ i ih =>
      have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x (j+1)-q*x j))).mp
        hz2 i (mem_range.mpr (by omega))
      rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hi),ih (by omega),pow_succ]
      ring
  · rintro ⟨q,hq,hx⟩
    have hq2 : q^2 = 1 := by rcases hq with rfl|rfl <;> norm_num
    have hf (i : ℕ) (hi : i < N) : x i ^ 2 = x 0 ^ 2 := by
      rw [hx i hi, mul_pow, ← pow_mul, mul_comm i, pow_mul, hq2, one_pow, mul_one]
    apply sum_eq_zero
    intro k hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    rw [flat_lag hN x hf k hk1 (by omega)]
    have ht (i : ℕ) (hi : i ∈ range (N-k)) : x (i+k)*x i = x 0 ^ 2 * q^k := by
      have h := mem_range.mp hi
      have hpow : (q^i)^2 = 1 := by rw [← pow_mul, mul_comm i, pow_mul, hq2, one_pow]
      rw [hx (i+k) (by omega), hx i (by omega), pow_add]
      calc
        _ = x 0 ^ 2 * q^k * (q^i)^2 := by ring
        _ = _ := by rw [hpow, mul_one]
    have hpow : (q^k)^2 = 1 := by rw [← pow_mul, mul_comm k, pow_mul, hq2, one_pow]
    rw [sum_congr rfl ht, sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
      mul_pow _ (q^k), hpow, mul_one, sub_self]

theorem nonnegative_equality (hN : 2 ≤ N) (hL : 1 ≤ L) (hl : L < N)
    (x : ℕ → ℝ) (hx : ∀ i < N, 0 ≤ x i) :
    PNL N L x = 0 ↔ ∀ n < N, x n = x 0 := by
  constructor
  · intro hz i hi
    nlinarith [equal_power hN hL hl x hz i hi, hx i hi, hx 0 (by omega)]
  intro h
  exact (signed_equality hN hL hl x).mpr ⟨1, Or.inl rfl, fun i hi => by simpa using h i hi⟩

end
end OFDMISAC.Paper1

#print axioms OFDMISAC.Paper1.sign_cancellation
#print axioms OFDMISAC.Paper1.any_weights
#print axioms OFDMISAC.Paper1.abs_only_false
#print axioms OFDMISAC.Paper1.signed_equality
#print axioms OFDMISAC.Paper1.nonnegative_equality
