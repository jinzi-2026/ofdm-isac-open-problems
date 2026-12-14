import SignedPrefix

/-! # The single-vector polynomial in the CP-free manuscript

Summing the stationary weights at each frequency gives the printed
diagonal weight. This identifies the polynomial with the full prefix
and transfers its exact zero set to the manuscript's indexing.
-/
namespace OFDMISAC.Paper1.Quartic
open Finset
noncomputable section

def weight (N m : ℕ) : ℝ :=
  ((N : ℝ)^2 + 3*N - 1 + 6*m*((N:ℝ) - 1 - m)) / (3*N)

def polynomial (N : ℕ) (x : ℕ → ℝ) :=
  (∑ m ∈ range N, weight N m * x m^2) * (∑ n ∈ range N, x n^2) -
    ((∑ n ∈ range N, x n^2)^2 +
      2 * ∑ k ∈ Icc 1 (N-1), (∑ n ∈ Ico k N, x n * x (n-k))^2)

private lemma triangle (N r : ℕ) :
    ∑ k ∈ Icc 1 r, (2*((N:ℝ)-k)/N) = r*(2*(N:ℝ)-r-1)/N := by
  have e : Icc 1 r = Ico 1 (r+1) := by
    ext k
    simp only [mem_Icc,mem_Ico]
    omega
  rw [e,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  clear e
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem weight_sum {N : ℕ} (hN : 2 ≤ N) (m : ℕ) (hm : m < N) :
    1 + ∑ k ∈ Icc 1 (N-1), dLag N k m = weight N m := by
  let t (k : ℕ) := 2*((N:ℝ)-k)/N
  have h (k : ℕ) (hk : k ∈ Icc 1 (N-1)) :
      dLag N k m = ((if k ≤ m then t k else 0) +
        (if k ≤ N-1-m then t k else 0)) - 2*((N:ℝ)-k)^2/(N:ℝ)^2 := by
    have he : m ≤ N-1-k ↔ k ≤ N-1-m := by
      rw [mem_Icc] at hk
      omega
    simp [dLag,he,mul_add,t]
  have e (r : ℕ) (hr : r < N) :
      (∑ k ∈ Icc 1 (N-1), if k ≤ r then t k else 0) = r*(2*(N:ℝ)-r-1)/N := by
    rw [← sum_filter,show (Icc 1 (N-1)).filter (fun k => k ≤ r) = Icc 1 r by
      ext k
      simp only [mem_filter,mem_Icc]
      omega]
    exact triangle N r
  have hn : (N:ℝ) ≠ 0 := by positivity
  rw [sum_congr rfl h,sum_sub_distrib,sum_add_distrib,e m hm,e _ (by omega),
    show (∑ k ∈ Icc 1 (N-1), 2*((N:ℝ)-k)^2/(N:ℝ)^2) =
      2 * ((N:ℝ)*(N-1)*(2*N-1)/6) / (N:ℝ)^2 by
        simp only [div_eq_mul_inv, ← sum_mul,← mul_sum,sum_sub_sq_Icc N hN],
    weight,Nat.cast_sub (by omega : m ≤ N-1),
    Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  field_simp
  ring

theorem polynomial_eq {N : ℕ} (hN : 2 ≤ N) (x : ℕ → ℝ) :
    polynomial N x = PNL N (N-1) x := by
  have a (k : ℕ) : (∑ n ∈ Ico k N, x n * x (n-k)) =
      ∑ s ∈ range (N-k), x (s+k)*x s := by
    rw [sum_Ico_eq_sum_range]
    simp [Nat.add_comm k]
  have e : (∑ m ∈ range N, weight N m * x m^2) =
      (∑ n ∈ range N, x n^2) +
        ∑ k ∈ Icc 1 (N-1), ∑ m ∈ range N, dLag N k m * x m^2 := by
    rw [sum_comm (s:=Icc 1 (N-1)),← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    rw [← weight_sum hN m (mem_range.mp hm),add_mul,one_mul,sum_mul]
  unfold polynomial PNL PLag
  simp_rw [a]
  rw [e,sum_sub_distrib,← sum_mul,← mul_sum]
  ring

theorem nonnegative {N : ℕ} (hN : 2 ≤ N) (x : ℕ → ℝ) :
    0 ≤ polynomial N x := by
  rw [polynomial_eq hN]
  exact P_NL_nonneg N (N-1) hN (by omega) (by omega) x

theorem equality {N : ℕ} (hN : 2 ≤ N) (x : ℕ → ℝ) :
    polynomial N x = 0 ↔ ∃ q : ℝ, (q = 1 ∨ q = -1) ∧
      ∀ n < N, x n = x 0 * q^n := by
  rw [polynomial_eq hN]
  exact signed_equality hN (by omega) (by omega) x

end
end OFDMISAC.Paper1.Quartic

#print axioms OFDMISAC.Paper1.Quartic.weight_sum
#print axioms OFDMISAC.Paper1.Quartic.polynomial_eq
#print axioms OFDMISAC.Paper1.Quartic.nonnegative
#print axioms OFDMISAC.Paper1.Quartic.equality
