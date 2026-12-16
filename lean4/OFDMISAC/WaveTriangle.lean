import GuardFold
import Mathlib.Tactic.LinearCombination

/-! The square of a finite geometric sum on the twice-padded grid.
At index k the weight counts ordered pairs with sum k. The very last
entry is zero. The calculation uses finite differences only. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 OFDMISAC.Paper1.Guard OFDMISAC.Paper1.Ambiguity
open OFDMISAC.Paper1.Fourier (truncated)
noncomputable section
variable {N M : ℕ}

def triangle (N k : ℕ) : ℂ :=
  if k < N then (k:ℂ)+1 else 2*(N:ℂ)-1-k

theorem halves (N : ℕ) (f : ℕ → ℂ) :
    ∑ k ∈ range (2*N), triangle N k * f k =
      (∑ i ∈ range N, ((i:ℂ)+1)*f i) +
      ∑ i ∈ range N, ((N:ℂ)-1-i)*f (N+i) := by
  rw [two_mul,sum_range_add]
  congr 1
  · refine sum_congr rfl fun i h => ?_
    simp [triangle,mem_range.mp h]
  · refine sum_congr rfl fun i _ => ?_
    simp only [triangle,show ¬ N+i < N by omega,↓reduceIte,Nat.cast_add]
    ring

lemma tail_step (N : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ range (N+1), (↑(N+1 : ℕ)-1-i : ℂ) * f (N+1+i)) -
    (∑ i ∈ range N, ((N:ℂ)-1-i)*f (N+i)) =
      2 * (∑ i ∈ range N, f (N+i)) + f (N+N) - (N+1)*f N := by
  let g (j : ℕ) := ((N:ℂ)+1-j)*f (N+j)
  have hs := sum_range_sub g N
  have e : g N - g 0 = f (N+N) - (N+1)*f N := by simp [g]
  rw [sum_range_succ,Nat.cast_add,Nat.cast_one,show (N:ℂ)+1-1-N = 0 by ring,zero_mul,
    add_zero,add_sub_assoc (2 * _),← e,← hs,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [g,Nat.cast_add,Nat.cast_one,show N+1+i = N+(i+1) by omega]
  ring

theorem triangle_sum (N : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ range N, ∑ j ∈ range N, f (i+j)) =
      ∑ k ∈ range (2*N), triangle N k * f k := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [halves] at ih ⊢
    rw [sum_range_succ]
    simp_rw [sum_range_succ (f := fun j => f (_+j))]
    rw [sum_add_distrib,ih,sum_range_succ (f := fun i => ((i:ℂ)+1)*f i)]
    have e : (∑ i ∈ range n, f (i+n)) = ∑ i ∈ range n, f (n+i) :=
      sum_congr rfl fun i _ => by rw [add_comm i n]
    rw [e]
    linear_combination -(tail_step n f)

theorem square_geometric (N : ℕ) (x : ℂ) :
    (∑ i ∈ range N, x^i)^2 = ∑ k ∈ range (2*N), triangle N k * x^k := by
  rw [sq,sum_mul_sum,← triangle_sum N (fun k => x^k)]
  simp only [pow_add]

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.halves
#print axioms OFDMISAC.Paper3.Wave.triangle_sum
#print axioms OFDMISAC.Paper3.Wave.square_geometric
