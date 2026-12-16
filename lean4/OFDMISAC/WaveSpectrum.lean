import WavePairs
import WaveTriangle

/-! # The coefficient Q at the IDFT as a finite weighted sum
Squaring a transform column produces a triangle on a length 2N grid.
The bilinear Parseval identity keeps the complex phase. -/
namespace OFDMISAC.Paper3.Wave
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1 OFDMISAC.Paper1.Guard OFDMISAC.Paper1.Ambiguity
open OFDMISAC.Paper1.Fourier (truncated)
noncomputable section
variable {N M : ℕ}

def root (i : Fin N) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * i.val / N)

def grid (i : Fin N) (k : Fin (2*N)) := triangle N k.val * root i ^ k.val

def ofdm (N : ℕ) := truncated N * idftMatrix N

lemma char_pow (m : Fin M) (k : ℕ) : character m 1 ^ k = character m k := by
  rw [character,character,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma idft_entry (k i : Fin N) :
    idftMatrix N k i = scale N * root i ^ k.val := by
  unfold idftMatrix scale root
  rw [← Complex.exp_nat_mul]
  congr 2
  ring

lemma transform_column (m : Fin (2*N)) (i : Fin N) :
    ofdm N m i = scale (2*N) * scale N *
      ∑ k ∈ range N, (character m 1 * root i)^k := by
  rw [ofdm,Matrix.mul_apply,← Fin.sum_univ_eq_sum_range,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [truncated,entry,Fin.val_castLE,idft_entry,mul_pow,char_pow]
  ring

theorem transform_square (m : Fin (2*N)) (i : Fin N) :
    ofdm N m i ^ 2 =
      scale (2*N) * scale N ^ 2 * (((idftMatrix (2*N))ᴴ *ᵥ grid i) m) := by
  rw [transform_column,mul_pow,square_geometric,← Fin.sum_univ_eq_sum_range]
  simp only [Matrix.mulVec,dotProduct,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [entry,grid,mul_pow (character m 1),char_pow]
  ring

lemma parseval (hm : 0 < M) (x y : Fin M → ℂ) :
    (∑ m, ((idftMatrix M)ᴴ *ᵥ x) m * conj (((idftMatrix M)ᴴ *ᵥ y) m)) =
      ∑ k, x k * conj (y k) := by
  have h (x y : Fin M → ℂ) : (∑ i, x i * conj (y i)) = star y ⬝ᵥ x := by
    simp only [dotProduct,Pi.star_apply,Complex.star_def,mul_comm]
  rw [h,h,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    conjTranspose_conjTranspose,(L1_2_idft_is_unitary M hm).2,one_mulVec]

def series (N : ℕ) (z : ℂ) := ∑ k ∈ range (2*N), triangle N k ^ 2 * z^k

lemma scale_pair (h : 0 < N) : scale N * conj (scale N) = 1 / (N:ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,scale_sq h]
  push_cast
  rfl

theorem q_series (h : 0 < N) (i j : Fin N) :
    Q (ofdm N) i j = series N (root i * conj (root j)) / (N:ℂ)^2 := by
  let c := scale (2*N) * scale N ^ 2
  have e (m : Fin (2*N)) : ofdm N m i ^ 2 * conj (ofdm N m j) ^ 2 =
      (c * conj c) * (((idftMatrix (2*N))ᴴ *ᵥ grid i) m *
        conj (((idftMatrix (2*N))ᴴ *ᵥ grid j) m)) := by
    rw [← map_pow,transform_square,transform_square,map_mul]
    unfold c
    ring
  have hm : 0 < 2*N := by omega
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have sc : (↑(2*N : ℕ) : ℂ) * (c * conj c) = 1/(N:ℂ)^2 := by
    unfold c
    rw [map_mul,map_pow,mul_mul_mul_comm (scale _) (scale _ ^ 2),← mul_pow,
      scale_pair hm,scale_pair h]
    push_cast
    field_simp
  rw [Q]
  simp_rw [e,← mul_sum]
  rw [parseval hm,← mul_assoc,sc,series,← Fin.sum_univ_eq_sum_range,
    one_div,div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have ht : conj (triangle N k.val) = triangle N k.val := by
    unfold triangle
    split <;> simp [map_ofNat]
  rw [grid,grid,map_mul,ht,map_pow,mul_pow]
  ring

end
end OFDMISAC.Paper3.Wave

#print axioms OFDMISAC.Paper3.Wave.transform_square
#print axioms OFDMISAC.Paper3.Wave.parseval
#print axioms OFDMISAC.Paper3.Wave.q_series
