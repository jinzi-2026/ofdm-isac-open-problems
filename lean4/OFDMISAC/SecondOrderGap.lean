import PowerFluctuations

/-! # Single-target second-order gap on the normalized grid

Here the noise-to-gain ratio is one. We start at the scalar fluctuation
expression f(mean J) * E[u^2 + v^2]. Its identification with the
matrix resolvent is a separate step.
-/

namespace OFDMISAC.Paper2.Ranging
open Finset Coupling
open OFDMISAC.Paper1 (IsUnitaryMatrix idftMatrix)
open OFDMISAC.Paper1.Moments (Standard kurtosis)
noncomputable section

variable {N : ℕ} {A : Type} [Fintype A] (d : Law A)
local notation "E" => OFDMISAC.Paper1.Moments.expect

def freqN (N i : ℕ) : ℝ := (i : ℝ) / N
def xN (N i : ℕ) := freqN N i - ((N : ℝ)-1)/(2*N)
def xSq (N i : ℕ) := xN N i ^2
def sigma2 (N : ℕ) : ℝ := ((N : ℝ)^2 - 1) / (12 * (N : ℝ)^2)

private lemma sum_div {I : Type} (s : Finset I) (g : I → ℝ) (a : ℝ) :
    (∑ i ∈ s, g i) / a = ∑ i ∈ s, g i / a := by simp only [div_eq_mul_inv,sum_mul]

lemma grid_stats (hN : 2 ≤ N) :
    (∑ i ∈ range N, xN N i) = 0 ∧
    (∑ i ∈ range N, xSq N i) = (N : ℝ) * sigma2 N := by
  have h1 (n : ℕ) : (∑ i ∈ range n, (i : ℝ)) = n * ((n : ℝ) - 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]
      push_cast
      ring
  have h2 (n : ℕ) : (∑ i ∈ range n, (i : ℝ)^2) = n * ((n : ℝ) - 1) * (2*n-1) / 6 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]
      push_cast
      ring
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  constructor
  · simp only [xN,freqN,sum_sub_distrib,← sum_div,h1,sum_const,card_range,nsmul_eq_mul]
    field_simp
    ring
  · let a := ((N : ℝ)-1)/(2*N)
    have he (i : ℕ) : xSq N i = (i : ℝ)^2 / (N : ℝ)^2 - (2*a/N) * i + a^2 := by
      unfold xSq xN freqN a
      ring
    simp only [he,sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,h1,h2,
      sum_const,card_range,nsmul_eq_mul,sigma2,a]
    field_simp
    ring

lemma sigma_pos (hN : 2 ≤ N) : 0 < sigma2 N := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact div_pos (by nlinarith) (by positivity)

lemma square_lipschitz (hN : 2 ≤ N) :
    GridLip N (freqN N) (xSq N) (((N : ℝ)-1)/N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  intro i hi j hj
  have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  have h : |xN N i + xN N j| ≤ ((N : ℝ)-1)/N := by
    unfold xN freqN
    rw [abs_le]
    constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  rw [xSq,xSq,← show (xN N i + xN N j)*(xN N i - xN N j) = xN N i^2 - xN N j^2 by ring,abs_mul]
  have he : xN N i - xN N j = freqN N i - freqN N j := sub_sub_sub_cancel_right _ _ _
  rw [he]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

lemma universal (hN : 2 ≤ N) {S T : ℝ} (hs : 0 ≤ S) (ht : 0 ≤ T)
    (h : T ≤ (((N : ℝ)-1)/N)^2*S) :
    36*S ≤ (S + T / sigma2 N) / (4 * sigma2 N^2) ∧
    (S + T / sigma2 N) / (4 * sigma2 N^2) ≤ 468*S := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hv := sigma_pos hN
  have vs : sigma2 N ≤ 1/12 := by
    unfold sigma2
    field_simp
    linarith
  have vu : sigma2 N + (((N : ℝ)-1)/N)^2 ≤ 1872 * sigma2 N^3 := by
    let y := (N : ℝ) - 2
    have hy : 0 ≤ y := sub_nonneg.mpr hn
    have e : (1872 * sigma2 N^3 - (sigma2 N + (((N : ℝ)-1)/N)^2)) * (12*(N : ℝ)^6) =
        24*y^5 + 190*y^4 + 560*y^3 + 759*y^2 + 476*y + 111 := by
      unfold y sigma2
      field_simp
      ring
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < 12*(N : ℝ)^6)
    rw [e]
    positivity
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have e : 144 * sigma2 N^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right e hs,div_nonneg ht hv.le]
  · rw [div_le_iff₀ (by positivity), ← le_sub_iff_add_le', div_le_iff₀ hv]
    linarith [mul_le_mul_of_nonneg_right vu hs]

def uFluc (U : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → A) :=
  fluctuation d U (xSq N) x / (N * sigma2 N)

def vFluc (U : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → A) :=
  fluctuation d U (xN N) x / (N * Real.sqrt (sigma2 N))

def scalarSecond (U : Matrix (Fin N) (Fin N) ℂ) :=
  E d (fun x => (uFluc d U x ^2 + vFluc d U x ^2) / (4 * Real.pi^2 * N * sigma2 N))

def reducedGap (U : Matrix (Fin N) (Fin N) ℂ) :=
  scalarSecond d U - scalarSecond d (idftMatrix N)

lemma scalar_split (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ) :
    scalarSecond d U =
      (E d (fun x => fluctuation d U (xSq N) x ^2) / ((N : ℝ)^2 * sigma2 N^2) +
       E d (fun x => fluctuation d U (xN N) x ^2) / ((N : ℝ)^2 * sigma2 N)) /
         (4 * Real.pi^2 * N * sigma2 N) := by
  simp only [scalarSecond,OFDMISAC.Paper1.Moments.expect,uFluc,vFluc,div_pow,mul_pow,
    Real.sq_sqrt (sigma_pos hN).le, ← mul_div_assoc, mul_add,← sum_div,sum_add_distrib]

theorem exact_gap (hd : Standard d) (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnitaryMatrix N U) :
    reducedGap d U = (2 - kurtosis d) / (4 * Real.pi^2 * (N : ℝ)^3 * sigma2 N^2) *
      (dispersion U (freqN N) + dispersion U (xSq N) / sigma2 N) := by
  have hb := weights_doubly_stochastic hN U hu
  have he : dispersion U (xN N) = dispersion U (freqN N) := by
    unfold dispersion sRmsDispersion
    refine sum_congr rfl fun i hi => ?_
    have hm : meanFreq N (weights U) (xN N) i =
        meanFreq N (weights U) (freqN N) i - ((N : ℝ)-1)/(2*N) := by
      simp only [meanFreq,xN,mul_sub,sum_sub_distrib,← sum_mul,hb.2.1 i (mem_range.mp hi),one_mul]
    rw [hm]
    simp only [xN,sub_sub_sub_cancel_right]
  have e1 := fluctuation_gap d hd hN U hu (xN N)
  rw [he] at e1
  have e2 := fluctuation_gap d hd hN U hu (xSq N)
  rw [reducedGap,scalar_split d hN,scalar_split d hN,eq_add_of_sub_eq e1,eq_add_of_sub_eq e2]
  ring

theorem two_sided (hd : Standard d) (hk : kurtosis d < 2) (hN : 2 ≤ N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) :
    36 / Real.pi^2 * (2 - kurtosis d) / (N : ℝ)^3 * dispersion U (freqN N) ≤ reducedGap d U ∧
    reducedGap d U ≤ 468 / Real.pi^2 * (2 - kurtosis d) / (N : ℝ)^3 * dispersion U (freqN N) := by
  have hb := weights_doubly_stochastic hN U hu
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨l,r⟩ := universal hN (nonneg hb (freqN N)) (nonneg hb (xSq N))
    (variance_contraction hb (square_lipschitz hN))
  have hc : 0 ≤ (2-kurtosis d)/(Real.pi^2*(N : ℝ)^3) :=
    div_nonneg (sub_nonneg.mpr hk.le) (by positivity)
  rw [exact_gap d hd hN U hu]
  unfold dispersion
  have lo := mul_le_mul_of_nonneg_left l hc
  have hi := mul_le_mul_of_nonneg_left r hc
  have hv := sigma_pos hN
  constructor
  · refine le_trans (le_of_eq ?_) (le_trans lo (le_of_eq ?_))
    all_goals field_simp
  · refine le_trans (le_of_eq ?_) (le_trans hi (le_of_eq ?_))
    all_goals field_simp

end
end OFDMISAC.Paper2.Ranging

#print axioms OFDMISAC.Paper2.Ranging.grid_stats
#print axioms OFDMISAC.Paper2.Ranging.exact_gap
#print axioms OFDMISAC.Paper2.Ranging.two_sided
