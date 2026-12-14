import CyclicGuard

/-! # An all-dimension upper bound for guard one

For a centered unit column the diagonal energy of the matrix
R_ij = (N-1) z_i conj(z_j) + p_i + p_j - 1/N, with p_i = |z_i|^2,
cannot exceed its total energy. The cross terms in the latter vanish.
This gives the bound directly, with no enumeration over N.
-/
namespace OFDMISAC.Paper1.Guard
open Finset Matrix
open scoped Matrix ComplexConjugate
open OFDMISAC.Paper1.Ambiguity
noncomputable section
variable {N M : ℕ}

private def residual (n : ℝ) (z w : ℂ) :=
  (n - 1 : ℂ) * (z * conj w) + ((‖z‖^2 + ‖w‖^2 - 1/n : ℝ) : ℂ)

private lemma expand_res (n : ℝ) (z w : ℂ) :
    ‖residual n z w‖^2 =
    (n-1)^2 * (‖z‖^2 * ‖w‖^2) +
    (2*(n-1)) * ((‖z‖^2 - 1/n) * (z*conj w).re + ‖w‖^2 * (w*conj z).re) +
    ((‖z‖^2 - 1/n)^2 + 2*(‖z‖^2 - 1/n)*‖w‖^2 + (‖w‖^2)^2) := by
  have he : (w*conj z).re = (z*conj w).re := by simp [Complex.mul_re]; ring
  have hh : ‖z * conj w‖^2 = ‖z‖^2 * ‖w‖^2 := by rw [norm_mul,Complex.norm_conj,mul_pow]
  rw [he,← hh,residual,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq (z*conj w)]
  generalize z * conj w = a
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

theorem centered_bound (hN : 2 ≤ N) (z : Fin (N+1) → ℂ)
    (hc : ∑ i, z i = 0) (hp : ∑ i, ‖z i‖^2 = 1) :
    ∑ i, ‖z i‖^4 ≤ ((N : ℝ)^2 - N + 1) / (N * ((N : ℝ)+1)) := by
  let n := (N : ℝ)
  let p := fun i => ‖z i‖^2
  let S := ∑ i, p i ^ 2
  have hn : 2 ≤ n := by unfold n; exact_mod_cast hN
  have hs : ∑ i, p i = 1 := hp
  have hcard : (Fintype.card (Fin (N+1)) : ℝ) = n+1 := by simp [n]
  have h0 (i : Fin (N+1)) : ∑ j, (z i * conj (z j)).re = 0 := by
    rw [← Complex.re_sum, ← mul_sum, ← map_sum,hc]
    simp
  have hcross : ∑ i, ∑ j, (2*(n-1)) *
      ((p i - 1/n) * (z i * conj (z j)).re + p j * (z j * conj (z i)).re) = 0 := by
    simp only [← mul_sum,sum_add_distrib]
    rw [sum_comm (f := fun i j => p j * (z j * conj (z i)).re)]
    simp only [← mul_sum,h0,mul_zero,sum_const_zero,add_zero]
  have hshift : ∑ i, (p i - 1/n)^2 = S - 2*(1/n) + (n+1)*(1/n)^2 := by
    have e (i : Fin (N+1)) : (p i - 1/n)^2 = p i^2 - 2*(1/n)*p i + (1/n)^2 := by ring
    simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,hs,sum_const,card_univ,
      nsmul_eq_mul,hcard,mul_one,S]
  have hu : ∑ i, ∑ j, ‖residual n (z i) (z j)‖^2 =
      (n-1)^2 + (n+1)*(S-2*(1/n)+(n+1)*(1/n)^2) +
      2*(1-(n+1)*(1/n)) + (n+1)*S := by
    simp only [expand_res,sum_add_distrib]
    simp only [← show ∀ i, p i = ‖z i‖^2 from fun _ => rfl]
    rw [hcross]
    simp only [← mul_sum,hs,sum_const,card_univ,nsmul_eq_mul,hcard,mul_one,hshift,
      sum_sub_distrib,show ∑ i, p i ^ 2 = S from rfl]
    ring
  have hd : ∑ i, ‖residual n (z i) (z i)‖^2 =
      (n+1)^2*S - 2*(n+1)*(1/n) + (n+1)*(1/n)^2 := by
    have e (i : Fin (N+1)) : ‖residual n (z i) (z i)‖^2 =
        (n+1)^2 * p i ^ 2 - 2*(n+1)*(1/n)*p i + (1/n)^2 := by
      rw [residual,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, Complex.norm_real,Real.norm_eq_abs,sq_abs]
      unfold p
      ring
    simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,hs,sum_const,card_univ,
      nsmul_eq_mul,hcard,mul_one,S]
  have hle : ∑ i, ‖residual n (z i) (z i)‖^2 ≤ ∑ i, ∑ j, ‖residual n (z i) (z j)‖^2 :=
    sum_le_sum fun i _ => single_le_sum (f := fun j => ‖residual n (z i) (z j)‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [hu,hd] at hle
  have hpos : 0 < n := by linarith
  have hdiff : 0 ≤ (n-1)*(n^2-n+1-n*(n+1)*S)/n := by
    have e := sub_nonneg.mpr hle
    refine e.trans_eq ?_
    field_simp
    ring
  rw [le_div_iff₀ hpos,zero_mul] at hdiff
  have h := nonneg_of_mul_nonneg_right hdiff (by linarith : 0 < n-1)
  simp only [show (4 : ℕ) = 2*2 by decide,pow_mul]
  change S ≤ (n^2-n+1)/(n*(n+1))
  rw [le_div_iff₀ (by positivity)]
  linarith

end
end OFDMISAC.Paper1.Guard

#print axioms OFDMISAC.Paper1.Guard.centered_bound
