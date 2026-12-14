import SecondOrderGap
import SingleTarget

/-! # Resolvent reduction for one physical target

The columns of B span the delay direction and the relevant gain
direction after centering. The action of the Fisher perturbation on
this plane is exactly the two-by-two matrix in the manuscript.
-/

namespace OFDMISAC.Paper2.Ranging.Resolvent
open Finset Matrix
open scoped Matrix
noncomputable section
variable {N : ℕ} {s τ a b : ℝ}

def center (N : ℕ) := ((N : ℝ)-1)/(2*N)

def sumX (w : Fin N → ℝ) := ∑ i, w i * xN N i.val
def sumXX (w : Fin N → ℝ) := ∑ i, w i * xSq N i.val
def negUnit (w : Fin N → ℝ) (i : Fin N) := w i - 1

def u (w : Fin N → ℝ) := sumXX (negUnit w) / (N * sigma2 N)
def v (w : Fin N → ℝ) := sumX (negUnit w) / (N * Real.sqrt (sigma2 N))
def t (w : Fin N → ℝ) := (∑ i, negUnit w i) / N

def M (w : Fin N → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u w, -v w; -v w, t w]

private def B (N : ℕ) (a b : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0;
     -2*Real.pi*b*center N, -2*Real.pi*b*Real.sqrt (sigma2 N);
     2*Real.pi*a*center N, 2*Real.pi*a*Real.sqrt (sigma2 N)]

private def D (N : ℕ) (s a b : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![(2/s)*(4*Real.pi^2*(a^2+b^2)), (2/s)*(4*Real.pi^2*(a^2+b^2))*center N;
     0, (2/s)*(2*Real.pi*b);
     0, (2/s)*(-2*Real.pi*a)]

private def G (w : Fin N → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![sumXX w, -Real.sqrt (sigma2 N)*sumX w;
     sumX w, -Real.sqrt (sigma2 N)*(∑ i, w i)]

private lemma at_zero (w : Fin N → ℝ) :
    fisher (single N s τ a b) w = fisher (single N s 0 a b) w := by
  have he := delay_independent (τ := τ) (a := a) (b := b) (s := s) w
  rw [single_target_fisher,single_target_fisher] at he
  ext i j
  exact congrArg (fun X : Matrix (Fin 3 × Fin 1) _ ℝ => X (i,0) (j,0)) he

private lemma factor (w : Fin N → ℝ) :
    fisher (single N s τ a b) w * B N a b = D N s a b * G w := by
  rw [at_zero]
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [fisher,single,gradReSignal,gradImSignal,B,D,G,sumX,sumXX,
      sum_mul,mul_sum] <;>
    (try simp only [← sum_neg_distrib,← sum_add_distrib]) <;>
    refine sum_congr rfl fun n _ => ?_ <;>
    (try simp only [xSq,xN,freqN,grid,center]) <;> ring

private lemma refG (hN : 2 ≤ N) :
    G (fun _ : Fin N => 1) =
      !![(N : ℝ)*sigma2 N, 0; 0,-Real.sqrt (sigma2 N)*N] := by
  obtain ⟨h1,h2⟩ := grid_stats hN
  rw [← Fin.sum_univ_eq_sum_range] at h1 h2
  simp [G,sumX,sumXX,h1,h2]

private lemma diffG (hN : 2 ≤ N) (w : Fin N → ℝ) :
    G (negUnit w) = G (fun _ : Fin N => 1) * M w := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hv := sigma_pos hN
  have hs := Real.sqrt_pos.mpr hv
  rw [refG hN]
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [G,M,u,v,t]
  all_goals field_simp
  all_goals rw [Real.sq_sqrt hv.le]
  all_goals ring

private lemma invertible (hN : 2 ≤ N) (hs : 0 < s) (hb : a^2+b^2 ≠ 0) :
    IsUnit (reference (single N s τ a b)).det := by
  have h : TwoBins (fun _ : Fin N => (1 : ℝ)) := by
    refine ⟨⟨0,by omega⟩,⟨1,by omega⟩,?_,by norm_num,by norm_num⟩
    simp
  have hu := ((single_pos_iff (τ := τ) _ (fun _ => by norm_num) hs hb).mpr h).isUnit
  exact (Matrix.isUnit_iff_isUnit_det _).mp hu

private lemma difference (hN : 2 ≤ N) (w : Fin N → ℝ) :
    (fisher (single N s τ a b) w - reference (single N s τ a b)) * B N a b =
      reference (single N s τ a b) * B N a b * M w := by
  have he (F : Design N (Fin 3)) : fisher F w - reference F = fisher F (negUnit w) := by
    ext i j
    simp [fisher,reference,negUnit,sub_mul,sum_sub_distrib]
  rw [he,reference,factor,factor,diffG hN,Matrix.mul_assoc]

private lemma transfer (hN : 2 ≤ N) (hs : 0 < s) (hb : a^2+b^2 ≠ 0)
    (w : Fin N → ℝ) (r : ℕ) :
    perturbation (single N s τ a b) w ^ r * B N a b = B N a b * M w ^ r := by
  have e : perturbation (single N s τ a b) w * B N a b = B N a b * M w := by
    rw [perturbation,Matrix.mul_assoc,difference hN,← Matrix.mul_assoc,← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (invertible hN hs hb),Matrix.one_mul]
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ,pow_succ,Matrix.mul_assoc,e,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

def baseline (N : ℕ) (s a b : ℝ) :=
  s / (8 * Real.pi^2 * (a^2+b^2) * N * sigma2 N)

private lemma first_column (hN : 2 ≤ N) (hs : 0 < s) (hb : a^2+b^2 ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    (X * (reference (single N s τ a b) * B N a b)) i 0 * baseline N s a b = X i 0 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hv := sigma_pos hN
  rw [reference,factor,refG hN]
  simp [Matrix.mul_apply,Fin.sum_univ_three,D,baseline]
  field_simp
  ring

def term (N : ℕ) (s τ a b : ℝ) (w : Fin N → ℝ) (r : ℕ) :=
  let F := single N s τ a b
  Matrix.trace (selector F * perturbation F w ^ r * (reference F)⁻¹)

/-- The whole sequence of perturbation coefficients, including order zero. -/
theorem all_orders (hN : 2 ≤ N) (hs : 0 < s) (hb : a^2+b^2 ≠ 0)
    (w : Fin N → ℝ) (r : ℕ) :
    term N s τ a b w r = baseline N s a b * (M w ^ r) 0 0 := by
  let F := single N s τ a b
  let X := perturbation F w ^ r
  have h := first_column (τ := τ) hN hs hb (X * (reference F)⁻¹) 0
  have e : (X * (reference F)⁻¹) * (reference F * B N a b) = B N a b * M w ^ r := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc X,Matrix.nonsing_inv_mul _ (invertible hN hs hb),mul_one]
    exact transfer hN hs hb w r
  rw [e] at h
  have hz (Y : Matrix (Fin 3) (Fin 3) ℝ) : Matrix.trace (selector F * Y) = Y 0 0 := by
    simp [F,selector,single,Matrix.trace,Matrix.diag]
  unfold term
  dsimp only
  rw [Matrix.mul_assoc,hz]
  refine h.symm.trans ?_
  simp [Matrix.mul_apply,Fin.sum_univ_two,B,mul_comm]

theorem square (w : Fin N → ℝ) : (M w ^ 2) 0 0 = u w ^ 2 + v w ^ 2 := by
  simp [sq, Matrix.mul_apply,Fin.sum_univ_two,M]

theorem cube (w : Fin N → ℝ) :
    (M w ^ 3) 0 0 = u w ^ 3 + 2*u w*v w^2 + t w*v w^2 := by
  rw [pow_succ,pow_two]
  simp [Matrix.mul_apply,Fin.sum_univ_two,M]
  ring

theorem schur (hN : 2 ≤ N) (hs : 0 < s) (hb : a^2+b^2 ≠ 0)
    (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : TwoBins w) :
    cost (single N s τ a b) w = baseline N s a b * (1 + u w - v w^2/(1+t w))⁻¹ := by
  let F := single N s τ a b
  let Y := (fisher F w)⁻¹
  let X := Y * (reference F * B N a b)
  have unit := ((single_pos_iff (τ := τ) w hw hs hb).mpr ht).isUnit
  have hi : Y * fisher F w = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp unit)
  have e : X * (1 + M w) = B N a b := by
    have h := difference (τ := τ) (s := s) (a := a) (b := b) hN w
    change (fisher F w - reference F) * _ = reference F * _ * _ at h
    rw [Matrix.sub_mul] at h
    unfold X
    rw [Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one,← h, add_comm,sub_add_cancel, ← Matrix.mul_assoc, hi,Matrix.one_mul]
  have e1 := congrArg (fun T : Matrix (Fin 3) (Fin 2) ℝ => T 0 0) e
  have e2 := congrArg (fun T : Matrix (Fin 3) (Fin 2) ℝ => T 0 1) e
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.add_apply,B,M] at e1 e2
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ht' : 1 + t w ≠ 0 := by
    have he : 1 + t w = mass w / N := by
      simp [t,negUnit,sum_sub_distrib,mass]
      field_simp
      ring
    rw [he]
    exact (div_pos (mass_pos hw ht) hn).ne'
  have z : X 0 0 * (1 + u w - v w^2/(1+t w)) = 1 := by
    field_simp
    linear_combination (1+t w)*e1 + v w*e2
  have hz : X 0 0 = (1 + u w - v w^2/(1+t w))⁻¹ := eq_inv_of_mul_eq_one_left z
  rw [single_cost]
  change Y 0 0 = _
  rw [← first_column (τ := τ) hN hs hb Y 0]
  exact (mul_comm (X 0 0) _).trans (congrArg _ hz)

theorem mean_cost (hN : 2 ≤ N) (hs : 0 < s) (hb : a^2+b^2 ≠ 0) :
    cost (single N s τ a b) (fun _ => 1) = baseline N s a b := by
  simpa [term,cost,reference] using
    all_orders (τ := τ) hN hs hb (fun _ => 1) 0

variable {A : Type} [Fintype A] (d : Law A)
open OFDMISAC.Paper1 (IsUnitaryMatrix idftMatrix)
open OFDMISAC.Paper1.Moments (Standard kurtosis)
local notation "E" => OFDMISAC.Paper1.Moments.expect

def gap (s τ a b : ℝ) (U : Matrix (Fin N) (Fin N) ℂ) :=
  E d (fun x => term N s τ a b (powers d.sym U x) 2 -
      term N s τ a b (powers d.sym (idftMatrix N) x) 2)

theorem physical_gap (hN : 2 ≤ N) (hs : 0 < s) (hb : a^2+b^2 ≠ 0)
    (U : Matrix (Fin N) (Fin N) ℂ) :
    gap d s τ a b U = s / (2*(a^2+b^2)) * reducedGap d U := by
  have h (V : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → A) :
      term N s τ a b (powers d.sym V x) 2 =
        s / (2*(a^2+b^2)) * ((uFluc d V x^2 + vFluc d V x^2) /
          (4*Real.pi^2*N*sigma2 N)) := by
    rw [all_orders hN hs hb,square]
    change baseline N s a b * (uFluc d V x^2 + vFluc d V x^2) = _
    simp only [baseline,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  simp only [gap,reducedGap,scalarSecond,OFDMISAC.Paper1.Moments.expect,h,mul_sub,
    mul_sum,sum_sub_distrib]
  congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem second_order (hd : Standard d) (hk : kurtosis d < 2) (hN : 2 ≤ N)
    (hb : a^2+b^2 ≠ 0) (U : Matrix (Fin N) (Fin N) ℂ) (hu : IsUnitaryMatrix N U) :
    let delta := gap d (2*(a^2+b^2)) τ a b U
    let S := dispersion U (freqN N)
    delta = (2-kurtosis d) / (4 * Real.pi^2 * (N : ℝ)^3 * sigma2 N^2) *
      (S + dispersion U (xSq N) / sigma2 N) ∧
    36 / Real.pi^2 * (2-kurtosis d) / (N : ℝ)^3 * S ≤ delta ∧
    delta ≤ 468 / Real.pi^2 * (2-kurtosis d) / (N : ℝ)^3 * S := by
  have hs : 0 < 2*(a^2+b^2) := mul_pos (by norm_num) (lt_of_le_of_ne (by positivity) hb.symm)
  dsimp only
  rw [physical_gap d hN hs hb,div_self hs.ne',one_mul]
  exact ⟨exact_gap d hd hN U hu,two_sided d hd hk hN U hu⟩

end
end OFDMISAC.Paper2.Ranging.Resolvent

#print axioms OFDMISAC.Paper2.Ranging.Resolvent.all_orders
#print axioms OFDMISAC.Paper2.Ranging.Resolvent.square
#print axioms OFDMISAC.Paper2.Ranging.Resolvent.cube
#print axioms OFDMISAC.Paper2.Ranging.Resolvent.schur
#print axioms OFDMISAC.Paper2.Ranging.Resolvent.mean_cost
#print axioms OFDMISAC.Paper2.Ranging.Resolvent.physical_gap
#print axioms OFDMISAC.Paper2.Ranging.Resolvent.second_order
