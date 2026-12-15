import PhaseEnergy

/-! # Global minimization of the real phase sum in Paper 3

The expression is written with ordinary index differences. The transformed
variables are ψ k = 4 φ k - 4π k/N. The distributional reduction is separate.
-/
namespace OFDMISAC.Paper3.Phase
open Real Finset
noncomputable section
variable {N : ℕ} [NeZero N]

def shift (φ : Fin N → ℝ) (k : Fin N) := 4 * φ k - 4 * π * k.val/N

def phaseSum (φ : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ univ.erase i,
    cos (shift φ i - shift φ j) /
      ((N:ℝ)^2 * sin (π*((i.val:ℝ)-j.val)/N)^4)

def linearPhase (r : ℕ) (k : Fin N) : ℝ :=
  π * (2 + r) * k.val / (2*N)

theorem wrapped (i j : Fin N) :
    sin (π*((i.val:ℝ)-j.val)/N)^4 = sin (ang N (i-j).val)^4 := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := Fin.val_add_eq_ite (i-j) j
  rw [sub_add_cancel] at h
  split at h
  · rename_i e
    have he : (i.val:ℝ) = ((i-j).val:ℝ)+j.val-N := by
      rw [h,Nat.cast_sub e,Nat.cast_add]
    rw [he,show π*((((i-j).val:ℝ)+j.val-N)-j.val)/N =
        ang N (i-j).val - π by
          unfold ang
          field_simp
          ring,sin_sub_pi]
    ring
  · have he : (i.val:ℝ) = ((i-j).val:ℝ)+j.val := by rw [h,Nat.cast_add]
    rw [he,add_sub_cancel_right,ang]

theorem torus_energy (φ : Fin N → ℝ) :
    phaseSum φ = energy (shift φ) := by
  let ψ := shift φ
  have h : energy ψ =
      (∑ i, ∑ j, kernel (i-j) * cos (ψ i - ψ j))/(N:ℝ)^2 := by
    rw [← pairs (fun i j => kernel (i-j) * cos (ψ i - ψ j))]
    simp only [energy,correlation,mul_sum,add_sub_cancel_right]
  rw [h,phaseSum]
  simp only [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_erase_eq_sub (mem_univ i)]
  have e (j : Fin N) : cos (shift φ i-shift φ j) *
      ((N:ℝ)^2 * sin (π*((i.val:ℝ)-j.val)/N)^4)⁻¹ =
      kernel (i-j) * cos (ψ i-ψ j) * ((N:ℝ)^2)⁻¹ := by
    rw [wrapped,kernel]
    unfold ψ
    simp only [mul_inv_rev,one_div]
    ring
  simp only [div_eq_mul_inv] at e
  rw [sum_congr rfl (fun j _ => e j)]
  simp

theorem linear_value (r : Fin N) :
    phaseSum (linearPhase r.val : Fin N → ℝ) = T N r.val := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e : shift (linearPhase r.val) = angle r := by
    funext i
    unfold shift linearPhase angle ang
    field_simp
    ring
  rw [torus_energy,e,ramp]

theorem global_phase (hN : 2 ≤ N) (r : ℕ)
    (hr : r = N/2 ∨ r = N-N/2) (φ : Fin N → ℝ) :
    phaseSum (linearPhase r : Fin N → ℝ) = T N (N/2) ∧
    phaseSum (linearPhase r : Fin N → ℝ) ≤ phaseSum φ := by
  have h : r < N := by omega
  have e : phaseSum (linearPhase r : Fin N → ℝ) = T N (N/2) :=
    (linear_value (⟨r,h⟩ : Fin N)).trans ((equal_minimum (by omega) _ h.le).mpr hr)
  rw [e,torus_energy]
  exact ⟨rfl,energy_min _⟩

theorem plain_phase (hN : 2 ≤ N) :
    phaseSum (fun _ : Fin N => 0) = T N 2 := by
  by_cases e : N = 2
  · subst N
    rw [torus_energy]
    norm_num [energy,correlation,kernel,ang,Fin.sum_univ_succ,shift,T,u,
      show 4*π/2 = 2*π by ring,cos_two_pi]
  let r : Fin N := ⟨2,by omega⟩
  have h (i : Fin N) : shift (fun _ : Fin N => 0) i = -angle r i := by
    simp only [shift,angle,r,ang,Nat.cast_ofNat]
    ring
  rw [torus_energy]
  change _ = T N r.val
  rw [← ramp]
  unfold energy correlation
  have flip (a b : ℝ) : cos (-a- -b) = cos (a-b) := by
    rw [show -a- -b = -(a-b) by ring,cos_neg]
  simp_rw [h,flip]

theorem plain_iff (hN : 2 ≤ N) :
    (∀ φ : Fin N → ℝ, phaseSum (fun _ : Fin N => 0) ≤ phaseSum φ) ↔
      N = 3 ∨ N = 4 ∨ N = 5 := by
  rw [plain_phase hN,← mode_two hN]
  constructor
  · intro h
    exact le_antisymm ((h _).trans_eq (global_phase hN (N/2) (Or.inl rfl) (fun _ => 0)).1)
      (minimum (by omega) 2 hN)
  · intro e φ
    rw [e,torus_energy]
    exact energy_min _

end
end OFDMISAC.Paper3.Phase

#print axioms OFDMISAC.Paper3.Phase.torus_energy
#print axioms OFDMISAC.Paper3.Phase.linear_value
#print axioms OFDMISAC.Paper3.Phase.global_phase
#print axioms OFDMISAC.Paper3.Phase.plain_phase
#print axioms OFDMISAC.Paper3.Phase.plain_iff
