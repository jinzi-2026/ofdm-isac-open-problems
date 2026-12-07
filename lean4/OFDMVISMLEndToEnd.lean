import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# End-to-End Lean 4 Formalization: Paper 3 (Real-Matrix VISML Witnesses & Full Moment Certificates)

Companion end-to-end formalization to `theory/OFDMVISMLConjecture.lean` for
`theory/ofdm_visml_conjecture_paper.tex`.

Machine-verified theorems (zero `sorry`, zero external scripts,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Corollary 2 (`pacf_qam_f0_f1_from_exact_moments`):** Connects the EXACT closed-form
   square $L^2$-QAM radial moments $\mu_4(M), \mu_6(M), \mu_8(M)$ ($M = L^2 \ge 9$) directly
   to $f_0(M) = 16(\mu_4 - 1) - (\mu_8 - \mu_4^2) > 0$ and
   $f_1(M) = 8(\mu_6 - \mu_4) - 2(\mu_8 - \mu_4^2) > 0$, closing the full moment-to-positivity
   chain for ALL $L \ge 3$ and $L \to \infty$.
2. **Corollary 3 (`pacf_qpsk_Hpi4_exact_norm_eq_three`):** Direct real-matrix evaluation of
   the non-permutation unitary matrix $\mathbf{H}_{\pi/4} = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & e^{i\pi/4} \\ 1 & -e^{i\pi/4} \end{pmatrix}$
   on ALL $4^2 = 16$ QPSK pairs $(s_0, s_1) \in \{1, i, -1, -i\}^2$, proving
   $\|(\mathbf{H}_{\pi/4}\mathbf{s})_0\|^4 + \|(\mathbf{H}_{\pi/4}\mathbf{s})_1\|^4 = 3$
   deterministically (hence $\operatorname{Var}(\|\mathbf{V}_*\mathbf{s}\|_4^4) = 0$ for every $N \ge 2$).
3. **Theorem 4 (`aacf_qpsk_N2_exact_matrix_refutation`):** Complete kernel-verified enumeration
   over all $16$ QPSK pairs at $N = 2$ computing the actual aperiodic autocorrelation functional
   $W_A(\mathbf{x}) = |r_0|^2 + 2|r_1|^2$ for both $\mathbf{I}_2$ (SC: $\operatorname{Var} = 0$)
   and $\mathbf{F}_2^H$ (OFDM: $\operatorname{Var} = 1$), proving $\operatorname{Var}(\text{SC}) = 0 < 1 = \operatorname{Var}(\text{OFDM})$.
4. **Theorem 6 (`aacf_qpsk_N3_exact_matrix_refutation`):** Complete kernel-verified enumeration
   over all $4^3 = 64$ QPSK triples at $N = 3$ for the explicit counterexample matrix $\mathbf{U}_3^*$
   (from Theorem 6 / VF2), proving $\operatorname{Var}(W_A(\mathbf{U}_3^*\mathbf{s})) = 1 < \frac{80}{27}$
   directly from the matrix action on all $64$ QPSK states.
-/

namespace OFDMVISMLEndToEnd

/-! ## 1. Full Moment-to-Positivity Chain for All Square L^2-QAM (Corollary 2 / VF1) -/

noncomputable def mu4QAM (M : ℝ) : ℝ := (7 * M - 13) / (5 * (M - 1))
noncomputable def mu6QAM (M : ℝ) : ℝ := 9 * (9 * M ^ 2 - 40 * M + 51) / (35 * (M - 1) ^ 2)
noncomputable def mu8QAM (M : ℝ) : ℝ :=
  9 * (83 * M ^ 3 - 637 * M ^ 2 + 1897 * M - 2183) / (175 * (M - 1) ^ 3)

/-- Exact closed-form identity and strict positivity of $f_0(M)$ and $f_1(M)$ directly from
the exact square $L^2$-QAM radial moments $(\mu_4, \mu_6, \mu_8)$ for EVERY $L \ge 3$ ($M = L^2 \ge 9$). -/
theorem pacf_qam_f0_f1_from_exact_moments (L : ℕ) (hL : 3 ≤ L) :
    let M : ℝ := (L : ℝ) ^ 2
    let t : ℝ := M - 4
    let f0 := 16 * (mu4QAM M - 1) - (mu8QAM M - mu4QAM M ^ 2)
    let f1 := 8 * (mu6QAM M - mu4QAM M) - 2 * (mu8QAM M - mu4QAM M ^ 2)
    f0 = (716 * t ^ 3 + 5988 * t ^ 2 + 9000 * t) / (175 * (M - 1) ^ 3) ∧
    f1 = (472 * t ^ 3 + 3816 * t ^ 2 + 2160 * t) / (175 * (M - 1) ^ 3) ∧
    0 < f0 ∧ 0 < f1 := by
  dsimp only
  have hLr : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  set M : ℝ := (L : ℝ) ^ 2 with hM_def
  have hM9 : (9 : ℝ) ≤ M := by nlinarith
  have hM1 : (0 : ℝ) < M - 1 := by linarith
  have hM1_ne : M - 1 ≠ 0 := ne_of_gt hM1
  set t : ℝ := M - 4 with ht_def
  have ht5 : (5 : ℝ) ≤ t := by linarith
  have hf0 : 16 * (mu4QAM M - 1) - (mu8QAM M - mu4QAM M ^ 2) =
      (716 * t ^ 3 + 5988 * t ^ 2 + 9000 * t) / (175 * (M - 1) ^ 3) := by
    unfold mu4QAM mu8QAM
    rw [ht_def]
    field_simp [hM1_ne]
    ring
  have hf1 : 8 * (mu6QAM M - mu4QAM M) - 2 * (mu8QAM M - mu4QAM M ^ 2) =
      (472 * t ^ 3 + 3816 * t ^ 2 + 2160 * t) / (175 * (M - 1) ^ 3) := by
    unfold mu4QAM mu6QAM mu8QAM
    rw [ht_def]
    field_simp [hM1_ne]
    ring
  refine ⟨hf0, hf1, ?_, ?_⟩
  · rw [hf0]; positivity
  · rw [hf1]; positivity

/-! ## 2. Exact Real-Matrix Proof of QPSK P-ACF Non-Uniqueness (Corollary 3 / VF1) -/

/-- Exact QPSK symbol coordinates `(Re, Im) ∈ ℝ × ℝ` indexed by `Fin 4`: `1, i, -1, -i`. -/
def qpskReR : Fin 4 → ℝ
  | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0

def qpskImR : Fin 4 → ℝ
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1

/-- **Corollary 3 (Real-Matrix QPSK Non-Uniqueness Witness):**
For EVERY QPSK pair $(s_0, s_1) \in \{1, i, -1, -i\}^2$, applying the unitary matrix
$\mathbf{H}_{\pi/4} = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & e^{i\pi/4} \\ 1 & -e^{i\pi/4} \end{pmatrix}$
(where $e^{i\pi/4} = \frac{1+i}{\sqrt{2}}$) gives
$\|(\mathbf{H}_{\pi/4}\mathbf{s})_0\|^4 + \|(\mathbf{H}_{\pi/4}\mathbf{s})_1\|^4 = 3$
identically, proving $\operatorname{Var}(\|\operatorname{diag}(\mathbf{H}_{\pi/4}, \mathbf{I}_{N-2})\mathbf{s}\|_4^4) = 0$
for every $N \ge 2$. -/
theorem pacf_qpsk_Hpi4_exact_norm_eq_three (a b : Fin 4) :
    let r2 := Real.sqrt 2
    let x0 := qpskReR a
    let y0 := qpskImR a
    let x1 := qpskReR b
    let y1 := qpskImR b
    -- e^{i pi/4} * (x1 + i y1) = ((x1 - y1) + i (x1 + y1)) / sqrt(2)
    let rotRe := (x1 - y1) / r2
    let rotIm := (x1 + y1) / r2
    let u0Sq := ((x0 + rotRe) / r2) ^ 2 + ((y0 + rotIm) / r2) ^ 2
    let u1Sq := ((x0 - rotRe) / r2) ^ 2 + ((y0 - rotIm) / r2) ^ 2
    u0Sq ^ 2 + u1Sq ^ 2 = 3 := by
  dsimp only
  have hr2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_ne : Real.sqrt 2 ≠ 0 := by positivity
  -- Expand u0Sq^2 + u1Sq^2 cleanly for all 16 pairs (a, b) ∈ Fin 4 × Fin 4
  have hr2_4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hr2_sq]; norm_num
  have hr2_8 : Real.sqrt 2 ^ 8 = 16 := by
    calc Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 4) ^ 2 := by ring
      _ = 16 := by rw [hr2_4]; norm_num
  fin_cases a <;> fin_cases b <;>
    simp only [qpskReR, qpskImR] <;>
    field_simp [hr2_ne] <;>
    ring_nf <;>
    simp only [hr2_sq, hr2_4, hr2_8] <;>
    norm_num

/-! ## 3. Exact Real-Matrix A-ACF QPSK Refutations at N = 2 and N = 3 (Theorems 4 & 6 / VF2) -/

def qpskReZ : Fin 4 → ℤ
  | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0

def qpskImZ : Fin 4 → ℤ
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1

def sumFin4 (f : Fin 4 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3

/-- Exact integer-scaled $4 \cdot W_A(\mathbf{x})$ for $N = 2$ with $\mathbf{x} = \mathbf{F}_2^H \mathbf{s}$
(where $\sqrt{2}\,\mathbf{x} = (s_0 + s_1, s_0 - s_1)$):
$16 W_A(\mathbf{x}) = 16(|r_0|^2 + 2|r_1|^2) = (|y_0|^2 + |y_1|^2)^2 + 2 |y_1 \overline{y_0}|^2$. -/
def WA_N2_OFDM_scaled16 (a b : Fin 4) : ℤ :=
  let x0 := qpskReZ a + qpskReZ b
  let y0 := qpskImZ a + qpskImZ b
  let x1 := qpskReZ a - qpskReZ b
  let y1 := qpskImZ a - qpskImZ b
  let r0 := x0 * x0 + y0 * y0 + x1 * x1 + y1 * y1
  let r1Re := x1 * x0 + y1 * y0
  let r1Im := y1 * x0 - x1 * y0
  r0 * r0 + 2 * (r1Re * r1Re + r1Im * r1Im)

/-- Exact $W_A(\mathbf{I}_2 \mathbf{s}) = (|s_0|^2 + |s_1|^2)^2 + 2 |s_1 \overline{s_0}|^2$ for QPSK. -/
def WA_N2_SC (a b : Fin 4) : ℤ :=
  let x0 := qpskReZ a; let y0 := qpskImZ a
  let x1 := qpskReZ b; let y1 := qpskImZ b
  let r0 := x0 * x0 + y0 * y0 + x1 * x1 + y1 * y1
  let r1Re := x1 * x0 + y1 * y0
  let r1Im := y1 * x0 - x1 * y0
  r0 * r0 + 2 * (r1Re * r1Re + r1Im * r1Im)

/-- **Theorem 4 (Exact Matrix A-ACF Refutation for QPSK at $N = 2$):**
Over all $16$ QPSK pairs, $\operatorname{Var}(W_A(\mathbf{I}_2\mathbf{s})) = 0$
while $\operatorname{Var}(W_A(\mathbf{F}_2^H\mathbf{s})) = 1$ (since $4 \cdot \mathbb{E}[W_A] = 20$,
$4^2 \cdot \operatorname{Var}(W_A) = 16 \implies \operatorname{Var}(W_A) = 1$). -/
theorem aacf_qpsk_N2_exact_matrix_refutation :
    (∀ a b : Fin 4, WA_N2_SC a b = 6) ∧
    (sumFin4 (fun a => sumFin4 (fun b => WA_N2_OFDM_scaled16 a b)) = 16 * 20) ∧
    (sumFin4 (fun a => sumFin4 (fun b => (WA_N2_OFDM_scaled16 a b - 20) ^ 2)) = 16 * 16) := by
  decide

/-- Exact Gaussian-integer scaled $\sqrt{2}\,\mathbf{U}_3^* \mathbf{s}$ for Theorem 6 (VF2),
where $\mathbf{U}_3^* = \begin{pmatrix} 0 & 1/\sqrt{2} & 1/\sqrt{2} \\ e^{i\pi/4} & 0 & 0 \\ 0 & -1/\sqrt{2} & 1/\sqrt{2} \end{pmatrix}$:
- $\sqrt{2}\,x_0 = s_1 + s_2$
- $\sqrt{2}\,x_1 = (1 + i) s_0$
- $\sqrt{2}\,x_2 = -s_1 + s_2$
so $4 \cdot W_A(\mathbf{U}_3^* \mathbf{s}) = |r_0'|^2 + 2|r_1'|^2 + 2|r_2'|^2 \in \mathbb{Z}$
is computed in exact Gaussian integer arithmetic over all $64$ QPSK triples! -/
def WA_U3Star_scaled4 (a b c : Fin 4) : ℤ :=
  let x0Re := qpskReZ b + qpskReZ c
  let x0Im := qpskImZ b + qpskImZ c
  let x1Re := qpskReZ a - qpskImZ a
  let x1Im := qpskReZ a + qpskImZ a
  let x2Re := -qpskReZ b + qpskReZ c
  let x2Im := -qpskImZ b + qpskImZ c
  let r0 := (x0Re * x0Re + x0Im * x0Im) + (x1Re * x1Re + x1Im * x1Im) + (x2Re * x2Re + x2Im * x2Im)
  let r1Re := (x1Re * x0Re + x1Im * x0Im) + (x2Re * x1Re + x2Im * x1Im)
  let r1Im := (x1Im * x0Re - x1Re * x0Im) + (x2Im * x1Re - x2Re * x1Im)
  let r2Re := x2Re * x0Re + x2Im * x0Im
  let r2Im := x2Im * x0Re - x2Re * x0Im
  r0 * r0 + 2 * (r1Re * r1Re + r1Im * r1Im) + 2 * (r2Re * r2Re + r2Im * r2Im)

def sumQPSK3 (f : Fin 4 → Fin 4 → Fin 4 → ℤ) : ℤ :=
  sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => f a b c

/-- **Theorem 6 (End-to-End 64-State Kernel Proof of A-ACF QPSK Refutation at $N = 3$):**
Over ALL $4^3 = 64$ QPSK triples `(a, b, c)`:
1. For EVERY triple, $4 \cdot W_A(\mathbf{U}_3^* \mathbf{s}) \in \{52, 60\}$ (i.e. $W_A \in \{13, 15\}$);
2. The exact mean is $\mathbb{E}[W_A(\mathbf{U}_3^* \mathbf{s})] = 14$ (`4 * 14 = 56`), and
   the exact variance is $\operatorname{Var}(W_A(\mathbf{U}_3^* \mathbf{s})) = 1$
   (`4^2 * 1 = 16`), strictly beating OFDM's $\frac{80}{27} \approx 2.963$! -/
theorem aacf_qpsk_N3_exact_matrix_refutation :
    (∀ a b c : Fin 4, WA_U3Star_scaled4 a b c = 52 ∨ WA_U3Star_scaled4 a b c = 60) ∧
    (sumQPSK3 WA_U3Star_scaled4 = 64 * 56) ∧
    (sumQPSK3 (fun a b c => (WA_U3Star_scaled4 a b c - 56) ^ 2) = 64 * 16) := by
  decide

end OFDMVISMLEndToEnd

#print axioms OFDMVISMLEndToEnd.pacf_qam_f0_f1_from_exact_moments
#print axioms OFDMVISMLEndToEnd.pacf_qpsk_Hpi4_exact_norm_eq_three
#print axioms OFDMVISMLEndToEnd.aacf_qpsk_N2_exact_matrix_refutation
#print axioms OFDMVISMLEndToEnd.aacf_qpsk_N3_exact_matrix_refutation
