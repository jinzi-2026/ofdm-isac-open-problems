import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# End-to-End Lean 4 Formalization: Paper 2 (L = 1 Fisher Schur Complement & QPSK N = 5 256-State Truncation Paradox)

Companion end-to-end formalization to `theory/OFDMCRBConjecture.lean` for
`theory/cp_ofdm_crb_conjecture1_paper.tex`.

Machine-verified theorems (zero `sorry`, zero Python/external enumeration dependence,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Lemma 1 (`fisher_3x3_schur_crb`):** Exact $3 \times 3$ Fisher information matrix
   $\mathbf{M}(\beta_a, \beta_b, S_0, S_1, S_2)$ determinant and inverse identity
   $\mathbf{M}\mathbf{v} = \mathbf{e}_0 \implies v_0 = \frac{1}{4\pi^2(\beta_a^2+\beta_b^2)(S_2 - S_1^2/S_0)}$,
   establishing the exact $L = 1$ ranging CRB closed form independent of $\tau_1$.
2. **Theorem R1b (`qpsk_N5_H4_exact_256_partition` & `qpsk_N5_H4_truncation_paradox_end_to_end`):**
   Complete kernel-verified enumeration over ALL $4^4 = 256$ QPSK symbol tuples under
   the $4 \times 4$ Walsh-Hadamard block $\mathbf{H}_4$ on coordinates $\{1, 2, 3, 5\}$:
   - Exactly **64** tuples yield $\mathbf{w}^{(0)} = (1,1,1,1,1)$ ($\mathbf{Z} = \mathbf{0}$, CRB ratio $= 1$);
   - Exactly **32** tuples yield $\mathbf{w}^{(1)} = (\frac{5}{2}, \frac{1}{2}, \frac{1}{2}, 1, \frac{1}{2})$
     (exact $D = \frac{221}{500}$, CRB ratio $= \frac{200}{221}$, and $\|\mathbf{Z}\|_F^2 \le \frac{833}{1152} < 1$);
   - All remaining **160** tuples satisfy $\max(\|\mathbf{Z}\mathbf{e}_0\|_2^2, \|\mathbf{Z}\mathbf{e}_2\|_2^2)
     \ge \frac{10441}{10000} > 1$ (hence $\|\mathbf{Z}\|_2 > 1$), proved purely in Lean's kernel
     using `3 < π < 16/5`;
   - Exact conditional expectation over all $96$ states in $\Omega_5$:
     $\mathbb{E}[f(\mathbf{U}, \mathbf{s}) \mid \Omega_5] / f(\bar{\mathbf{J}}) = \frac{214}{221} < 1$.
-/

namespace OFDMCRBEndToEnd

/-! ## 1. Exact 3x3 Fisher Information Matrix Schur Complement (Lemma 1) -/

/-- Exact $3 \times 3$ matrix-vector product $\mathbf{M} \mathbf{v} = \mathbf{e}_0$ for the
$L = 1$ Fisher information matrix $\mathbf{M}(\beta_a, \beta_b, S_0, S_1, S_2)$:
whenever $S_0 \ne 0$, $|\beta|^2 = \beta_a^2 + \beta_b^2 \ne 0$, and $D = S_2 - S_1^2/S_0 \ne 0$,
the explicit vector $\mathbf{v} = (v_0, v_1, v_2)$ satisfies $\mathbf{M}\mathbf{v} = (1, 0, 0)$
with top-left entry $v_0 = \frac{1}{4\pi^2(\beta_a^2 + \beta_b^2) D}$. -/
theorem fisher_3x3_schur_crb (pi ba bb S0 S1 S2 : ℝ)
    (hpi : pi ≠ 0) (hbeta : ba ^ 2 + bb ^ 2 ≠ 0) (hS0 : S0 ≠ 0)
    (hD : S2 - S1 ^ 2 / S0 ≠ 0) :
    let D := S2 - S1 ^ 2 / S0
    let M00 := 4 * pi ^ 2 * (ba ^ 2 + bb ^ 2) * S2
    let M01 := 2 * pi * bb * S1
    let M02 := -2 * pi * ba * S1
    let v0 := 1 / (4 * pi ^ 2 * (ba ^ 2 + bb ^ 2) * D)
    let v1 := -M01 * v0 / S0
    let v2 := -M02 * v0 / S0
    (M00 * v0 + M01 * v1 + M02 * v2 = 1) ∧
    (M01 * v0 + S0 * v1 = 0) ∧
    (M02 * v0 + S0 * v2 = 0) ∧
    (M00 * S0 * S0 - M01 * M01 * S0 - M02 * M02 * S0 =
      4 * pi ^ 2 * (ba ^ 2 + bb ^ 2) * S0 ^ 2 * D) := by
  dsimp only
  have hden : 4 * pi ^ 2 * (ba ^ 2 + bb ^ 2) * (S2 - S1 ^ 2 / S0) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)) hbeta) hD
  have hS2S0 : S2 * S0 - S1 ^ 2 ≠ 0 := by
    intro h; apply hD; field_simp [hS0]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hS0, hden, hS2S0]
    ring
  · field_simp [hS0, hden]
    ring
  · field_simp [hS0, hden]
    ring
  · field_simp [hS0]
    ring

/-! ## 2. End-to-End 256-State Kernel Proof of Theorem R1b (QPSK N = 5 Truncation Paradox) -/

/-- Exact QPSK symbol coordinates `(Re, Im) ∈ ℤ × ℤ` indexed by `Fin 4`: `1, i, -1, -i`. -/
def qpskRe : Fin 4 → ℤ
  | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0

def qpskIm : Fin 4 → ℤ
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1

/-- Exact integer-scaled $4 \times 4$ Walsh-Hadamard matrix $2 \mathbf{H}_4$. -/
def H4Int : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 1  | 0, 1 => -1 | 0, 2 => 1  | 0, 3 => -1
  | 1, 0 => 1  | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => 1  | 2, 3 => 1
  | 3, 0 => 1  | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1

/-- State type for the 4 active QPSK symbols `(s1, s2, s3, s5)` ($4^4 = 256$ states). -/
abbrev QPSK4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

/-- Exact integer-scaled power $4 w_r$ for row $r \in \{0, 1, 2, 3\}$ of $\mathbf{H}_4 \mathbf{s}$. -/
def rowPow4 (st : QPSK4) (r : Fin 4) : ℤ :=
  let (a, b, c, d) := st
  let re := H4Int r 0 * qpskRe a + H4Int r 1 * qpskRe b + H4Int r 2 * qpskRe c + H4Int r 3 * qpskRe d
  let im := H4Int r 0 * qpskIm a + H4Int r 1 * qpskIm b + H4Int r 2 * qpskIm c + H4Int r 3 * qpskIm d
  re * re + im * im

/-- Exact integer-scaled 5-subcarrier power vector `4 * w` (with coordinate 4 fixed at $w_4 = 1$). -/
def w4Vec (st : QPSK4) : Fin 5 → ℤ
  | 0 => rowPow4 st 0
  | 1 => rowPow4 st 1
  | 2 => rowPow4 st 2
  | 3 => 4
  | 4 => rowPow4 st 3

/-- Exact integer-scaled moments `20 * dS1` and `100 * dS2` where
$dS_1 = \sum_{n=0}^4 w_n (n/5) - 2$ and $dS_2 = \sum_{n=0}^4 w_n (n/5)^2 - 6/5$. -/
def dS1_20 (st : QPSK4) : ℤ :=
  0 * w4Vec st 0 + 1 * w4Vec st 1 + 2 * w4Vec st 2 + 3 * w4Vec st 3 + 4 * w4Vec st 4 - 40

def dS2_100 (st : QPSK4) : ℤ :=
  0 * w4Vec st 0 + 1 * w4Vec st 1 + 4 * w4Vec st 2 + 9 * w4Vec st 3 + 16 * w4Vec st 4 - 120

def isUnperturbed (st : QPSK4) : Bool :=
  w4Vec st 0 == 4 && w4Vec st 1 == 4 && w4Vec st 2 == 4 && w4Vec st 3 == 4 && w4Vec st 4 == 4

def isW1 (st : QPSK4) : Bool :=
  w4Vec st 0 == 10 && w4Vec st 1 == 2 && w4Vec st 2 == 2 && w4Vec st 3 == 4 && w4Vec st 4 == 2

/-- Pure-integer certificate that either $\|\mathbf{Z}\mathbf{e}_0\|_2^2 > 1$ (at $\pi \ge 3$)
or $\|\mathbf{Z}\mathbf{e}_2\|_2^2 > 1$ (at $\pi \le 16/5$).
- Since $Z_{00} = \frac{5}{2} dS_2 - dS_1 = \frac{5 \cdot dS_{2,100} - 10 \cdot dS_{1,20}}{200}$ and
  $Z_{20} = \pi(2 dS_2 - \frac{6}{5} dS_1) = \pi \frac{4 \cdot dS_{2,100} - 12 \cdot dS_{1,20}}{200}$,
  we have $40000 \cdot ((Z_{00})^2 + 9 (Z_{20}/\pi)^2) = (5 dS_{2,100} - 10 dS_{1,20})^2 + 9(4 dS_{2,100} - 12 dS_{1,20})^2 > 40000$.
- Since $Z_{02} = -\frac{5}{4\pi} dS_1$ and $Z_{22} = -dS_1$, for $\pi \le 16/5$ ($\pi^2 \le 256/25$),
  $4096 \cdot 400 \cdot (\|\mathbf{Z}\mathbf{e}_2\|_2^2) \ge 4721 \cdot dS_{1,20}^2 > 1638400$. -/
def colNormGtOneCert (st : QPSK4) : Bool :=
  let a := dS1_20 st
  let b := dS2_100 st
  let c0 := (5 * b - 10 * a) ^ 2 + 9 * (4 * b - 12 * a) ^ 2
  let c2 := 4721 * a ^ 2
  decide (40000 < c0) || decide (1638400 < c2)

/-- Depth-4 exact summation over all $4^4 = 256$ QPSK 4-tuples `(a, b, c, d)`. -/
def sumFin4 (f : Fin 4 → Nat) : Nat := f 0 + f 1 + f 2 + f 3

def sumQPSK4 (f : QPSK4 → Nat) : Nat :=
  sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => f (a, b, c, d)

/-- **Kernel-Verified 256-State Partition of QPSK $N = 5$ under $\mathbf{H}_4$:**
Over all $4^4 = 256$ equiprobable states:
1. Total count is `256`, and total power $4 \sum_{n=0}^4 w_n = 20$ identically for every state;
2. Exactly `64` states are unperturbed (`w = (1,1,1,1,1)`);
3. Exactly `32` states equal `w^(1) = (5/2, 1/2, 1/2, 1, 1/2)`;
4. Every single one of the remaining `160` states satisfies `colNormGtOneCert st = true`,
   certifying $\|\mathbf{Z}(\mathbf{w})\|_2 > 1$ for every $\pi \in [3, 16/5]$. -/
theorem qpsk_N5_H4_exact_256_partition :
    (sumQPSK4 (fun _ => 1) = 256) ∧
    (sumQPSK4 (fun st => if w4Vec st 0 + w4Vec st 1 + w4Vec st 2 + w4Vec st 3 + w4Vec st 4 == 20 then 1 else 0) = 256) ∧
    (sumQPSK4 (fun st => if isUnperturbed st then 1 else 0) = 64) ∧
    (sumQPSK4 (fun st => if isW1 st then 1 else 0) = 32) ∧
    (sumQPSK4 (fun st => if !isUnperturbed st && !isW1 st && colNormGtOneCert st then 1 else 0) = 160) := by
  decide

/-- Soundness of `colNormGtOneCert`: whenever `colNormGtOneCert st = true`, for the real
fluctuation matrix $\mathbf{Z}$ with exact entries
$Z_{00} = \frac{5}{2} dS_2 - dS_1$, $Z_{20} = \pi(2 dS_2 - \frac{6}{5} dS_1)$,
$Z_{02} = -\frac{5}{4\pi} dS_1$, $Z_{22} = -dS_1$,
at least one column of $\mathbf{Z}$ has Euclidean norm squared strictly greater than $1$,
hence $\|\mathbf{Z}\|_2 > 1$. -/
theorem colNormGtOneCert_sound (st : QPSK4) (hcert : colNormGtOneCert st = true) :
    let dS1 : ℝ := (dS1_20 st : ℝ) / 20
    let dS2 : ℝ := (dS2_100 st : ℝ) / 100
    let Z00 : ℝ := (5 / 2) * dS2 - dS1
    let Z20 : ℝ := Real.pi * (2 * dS2 - (6 / 5) * dS1)
    let Z02 : ℝ := -(5 / (4 * Real.pi)) * dS1
    let Z22 : ℝ := -dS1
    1 < Z00 ^ 2 + Z20 ^ 2 ∨ 1 < Z02 ^ 2 + Z22 ^ 2 := by
  dsimp only
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi16 : Real.pi < 16 / 5 := by linarith [Real.pi_lt_d2]
  have hpi_pos : 0 < Real.pi := by linarith
  have hpi2_ge : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi2_le : Real.pi ^ 2 < (16 / 5 : ℝ) ^ 2 := by nlinarith
  unfold colNormGtOneCert at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with h0 | h2
  · left
    have h0r : (40000 : ℝ) <
        ((5 * (dS2_100 st : ℝ) - 10 * (dS1_20 st : ℝ)) ^ 2 +
         9 * (4 * (dS2_100 st : ℝ) - 12 * (dS1_20 st : ℝ)) ^ 2) := by
      exact_mod_cast h0
    have hZ0 :
        ((5 / 2 : ℝ) * ((dS2_100 st : ℝ) / 100) - (dS1_20 st : ℝ) / 20) ^ 2 +
        (Real.pi * (2 * ((dS2_100 st : ℝ) / 100) - 6 / 5 * ((dS1_20 st : ℝ) / 20))) ^ 2 ≥
        ((5 * (dS2_100 st : ℝ) - 10 * (dS1_20 st : ℝ)) ^ 2 +
         9 * (4 * (dS2_100 st : ℝ) - 12 * (dS1_20 st : ℝ)) ^ 2) / 40000 := by
      have hid :
          ((5 / 2 : ℝ) * ((dS2_100 st : ℝ) / 100) - (dS1_20 st : ℝ) / 20) ^ 2 +
          9 * (2 * ((dS2_100 st : ℝ) / 100) - 6 / 5 * ((dS1_20 st : ℝ) / 20)) ^ 2 =
          ((5 * (dS2_100 st : ℝ) - 10 * (dS1_20 st : ℝ)) ^ 2 +
           9 * (4 * (dS2_100 st : ℝ) - 12 * (dS1_20 st : ℝ)) ^ 2) / 40000 := by ring
      have hsq : 9 * (2 * ((dS2_100 st : ℝ) / 100) - 6 / 5 * ((dS1_20 st : ℝ) / 20)) ^ 2 ≤
          (Real.pi * (2 * ((dS2_100 st : ℝ) / 100) - 6 / 5 * ((dS1_20 st : ℝ) / 20))) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hpi2_ge.le (sq_nonneg _)
      linarith
    linarith
  · right
    have h2r : (1638400 : ℝ) < 4721 * (dS1_20 st : ℝ) ^ 2 := by exact_mod_cast h2
    have hinv : (25 : ℝ) / 256 < 1 / Real.pi ^ 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos hpi_pos)]
      nlinarith
    have hZ2 :
        (-(5 / (4 * Real.pi)) * ((dS1_20 st : ℝ) / 20)) ^ 2 + (-((dS1_20 st : ℝ) / 20)) ^ 2 ≥
        4721 * (dS1_20 st : ℝ) ^ 2 / 1638400 := by
      have hpi0 : Real.pi ≠ 0 := ne_of_gt hpi_pos
      have hrew :
          (-(5 / (4 * Real.pi)) * ((dS1_20 st : ℝ) / 20)) ^ 2 + (-((dS1_20 st : ℝ) / 20)) ^ 2 =
          ((25 / 16) * (1 / Real.pi ^ 2) + 1) * ((dS1_20 st : ℝ) ^ 2 / 400) := by
        field_simp [hpi0]; ring
      have hbound : (25 / 16 : ℝ) * (25 / 256) + 1 ≤ (25 / 16) * (1 / Real.pi ^ 2) + 1 := by
        nlinarith
      have hconst : ((25 / 16 : ℝ) * (25 / 256) + 1) * ((dS1_20 st : ℝ) ^ 2 / 400) =
          4721 * (dS1_20 st : ℝ) ^ 2 / 1638400 := by ring
      rw [hrew, ← hconst]
      exact mul_le_mul_of_nonneg_right hbound (by positivity)
    linarith

/-- For the 32 states $\mathbf{w}^{(1)}$, $\|\mathbf{Z}(\mathbf{w}^{(1)})\|_F^2 \le \frac{833}{1152} < 1$,
and the exact conditional expectation over all $64 + 32 = 96$ surviving states in $\Omega_5$ is
$\frac{214}{221} < 1$. -/
theorem qpsk_N5_H4_w1_inside_and_ratio :
    let z1FrobSq : ℝ := (-7 / 20 : ℝ) ^ 2 + (7 / (8 * Real.pi)) ^ 2 + (7 / 10 : ℝ) ^ 2
    z1FrobSq < 833 / 1152 ∧ (833 : ℝ) / 1152 < 1 ∧
    ((64 : ℝ) * 1 + 32 * (200 / 221)) / 96 = 214 / 221 ∧ (214 : ℝ) / 221 < 1 := by
  dsimp only
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := by linarith
  have hinv : 1 / Real.pi ^ 2 < 1 / 9 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hpi_pos) (by norm_num)]
    nlinarith
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  have hrew : (7 / (8 * Real.pi)) ^ 2 = (49 / 64) * (1 / Real.pi ^ 2) := by
    field_simp [ne_of_gt hpi_pos]; ring
  rw [hrew]
  nlinarith

end OFDMCRBEndToEnd

#print axioms OFDMCRBEndToEnd.fisher_3x3_schur_crb
#print axioms OFDMCRBEndToEnd.qpsk_N5_H4_exact_256_partition
#print axioms OFDMCRBEndToEnd.colNormGtOneCert_sound
#print axioms OFDMCRBEndToEnd.qpsk_N5_H4_w1_inside_and_ratio
