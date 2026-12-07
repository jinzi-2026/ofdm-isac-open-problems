# Open Problems in Random-Signaling OFDM ISAC: Three Manuscripts, Symbolic Verification, and Lean 4 Certificates

**Author:** Xingyuan Zhou (周行远), Chien-Shiung Wu College, Southeast University (东南大学吴健雄学院)

This repository collects three self-contained research manuscripts, reproducible Python/SymPy/numerical verification scripts, and five kernel-checked Lean 4.35.0 algebraic certificate modules addressing three open conjectures in random-signaling Integrated Sensing and Communications (ISAC) posed by Liu et al. (`arXiv:2407.06691`, `arXiv:2605.14451`, `arXiv:2610.02843`).

---

## 1. The Three Manuscripts (`papers/`)

| # | Manuscript | Open Problem Addressed | Pages | Key Results |
|---|---|---|---|---|
| **1** | [`cp_free_ofdm_isac_paper.pdf`](papers/cp_free_ofdm_isac_paper.pdf) ([`.tex`](papers/cp_free_ofdm_isac_paper.tex)) | CP-Free OFDM A-ACF EISL (`arXiv:2407.06691` Conj. 1 & extensions beyond `arXiv:2610.02843`) | 10 | Elementary SOS proof of $\max_{\mathbb{U}(N)} \|\tilde{\mathbf{F}}_{2N}\mathbf{U}\|_4^4 = \frac{2N^2+1}{6N}$; finite-SNR information-geometric Rate–EISL lower bound $K(2-\rho^2(2-\mu_4))$ & optimal quartic 256-QAM / 32-APSK shaping (up to 0.87 / 0.67 dB savings); $G=1$ Householder waveforms & exact gap-0 proof $\max_{\mathbb{U}(3)}\|\tilde{\mathbf{F}}_{4,3}\mathbf{U}\|_4^4 = \frac{59}{36}$; 15-line all-$N$, all-$L$ SOS proof for all symmetric monotone nonincreasing 2D Doppler kernels ($P \ge 2N-1$); Morse–Bott nondegeneracy & $\mathbb{Q}$-certified integer Hessian spectral gap ($N \le 24$). |
| **2** | [`cp_ofdm_crb_conjecture1_paper.pdf`](papers/cp_ofdm_crb_conjecture1_paper.pdf) ([`.tex`](papers/cp_ofdm_crb_conjecture1_paper.tex)) | CP-OFDM Ranging CRB Conjecture 1 (`arXiv:2605.14451`) | 17 | **Finite-$N$ refutation** for every $N \ge 4$ (explicit two-ring QPSK + `block2x2` counterexample) and QPSK $N=5$ $\Omega_5$ truncation paradox ($\mathbb{E}[f \mid \Omega_5]/f(\bar{\mathbf{J}}) = \frac{214}{221} < 1$); **repaired multi-target $\mu_{nm}$ uniform lower bound** ($L=1,2$ unconditional; $L \ge 3$ integer APs & Lebesgue-a.e. $\bm{\tau}$); **large-$N$ uniform global optimality** via $C^2$ Birkhoff–rearrangement coupling; and uniform $O(N^{-1}e^{-c_1 N})$ exponential bridge back to $\mathbb{E}[f(\mathbf{U}) \mid \Omega_N(\mathbf{U})]$. |
| **3** | [`ofdm_visml_conjecture_paper.pdf`](papers/ofdm_visml_conjecture_paper.pdf) ([`.tex`](papers/ofdm_visml_conjecture_paper.tex)) | OFDM VISML Conjecture (`arXiv:2407.06691` §V-B) | 22 | **P-ACF complete resolution** via $L^2$-orthogonal Hoeffding/ANOVA decomposition (unique global optimality for all square $L^2$-QAM $L \ge 3$ and $M \ge 5$-PSK; explicit QPSK non-uniqueness; sharp $\mu_4 < 5/4$ counterexample driving $\mathrm{SC}/\mathrm{OFDM} \to 1/N^2$); **A-ACF refutation for all PSK** ($N=2,3,4$, Type-III DCT); **discovery that plain $\mathbf{F}_N^H$ is a strict saddle point for square $M$-QAM for all $N \ge 9$**; exact all-$N$ closed-form rational polynomial for $\mathrm{VISML}_{\rm A-ACF}(\mathbf{F}_N^H\mathbf{\Phi})$ (collapsing to $\frac{4N(14N^2+1)}{3}$ for Gaussian); and **unconditional all-$N$ global elimination** of $>84.8\%$ ($85.5\%$ for 16-QAM) of $[0,1]$ (strictly beating SC $\forall N \ge 2$, OTFS $\forall M \ge 1, K \ge 2$, AFDM $\forall N \ge 3$, and DCT-II/III numerically for $3 \le N \le 32$). |

---

## 2. Lean 4.35.0 Formal Verification (`lean4/`)

All **eight** modules compile cleanly under **Lean 4.35.0 + Mathlib** with **zero `sorry`**, **zero warnings**, and `#print axioms` restricted strictly to `[propext, Classical.choice, Quot.sound]`:

| Module | Paper | Verified Scope (Honest Boundary) |
|---|---|---|
| **[`OFDMAllNSOSComplete.lean`](lean4/OFDMAllNSOSComplete.lean)** | **Paper 1 (+ Paper 3 $\ell_4$)** | **Completely unconditional, end-to-end proof (zero external hypotheses):** 15-line all-$N$ ($N \ge 2$), all-$L$ ($1 \le L \le N-1$) SOS inequality (`P_NL_nonneg`), complex autocorrelation triangle inequality + doubly stochastic unitary prefix bound, all-$N$ 2D monotone Doppler kernel global optimality (`unconditional_2D_monotone_kernel_bound`), and Liu et al. (`arXiv:2407.06691`) Conjecture 1 (`unconditional_cp_free_ofdm_l4_bound`). |
| **[`OFDMCRBEndToEnd.lean`](lean4/OFDMCRBEndToEnd.lean)** | **Paper 2** | **End-to-end kernel proofs:** exact $3\times 3$ Fisher matrix Schur complement & $\tau_1$-independent CRB closed form (Lemma 1), plus the complete **$4^4 = 256$-state kernel-verified proof of Theorem R1b** (exact 64/32/160 partition, $\pi \in (3, 16/5)$ column-norm proof of $\|\mathbf{Z}\|_2 > 1$ on all 160 excluded states, and conditional ratio $\frac{214}{221} < 1$, zero external scripts). |
| **[`OFDMVISMLEndToEnd.lean`](lean4/OFDMVISMLEndToEnd.lean)** | **Paper 3** | **End-to-end matrix & moment proofs:** full moment-to-positivity chain from exact $(\mu_4,\mu_6,\mu_8)$ to $f_0(L), f_1(L) > 0$ ($\forall L \ge 3$), direct real-matrix proof of QPSK non-uniqueness $\mathbf{H}_{\pi/4}$ on all 16 pairs ($\|(\mathbf{H}_{\pi/4}\mathbf{s})_0\|^4 + \|(\mathbf{H}_{\pi/4}\mathbf{s})_1\|^4 = 3$), and direct 16-state ($N=2$) & 64-state ($N=3$, $\mathbf{U}_3^*$) matrix A-ACF QPSK refutations ($\operatorname{Var} = 0 < 1$ and $\operatorname{Var} = 1 < \frac{80}{27}$). |
| [`L4UnitaryMax.lean`](lean4/L4UnitaryMax.lean) | Paper 1 | General $M \times N$ unitary $\ell_4$-norm bounds, row-sparsity equality characterization, and ambient convexity / variational inequality. |
| [`OFDML4GlobalOpt.lean`](lean4/OFDML4GlobalOpt.lean) | Paper 1 | Exact $\sum_m d_m = \frac{2N^2+1}{3}$, nonnegativity and unit sum of simplex Bernstein SOS weights $(\alpha, \gamma, \beta)$, strict positivity of $s_{ij}$, and unconditional Key Lemma for $N \in \{2, 3\}$. |
| [`ISAC2DAllNSOS.lean`](lean4/ISAC2DAllNSOS.lean) | Paper 1 | R6 weights, exact finite Abel summation, $(3,4)$ and $(8,9)$ Householder rational evaluations, and R1 moment-contraction bounds. |
| [`OFDMCRBConjecture.lean`](lean4/OFDMCRBConjecture.lean) | Paper 2 | $L=1$ CRB denominator double-sum identity & nonnegativity, all-$N$ uniform frequency-grid variance, two-ring QPSK sub-Gaussianity ($\forall \varepsilon > 0$), all-$N \ge 4$ Step-5 scalar refutation inequalities, and F6 $\to$ F7 exponential bridge scalar dominance. |
| [`OFDMVISMLConjecture.lean`](lean4/OFDMVISMLConjecture.lean) | Paper 3 | All-$K \ge 5$ two-ring sub-Gaussian constellation moments ($\mathbb{E}[|s|^2]=1, \mu_4 < 5/4$), all-$N$ Gaussian collapse $\frac{4N(14N^2+1)}{3}$, all-$N \ge 6$ phase-ramp polynomial dominance, and all-$N$ SC/OTFS/AFDM $\ell_4$-deficit threshold inequalities. |

> **Scope note:** The Lean 4 modules formalize the core algebraic identities, exact rational inequalities, and finite-sum reductions listed above. Analytic/probabilistic steps (such as $C^2$ Birkhoff–rearrangement coupling, holomorphic functional calculus, decoupling tail bounds, and Hoeffding/ANOVA expansions) are proved analytically in the manuscripts and cross-checked with SymPy and numerical scripts in `verification/`.

---

## 3. Reproducible Verification Scripts (`verification/`)

- `verification/paper1_eisl/` — Symbolic SOS, insufficient-guard, 2D delay–Doppler, Hessian, and finite-SNR shaping scripts (`verify_*.py`, `isac_*.py`).
- `verification/paper2_crb/` — `verify_R1.py` through `verify_R7.py` (exact enumeration, symbolic identities, multi-target $\mu_{nm}$, $C^2$ coupling, and $\Omega_N$ tail checks).
- `verification/paper3_visml/` — `verify_V1.py` through `verify_V4b.py` (Hoeffding/ANOVA checks, exact PSK/QAM enumerations, $O(N^3)$ collapsed evaluator, 416-run global landscape audit, and polynomial elimination certificates).

Requirements: Python 3.10+, `numpy`, `scipy`, `sympy` (plus `cvxpy` for the Paper 1 finite-SNR frontier and SDP scripts).

---

## 4. Disclosure of AI and Computational Assistance

These manuscripts were developed under a human-led, human–AI collaborative research workflow: core research ideas, problem formulations, proof strategies, and final mathematical audits were directed by the author, with AI systems, Python/SymPy/CVXPY scripts, and Lean 4.35.0 used to assist in symbolic algebra, adversarial review, numerical experiments, and formal verification of the algebraic backbone.
