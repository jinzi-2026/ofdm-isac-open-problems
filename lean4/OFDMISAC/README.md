# OFDM-ISAC companion proofs

These three files build on Xingyuan Zhou’s manuscripts and the [existing Lean certificates](../). Each file is self-contained apart from Mathlib. The namespaces keep the new declarations separate from the original eight modules.

| Manuscript | Entry point | What the statement covers |
| --- | --- | --- |
| [CP-free OFDM](../../papers/cp_free_ofdm_isac_paper.tex) | [Paper 1](Paper1_CPFreeComplete.lean) · `TS1_cp_free_ofdm_eisl_complete_resolution` | IDFT unitarity and attainment for the fourth-power objective, EISL comparisons for N ≥ 2, and a separate G = 1 inequality for N ≥ 3. |
| [Ranging CRB](../../papers/cp_ofdm_crb_conjecture1_paper.tex) | [Paper 2](Paper2_RangingCRBComplete.lean) · `TS2_ranging_crb_complete_dichotomy` | A two-ring moment bound, the N = 5 ratio 214/221, a mean-frequency bound and two conditional remainder estimates. |
| [VISML](../../papers/ofdm_visml_conjecture_paper.tex) | [Paper 3](Paper3_VISMLComplete.lean) · `TS3_ofdm_visml_complete_resolution` | A periodic variance inequality for QAM moments, a two-ring example, exact finite QPSK sums and phase comparisons with explicit dimension bounds. |

The theorem signatures specify the scope of the certificates. In Paper 2, the ordering and dispersion conditions are hypotheses. In Paper 3, the periodic variance is defined as an algebraic expression. Its probabilistic derivation remains in the manuscript. The three files do not certify every claim in the papers.

## Reproduce the checks

In a Mathlib checkout at `v4.35.0` with its matching Lean toolchain, set `ISAC` to the absolute path of this directory and run:

```sh
lake exe cache get
lake env lean "$ISAC/Paper1_CPFreeComplete.lean"
lake env lean "$ISAC/Paper2_RangingCRBComplete.lean"
lake env lean "$ISAC/Paper3_VISMLComplete.lean"
```

The files end with 20 `#print axioms` queries in total (8, 6 and 6). Check that each result contains only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and that Lean exits successfully.
