import Paper1_CPFreeComplete
import Paper2_RangingCRBComplete
import Paper3_VISMLComplete
import OFDMAllNSOSComplete
import OFDMCRBEndToEnd
import OFDMVISMLConjecture
import OFDMVISMLEndToEnd

/-!
The overlapping definitions below should reduce to the same Lean term.
Compile the seven imported modules first as described in README.md.
-/

-- OFDMAllNSOSComplete
example : OFDMISAC.Paper1.prefP = OFDMAllNSOSComplete.prefP := rfl
example : OFDMISAC.Paper1.evenE = OFDMAllNSOSComplete.evenE := rfl
example : OFDMISAC.Paper1.oddO = OFDMAllNSOSComplete.oddO := rfl
example : OFDMISAC.Paper1.dLag = OFDMAllNSOSComplete.dLag := rfl
example : OFDMISAC.Paper1.PLag = OFDMAllNSOSComplete.PLag := rfl
example : OFDMISAC.Paper1.QQuadLag = OFDMAllNSOSComplete.QQuadLag := rfl
example : OFDMISAC.Paper1.PNL = OFDMAllNSOSComplete.PNL := rfl
example : OFDMISAC.Paper1.aperiodicACF = OFDMAllNSOSComplete.aperiodicACF := rfl

-- OFDMCRBEndToEnd
example : OFDMISAC.Paper2.qpskRe = OFDMCRBEndToEnd.qpskRe := rfl
example : OFDMISAC.Paper2.qpskIm = OFDMCRBEndToEnd.qpskIm := rfl
example : OFDMISAC.Paper2.H4Int = OFDMCRBEndToEnd.H4Int := rfl
example : OFDMISAC.Paper2.QPSK4 = OFDMCRBEndToEnd.QPSK4 := rfl
example : OFDMISAC.Paper2.rowPow4 = OFDMCRBEndToEnd.rowPow4 := rfl
example : OFDMISAC.Paper2.w4Vec = OFDMCRBEndToEnd.w4Vec := rfl
example : OFDMISAC.Paper2.dS1_20 = OFDMCRBEndToEnd.dS1_20 := rfl
example : OFDMISAC.Paper2.dS2_100 = OFDMCRBEndToEnd.dS2_100 := rfl
example : OFDMISAC.Paper2.isUnperturbed = OFDMCRBEndToEnd.isUnperturbed := rfl
example : OFDMISAC.Paper2.isW1 = OFDMCRBEndToEnd.isW1 := rfl
example : OFDMISAC.Paper2.colNormGtOneCert = OFDMCRBEndToEnd.colNormGtOneCert := rfl
example : OFDMISAC.Paper2.sumFin4 = OFDMCRBEndToEnd.sumFin4 := rfl
example : OFDMISAC.Paper2.sumQPSK4 = OFDMCRBEndToEnd.sumQPSK4 := rfl

-- OFDMVISMLConjecture
example : OFDMISAC.Paper3.varH1OFDM = OFDMVISMLConjecture.varH1OFDM := rfl
example : OFDMISAC.Paper3.varH2CircOFDM = OFDMVISMLConjecture.varH2CircOFDM := rfl
example : OFDMISAC.Paper3.varH3OFDM = OFDMVISMLConjecture.varH3OFDM := rfl
example : OFDMISAC.Paper3.deltaPhasePlain = OFDMVISMLConjecture.deltaPhasePlain := rfl
example : OFDMISAC.Paper3.deltaPhaseRampEven = OFDMVISMLConjecture.deltaPhaseRampEven := rfl
example : OFDMISAC.Paper3.deltaPhaseRampOdd = OFDMVISMLConjecture.deltaPhaseRampOdd := rfl
example : OFDMISAC.Paper3.deltaElimThreshold = OFDMVISMLConjecture.deltaElimThreshold := rfl

-- OFDMVISMLEndToEnd
example : OFDMISAC.Paper3.mu4QAM = OFDMVISMLEndToEnd.mu4QAM := rfl
example : OFDMISAC.Paper3.mu6QAM = OFDMVISMLEndToEnd.mu6QAM := rfl
example : OFDMISAC.Paper3.mu8QAM = OFDMVISMLEndToEnd.mu8QAM := rfl
example : OFDMISAC.Paper3.qpskReR = OFDMVISMLEndToEnd.qpskReR := rfl
example : OFDMISAC.Paper3.qpskImR = OFDMVISMLEndToEnd.qpskImR := rfl
example : OFDMISAC.Paper3.qpskReZ = OFDMVISMLEndToEnd.qpskReZ := rfl
example : OFDMISAC.Paper3.qpskImZ = OFDMVISMLEndToEnd.qpskImZ := rfl
example : OFDMISAC.Paper3.sumFin4 = OFDMVISMLEndToEnd.sumFin4 := rfl
example : OFDMISAC.Paper3.WA_N2_OFDM_scaled16 = OFDMVISMLEndToEnd.WA_N2_OFDM_scaled16 := rfl
example : OFDMISAC.Paper3.WA_N2_SC = OFDMVISMLEndToEnd.WA_N2_SC := rfl
example : OFDMISAC.Paper3.WA_U3Star_scaled4 = OFDMVISMLEndToEnd.WA_U3Star_scaled4 := rfl
example : OFDMISAC.Paper3.sumQPSK3 = OFDMVISMLEndToEnd.sumQPSK3 := rfl
