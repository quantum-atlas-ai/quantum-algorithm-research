import QuantumAlgorithmResearch.DenseHistory.PaidAEMedian
import QuantumAlgorithmResearch.DenseHistory.PauliClockThreeAEInputs
import QuantumAlgorithmResearch.DenseHistory.PaidThreeWordProduct
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QueryComplexity.Amplification
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Native fresh executions and confidence amplification. Events sum all work
bits; a reference iid law or reset operation is never a premise. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryPaidAEConfidenceRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory TaylorFiniteInstructions
open scoped BigOperators Matrix.Norms.L2Operator

example {N : ℕ} (L : ℕ) (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) :
    PaidFreshWordProduct.output L w=
      relabelState (PaidFreshWordProduct.blockEquiv L N).symm
        (PiTensorState (fun _ : Fin L => PaidFreshWordProduct.singleOutput w)) :=
  PaidFreshWordProduct.output_product L w hw

-- Zero repetitions and zero-width blocks use the same finite constructor.
example {N : ℕ} (w : List (Instruction N)) :
    PaidFreshWordProduct.instructions 0 w=[] := rfl

example (L : ℕ) : PaidFreshWordProduct.instructions L ([] : List (Instruction 0))=[] := by
  simp [PaidFreshWordProduct.instructions,PaidFreshWordProduct.onBlocks,
    TaylorInstructionEmbedding.renameWord]

-- The actual measured bitstring is decoded and sorted by rational arithmetic.
example (x : PauliClockAEStatistics.Input) (w ε η : ℚ)
    (hP : reflectionLegal (x.Pprep.map interpret)) (hη : 0<η) :
    MeasureProb
      (PaidAEMedian.output x (PauliClockAEParameters.counterBits w ε)
        (PaidAEMedian.confidenceRounds η))
      (Finset.univ.filter (fun z =>
        PaidAEMedian.radius x (PauliClockAEParameters.counterBits w ε)
            (PauliClockAEParameters.decoderBits w ε) <
          |(PaidAEMedian.confidenceEstimate x (PauliClockAEParameters.counterBits w ε)
              (PauliClockAEParameters.decoderBits w ε) η z:ℝ)-
            PaidAEMedian.center x|)) ≤ (η:ℝ) :=
  PaidAEMedian.confidence_failure x _ _ (PauliClockAEParameters.counterBits_positive w ε) hP η hη

example (ε : ℚ) :
    PauliClockAEParameters.counterBits 0 ε=1 ∧ PauliClockAEParameters.decoderBits 0 ε=0 :=
  ⟨PauliClockAEParameters.counterBits_zero ε,PauliClockAEParameters.decoderBits_zero ε⟩

-- The three tables retain their own actual widths and signal words.
example (p : PauliClockThreeAEInputs.Parameters)
    (hP : reflectionLegal (p.Pprep.map interpret)) (hd : Odd p.d)
    (hg : 0 ≤ p.g) (hS : 0 ≤ p.S) (hT : 0 ≤ p.T) (hε : 0<p.ε) :
    PauliClockThreeAEInputs.radiusSum p+
      |PauliClockThreeAEInputs.clockCombination p-
        PauliClockThreeReadout.idealCombination p.R p.q p.m p.d p.h p.J p.Pprep (p.g:ℝ) p.S p.T| ≤
      3*(p.ε:ℝ)/8 :=
  PauliClockThreeAEInputs.radius_plus_threshold_budget p hP hd hg hS hT hε

end QuantumAlgorithmResearchTests.DenseHistoryPaidAEConfidenceRegression
