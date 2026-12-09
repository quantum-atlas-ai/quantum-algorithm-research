import QuantumAlgorithmResearch.DenseHistory.PaidAEProgram
import QuantumAlgorithmResearch.DenseHistory.PauliClockAEStatistics
import QuantumAlgorithmResearch.DenseHistory.PauliClockReadoutPrecision
import QuantumAlgorithmResearch.DenseHistory.PaidAEPhysicalStatistics
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Whole-register AE execution bounds. No reset or clean-old-state premise
is inserted between the actual controlled words. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryPaidAEProgramRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory TaylorFiniteInstructions
open FiniteKnownControlWord
open scoped Matrix.Norms.L2Operator

example (h D : ℕ) (A : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (A.map interpret))
    (ψ : QState (PaidAECommonFrame.Logical h D)) :
    ‖toEuclidean_fromVec
      (matrix (PaidAEProgram.instructions h D A r kF bPhi bA)*ᵥ
          (PaidAECommonFrame.frame h D*ᵥψ)-
        PaidAECommonFrame.frame h D*ᵥ(PaidAEProgram.target h D A r*ᵥψ))‖ ≤
      (2*((2^h-1:ℕ):ℝ)*PaidAEProgram.controlError A bA+
        2*PaidAEProgram.fourierError h kF bPhi)*‖toEuclidean_fromVec ψ‖ :=
  PaidAEProgram.output_error h D A r kF bPhi bA hA ψ

-- The inverse uses the same initialization image and pays for the whole word.
example (h D : ℕ) (A : List (Instruction D)) (r : Fin D)
    (kF bPhi bA : ℕ) (hA : reflectionLegal (A.map interpret)) :
    ‖matrix (PaidAEProgram.inverseInstructions h D A r kF bPhi bA)*
        PaidAECommonFrame.frame h D-
      PaidAECommonFrame.frame h D*(PaidAEProgram.target h D A r)ᴴ‖ ≤
      PaidAEProgram.errorBudget h A kF bPhi bA :=
  PaidAEProgram.inverse_operator_error h D A r kF bPhi bA hA

-- A zero-bit counter still executes one unconditional A, with an actual
-- readout address. A Fin 0 readout is never manufactured.
example (D : ℕ) (A : List (Instruction D)) (r : Fin D) (kF bPhi bA : ℕ) :
    PaidAEProgram.instructions 0 D A r kF bPhi bA=
      PaidAEInitializationContext.instructions 0 D A :=
  PaidAEProgram.instructions_zero_counter D A r kF bPhi bA

-- This is a Born probability of the executed native word from its complete
-- physical zero input. All unmeasured work is summed, including leakage.
example (x : PauliClockAEStatistics.Input)
    (hP : reflectionLegal (x.Pprep.map interpret)) (h kdec : ℕ) (hh : 1 ≤ h) :
    MeasureProb (PaidAEPhysicalStatistics.clockOutput x h)
      (Finset.univ.filter (fun z =>
        |(PaidAEPhysicalStatistics.signedEstimate x h kdec z:ℝ)-
          PauliClockAEStatistics.clockSignal x| ≤
            PauliClockAEStatistics.radius x (2^h) kdec)) ≥ 3/4 :=
  PaidAEPhysicalStatistics.signed_clockSignal_three_quarters x hP h kdec hh

example (h D : ℕ) (A : List (Instruction D)) :
    PaidAEProgram.errorBudget h A (PaidAEPrecision.kF h) (PaidAEPrecision.bPhi h)
      (PaidAEPrecision.bA h A) ≤ 1/64 := PaidAEPrecision.errorBudget_le h A

end QuantumAlgorithmResearchTests.DenseHistoryPaidAEProgramRegression
