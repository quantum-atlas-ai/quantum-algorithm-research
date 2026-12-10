import QuantumAlgorithmResearch.DenseHistory.BinaryClockPurifier
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover
import QuantumAlgorithmResearch.DenseHistory.ProjectorSuccessFlag
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Physical original-H target on arbitrary entangled purifier input; a
genuinely queried one-word preparation with exact Grover sign; and the whole
ancilla-zero event transported to one fresh flag without conditioning. -/
set_option autoImplicit false

noncomputable section
namespace QuantumAlgorithmResearchTests.DenseHistoryPhysicalOracleRegression

open Matrix Qatlib
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical Kronecker Matrix.Norms.L2Operator

section Physical

variable {W I E : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  [Fintype E] [DecidableEq E]

noncomputable local instance executionDecidableEq (q : ℕ) :
    DecidableEq (BinaryClockSingleCU.New q W) := BinaryClockSingleCU.newDecidableEq q W

example (q k : ℕ) (α T : ℚ) (hα : 0 < α)
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (U : Matrix W W ℂ) (F : Matrix W I ℂ)
    (h : ProjectedUnitaryEncoding
      (((((α : ℝ)⁻¹ : ℝ) : ℂ)) • H) U F F)
    (Ψ : Qatlib.Foundations.PureStateMath.QState ((Reg q × I) × E)) :
    ‖toEuclidean_fromVec
      (evaluate (BinaryClockPurifier.oracle q U)
          (BinaryClockPurifier.instructions q F α T k) *ᵥ
          (BinaryClockPurifier.initialFrame q F *ᵥ Ψ) -
        BinaryClockPurifier.initialFrame q F *ᵥ
          ((Qatlib.Concepts.BlockEncoding.LCU.select (fun clock : Reg q => HamiltonianEvolution H
            ((T * FilteredEvolution.Clock.rationalMidpoint (2 ^ q)
              (FilteredEvolution.Clock.clockLabel q clock) : ℚ) : ℝ)) ⊗ₖ
              (1 : Matrix E E ℂ)) *ᵥ Ψ))‖ ≤
      (((q + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) * ‖toEuclidean_fromVec Ψ‖ :=
  BinaryClockPurifier.full_output_error q α T k H U F hα hH h Ψ

example (α : ℚ) (hα : 0 < α) (H : Matrix I I ℂ)
    (U : Matrix W W ℂ) (F : Matrix W I ℂ)
    (h : ProjectedUnitaryEncoding (((((α : ℝ)⁻¹ : ℝ) : ℂ)) • H) U F F) :
    ‖H‖ ≤ (α : ℝ) :=
  BinaryClockPhysicalTime.source_norm_le α H U F hα h

end Physical

section Grover

variable {H : Type} [Fintype H] [DecidableEq H]

/-- An unknown preparation is genuinely queried; the target contains its
full positive seed reflection rather than an opposite-sign replacement. -/
example (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (seed : H) (S : Finset H) :
    evaluate (parallelOracle (J := Bool) U)
      (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover.instructions [.forward] seed S) =
      controlOracle ((U * ((2 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket seed) - 1) * Uᴴ) *
        preparedMark S) := by
  have hw : WellFormedAdjointCircuit ([.forward] : List (AdjointStep H)) := by
    simp [Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.forward_cons_iff]
  simpa only [evaluate, instructionMatrix, Matrix.mul_one,
    preparedAAIterate, ReflectionAbout,
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover.seedReflection] using
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover.evaluate_instructions U [.forward] seed S hU hw

example (seed : H) (S : Finset H) :
    adjointQueryCount (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover.instructions [.forward] seed S) = 2 ∧
      adjointGateCount (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover.instructions [.forward] seed S) = 2 := by
  simpa only [adjointQueryCount, adjointGateCount] using
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover.counts ([.forward] : List (AdjointStep H)) seed S

end Grover

example {S : Type} [Fintype S] [DecidableEq S] (m : ℕ)
    (W : Matrix (Bool × (Reg m × S)) (Bool × (Reg m × S)) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg m × S)) :
    Qatlib.Foundations.PureStateMath.MeasureProb
      (evaluate W (ProjectorSuccessFlag.word m) *ᵥ (encodingFiber false *ᵥ ψ))
      {z | z.1 = false} = Qatlib.Foundations.PureStateMath.MeasureProb ψ {z | z.1 = ZeroStr m} :=
  ProjectorSuccessFlag.whole_born m W ψ

end QuantumAlgorithmResearchTests.DenseHistoryPhysicalOracleRegression
