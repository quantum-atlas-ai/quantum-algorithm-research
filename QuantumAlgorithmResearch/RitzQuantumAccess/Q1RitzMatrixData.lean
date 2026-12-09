import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TableMatrixData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Supplied-table access to the retained Ritz correction block

The actual gate list is independent of frequency and entry labels. The frame
contains the original supplied coefficient table and frequency bits. Preparing
that table, Fourier coordinates and a full physical grid operator are separate.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

noncomputable def q1RitzMatrixWires (N B d b : ℕ) : ℕ :=
  q1ComputedMeanWires (booleanTableThresholdProgram N.size (q1AngleFormingWidth N B d) b d)

noncomputable def q1RitzMatrixFrame (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Matrix (Reg (q1RitzMatrixWires N B d b)) (Fin 2 × Fin 2) ℂ :=
  let w := q1AngleFormingWidth N B d
  let L := q1AngleRitzLiftScan N j l B
  let P := q1AnglePipelineInverseScan N j l B d
  q1TableMatrixFrame N.size w b d (q1FormingTableInput w L.denominator L.entries P.entries)
    (booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val))

noncomputable def q1RitzMatrixSteps (N B d b : ℕ) : List (ReflectionGate (q1RitzMatrixWires N B d b)) :=
  q1TableMatrixSteps N.size (q1AngleFormingWidth N B d) b d

noncomputable def q1RoundedRitzMatrix (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i k => ((((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k : ℝ)/(2:ℝ)^b : ℝ) : ℂ)

noncomputable def q1RitzMeshScale (N : ℕ) : ℝ := (1/((2*N:ℕ):ℝ))^2

end QuantumAlgorithmResearch.RitzQuantumAccess
