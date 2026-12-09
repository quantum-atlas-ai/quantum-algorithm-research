import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FormedQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Actual all-frequency Ritz forming with bit-driven coarse dispatch

Initial coefficient words, real frequency labels and entry bits are inputs.
Both quotient branches and the selecting flag are computed by the shared graph.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
set_option autoImplicit false

def q1FormedEntryBits (i k : Fin 2 × Fin 2) : Reg 4 := fun j =>
  if j.val=0 then decide (i.1=1) else if j.val=1 then decide (i.2=1)
  else if j.val=2 then decide (k.1=1) else decide (k.2=1)

def q1AllFormedQuotientInput (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ)
    (i k : Fin 2 × Fin 2) : Reg (booleanWordCoarseInputWidth N.size (q1AngleFormingWidth N B d)) :=
  let w := q1AngleFormingWidth N B d
  let L := q1AngleRitzLiftScan N j l B
  let P := q1AnglePipelineInverseScan N j l B d
  booleanWordCoarseInput N.size w (q1FormedQuotientInput w L.denominator L.entries P.entries i k)
    (booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val))
    (q1FormedEntryBits i k)

def q1AllFormedQuotientKernel (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ)
    (i k : Fin 2 × Fin 2) : ℤ :=
  booleanWordCoarseValue N.size (q1AngleFormingWidth N B d) b d (q1AllFormedQuotientInput N j l B d i k)

def q1AllFormedCoarseFlag (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ)
    (i k : Fin 2 × Fin 2) : Bool :=
  booleanWordCoarseFlag N.size (q1AngleFormingWidth N B d) b d (q1AllFormedQuotientInput N j l B d i k)

end QuantumAlgorithmResearch.RitzQuantumAccess
