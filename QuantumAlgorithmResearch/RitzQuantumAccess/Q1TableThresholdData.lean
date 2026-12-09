import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGTableThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FormedThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMeanData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# A single initial Ritz coefficient table for all row/column labels

Only the original full L/W/K table is encoded at the boundary. The row and
column labels feed actual muxes, not a classical selection of initial words.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

def q1FormingTableCoefficients (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (s : Fin 22) : ℤ :=
  if hs : s.val < 12 then
    L (⟨(s.val/3)/2,by omega⟩,⟨(s.val/3)%2,Nat.mod_lt _ (by decide)⟩)
      ⟨s.val%3,Nat.mod_lt _ (by decide)⟩
  else if ht : s.val < 21 then W ⟨(s.val-12)/3,by omega⟩ ⟨(s.val-12)%3,Nat.mod_lt _ (by decide)⟩
  else K

def q1FormingTableInput (w : ℕ) (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) : Reg (22*(w+1)) := fun j =>
  let s : Fin 22 := ⟨j.val/(w+1),by
    have := j.isLt
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < w+1)).mpr (by omega)⟩
  let t : Fin (w+1) := ⟨j.val%(w+1),Nat.mod_lt _ (by omega)⟩
  (Fin.snoc (booleanWordEncode w (q1FormingTableCoefficients K L W s).natAbs)
    (decide (q1FormingTableCoefficients K L W s < 0)) : Reg (w+1)) t

def q1AllTableThresholdInput (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ)
    (i k : Fin 2 × Fin 2) : Reg (booleanTableThresholdInputWidth N.size (q1AngleFormingWidth N B d)) :=
  let w := q1AngleFormingWidth N B d
  let L := q1AngleRitzLiftScan N j l B
  let P := q1AnglePipelineInverseScan N j l B d
  booleanTableThresholdInput N.size w (q1FormingTableInput w L.denominator L.entries P.entries)
    (booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val))
    (q1FormedEntryBits i k)

def q1AllTableThresholdWord (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ)
    (i k : Fin 2 × Fin 2) : Reg (b+6) :=
  booleanTableThresholdResult N.size (q1AngleFormingWidth N B d) b d
    (q1AllTableThresholdInput N j l B d i k)

end QuantumAlgorithmResearch.RitzQuantumAccess
