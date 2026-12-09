import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiftTableData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RawTableData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# One graph produces L/K and consumes them in the full table threshold circuit

Only the original scalar words, nine W words, frequency and entry bits are
supplied. The lift outputs remain selectors of the same shared graph.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

def q1LiftThresholdWordWidth (w q d : ℕ) : ℕ := max (q1LiftTableWidth w q) (d+1)
def q1LiftThresholdInputWidth (n w q d : ℕ) : ℕ :=
  4*(w+1)+9*(q1LiftThresholdWordWidth w q d+1)+2*n+4

def q1LiftThresholdPrefix (n w q d : ℕ) :
    BooleanDAGWord (q1LiftThresholdInputWidth n w q d) (13*(q1LiftTableWidth w q+1)) :=
  booleanDAGAppendWord (.nil : BooleanDAG (q1LiftThresholdInputWidth n w q d) 0)
    (fun j => ⟨j.val,by have := j.isLt; dsimp [q1LiftThresholdInputWidth]; omega⟩) (q1LiftTableProgram w q)

def q1LiftThresholdWordSelect (n w q d : ℕ) (s : Fin 13) :
    Fin (q1LiftThresholdWordWidth w q d+1) →
      Fin (q1LiftThresholdInputWidth n w q d+(q1LiftThresholdPrefix n w q d).nodes) :=
  let p := q1LiftThresholdPrefix n w q d
  let U := q1LiftTableWidth w q
  let v := q1LiftThresholdWordWidth w q d
  booleanSignedWordPadTo U v (Nat.le_max_left _ _) p.zero
    (fun j => p.output ⟨s.val*(U+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩)

def q1LiftThresholdSources (n w q d : ℕ) :
    Fin (booleanTableThresholdInputWidth n (q1LiftThresholdWordWidth w q d)) →
      Fin (q1LiftThresholdInputWidth n w q d+(q1LiftThresholdPrefix n w q d).nodes) :=
  let v := q1LiftThresholdWordWidth w q d
  let M := q1LiftThresholdInputWidth n w q d
  let p := q1LiftThresholdPrefix n w q d
  fun j => if hj : j.val < 12*(v+1) then
      q1LiftThresholdWordSelect n w q d
        ⟨j.val/(v+1),by have := (Nat.div_lt_iff_lt_mul (by omega : 0 < v+1)).mpr hj; omega⟩
        ⟨j.val%(v+1),Nat.mod_lt _ (by omega)⟩
    else if hk : j.val < 21*(v+1) then
      ⟨4*(w+1)+(j.val-12*(v+1)),by dsimp [M,q1LiftThresholdInputWidth]; omega⟩
    else if hl : j.val < 22*(v+1) then
      q1LiftThresholdWordSelect n w q d 12 ⟨j.val-21*(v+1),by omega⟩
    else ⟨4*(w+1)+9*(v+1)+(j.val-22*(v+1)),by
      have := j.isLt; dsimp only [booleanTableThresholdInputWidth] at this
      dsimp only [M,q1LiftThresholdInputWidth]; omega⟩

def q1LiftThresholdProgram (n w q b d : ℕ) : BooleanDAGWord (q1LiftThresholdInputWidth n w q d) (b+6) :=
  booleanDAGAppendWord (q1LiftThresholdPrefix n w q d).graph (q1LiftThresholdSources n w q d)
    (booleanTableThresholdProgram n (q1LiftThresholdWordWidth w q d) b d)

def q1LiftThresholdScalars (n w q d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) : Reg (4*(w+1)) :=
  fun j => x ⟨j.val,by have := j.isLt; dsimp only [q1LiftThresholdInputWidth]; omega⟩
def q1LiftThresholdW (n w q d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) :
    Reg (9*(q1LiftThresholdWordWidth w q d+1)) :=
  fun j => x ⟨4*(w+1)+j.val,by have := j.isLt; dsimp only [q1LiftThresholdInputWidth]; omega⟩
def q1LiftThresholdFrequency (n w q d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) : Reg (2*n) :=
  fun j => x ⟨4*(w+1)+9*(q1LiftThresholdWordWidth w q d+1)+j.val,by
    have := j.isLt; dsimp only [q1LiftThresholdInputWidth]; omega⟩
def q1LiftThresholdEntry (n w q d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) : Reg 4 :=
  fun j => x ⟨4*(w+1)+9*(q1LiftThresholdWordWidth w q d+1)+2*n+j.val,by
    have := j.isLt; dsimp only [q1LiftThresholdInputWidth]; omega⟩

/-- A view of executed prefix outputs, not another encoding or production call. -/
def q1LiftProducedTable (n w q d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) :
    Reg (22*(q1LiftThresholdWordWidth w q d+1)) :=
  let U := q1LiftTableWidth w q
  let v := q1LiftThresholdWordWidth w q d
  let bits := q1LiftTableResult w q (q1LiftThresholdScalars n w q d x)
  let word (s : Fin 13) := booleanSignedWordPadTo U v (Nat.le_max_left _ _) false
    (fun j => bits ⟨s.val*(U+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩)
  fun j => if hj : j.val < 12*(v+1) then
      word ⟨j.val/(v+1),by have := (Nat.div_lt_iff_lt_mul (by omega : 0 < v+1)).mpr hj; omega⟩
        ⟨j.val%(v+1),Nat.mod_lt _ (by omega)⟩
    else if hk : j.val < 21*(v+1) then q1LiftThresholdW n w q d x ⟨j.val-12*(v+1),by omega⟩
    else word 12 ⟨j.val-21*(v+1),by have := j.isLt; omega⟩

def q1LiftThresholdResult (n w q b d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) : Reg (b+6) :=
  fun j => booleanDAGValue (q1LiftThresholdProgram n w q b d).graph x ((q1LiftThresholdProgram n w q b d).output j)

end QuantumAlgorithmResearch.RitzQuantumAccess
