import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SchurInverseWordData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiftThresholdData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# One graph forms inverse and lift words before the Ritz threshold

The boundary contains six scalar words, frequency and four entry bits. Every
W/L/K selector is produced inside the shared graph; no intermediate is encoded.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1SchurInverseWordProgram q1SchurInverseWordsPrefix q1SchurInverseWordWidth

def q1ScalarRitzInputWidth (n w : ℕ) : ℕ := 6*(w+1)+2*n+4

def q1ScalarRitzLiftWidth (w q d : ℕ) : ℕ := max w (q1SchurInverseWordWidth w q d)
def q1ScalarRitzWordWidth (w q d : ℕ) : ℕ := q1LiftThresholdWordWidth (q1ScalarRitzLiftWidth w q d) q d

def q1ScalarRitzPrefix (n w q d : ℕ) :
    BooleanDAGWord (q1ScalarRitzInputWidth n w) (9*(q1SchurInverseWordWidth w q d+1)) :=
  booleanDAGAppendWord (.nil : BooleanDAG (q1ScalarRitzInputWidth n w) 0)
    (fun j => ⟨j.val,by have := j.isLt; dsimp only [q1ScalarRitzInputWidth]; omega⟩) (q1SchurInverseWordProgram w q d)

def q1ScalarRitzRawScalar (n w q d : ℕ) (s : Fin 6) :
    Fin (w+1) → Fin (q1ScalarRitzInputWidth n w+(q1ScalarRitzPrefix n w q d).nodes) := fun j =>
  ⟨s.val*(w+1)+j.val,by have := s.isLt; have := j.isLt; dsimp only [q1ScalarRitzInputWidth]; nlinarith⟩

def q1ScalarRitzScalarSelect (n w q d : ℕ) (s : Fin 4) :
    Fin (q1ScalarRitzLiftWidth w q d+1) → Fin (q1ScalarRitzInputWidth n w+(q1ScalarRitzPrefix n w q d).nodes) :=
  booleanSignedWordPadTo w (q1ScalarRitzLiftWidth w q d) (Nat.le_max_left _ _)
    (q1ScalarRitzPrefix n w q d).zero (q1ScalarRitzRawScalar n w q d ⟨s.val,by have := s.isLt; omega⟩)

def q1ScalarRitzWSelect (n w q d : ℕ) (s : Fin 9) :
    Fin (q1ScalarRitzWordWidth w q d+1) → Fin (q1ScalarRitzInputWidth n w+(q1ScalarRitzPrefix n w q d).nodes) :=
  let U := q1SchurInverseWordWidth w q d
  let W := q1ScalarRitzLiftWidth w q d
  let v := q1ScalarRitzWordWidth w q d
  let p := q1ScalarRitzPrefix n w q d
  let hw : U ≤ v := by
    have hU : U ≤ W := Nat.le_max_right _ _
    have hv : 2*W+q+1 ≤ v := Nat.le_max_left _ _
    omega
  booleanSignedWordPadTo U v hw p.zero
    (fun j => p.output ⟨s.val*(U+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩)

def q1ScalarRitzSource (n w q d : ℕ) :
    Fin (q1LiftThresholdInputWidth n (q1ScalarRitzLiftWidth w q d) q d) →
      Fin (q1ScalarRitzInputWidth n w+(q1ScalarRitzPrefix n w q d).nodes) :=
  let W := q1ScalarRitzLiftWidth w q d
  let v := q1ScalarRitzWordWidth w q d
  fun j => if hj : j.val < 4*(W+1) then
    q1ScalarRitzScalarSelect n w q d
      ⟨j.val/(W+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr hj⟩ ⟨j.val%(W+1),Nat.mod_lt _ (by omega)⟩
  else if hk : j.val < 4*(W+1)+9*(v+1) then
    let k := j.val-4*(W+1)
    have hkw : k < 9*(v+1) := by dsimp only [k]; omega
    q1ScalarRitzWSelect n w q d
      ⟨k/(v+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr hkw⟩ ⟨k%(v+1),Nat.mod_lt _ (by omega)⟩
  else ⟨6*(w+1)+(j.val-(4*(W+1)+9*(v+1))),by
    have h := j.isLt
    change j.val < 4*(W+1)+9*(v+1)+2*n+4 at h
    change 6*(w+1)+(j.val-(4*(W+1)+9*(v+1))) < 6*(w+1)+2*n+4+(q1ScalarRitzPrefix n w q d).nodes
    omega⟩

def q1ScalarRitzThresholdProgram (n w q b d : ℕ) : BooleanDAGWord (q1ScalarRitzInputWidth n w) (b+6) :=
  booleanDAGAppendWord (q1ScalarRitzPrefix n w q d).graph (q1ScalarRitzSource n w q d)
    (q1LiftThresholdProgram n (q1ScalarRitzLiftWidth w q d) q b d)

def q1ScalarRitzIntermediateInput (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) :
    Reg (q1LiftThresholdInputWidth n (q1ScalarRitzLiftWidth w q d) q d) :=
  fun j => booleanDAGValue (q1ScalarRitzPrefix n w q d).graph x (q1ScalarRitzSource n w q d j)

def q1ScalarRitzThresholdResult (n w q b d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) : Reg (b+6) :=
  let p := q1ScalarRitzThresholdProgram n w q b d
  fun j => booleanDAGValue p.graph x (p.output j)

def q1ScalarRitzRawInput (n w : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) : Reg (6*(w+1)) :=
  fun j => x ⟨j.val,by have := j.isLt; dsimp only [q1ScalarRitzInputWidth]; omega⟩

def q1ScalarRitzRawFrequency (n w : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) : Reg (2*n) :=
  fun j => x ⟨6*(w+1)+j.val,by have := j.isLt; dsimp only [q1ScalarRitzInputWidth]; omega⟩

def q1ScalarRitzRawEntry (n w : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) : Reg 4 :=
  fun j => x ⟨6*(w+1)+2*n+j.val,by have := j.isLt; dsimp only [q1ScalarRitzInputWidth]; omega⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
