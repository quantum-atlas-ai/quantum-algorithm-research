import QuantumAlgorithmResearch.RitzQuantumAccess.Q1DyadicScalarWordData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ScalarRitzThresholdData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Two original signed cosine words produce every scalar and W/L/K in one graph. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1DyadicScalarWordProgram q1ScalarRitzThresholdProgram

def q1CosScalarInputWidth (n w : ℕ) : ℕ := 2*(w+1)+2*n+4
def q1CosScalarWidth (w q : ℕ) : ℕ := q1DyadicScalarWordWidth w q q q
def q1CosScalarPrefix0 (n w q : ℕ) : BooleanDAGWord (q1CosScalarInputWidth n w) (3*(q1CosScalarWidth w q+1)) :=
  booleanDAGAppendWord (.nil : BooleanDAG (q1CosScalarInputWidth n w) 0)
    (fun j => ⟨j.val,by have := j.isLt; dsimp only [q1CosScalarInputWidth]; omega⟩)
    (q1DyadicScalarWordProgram w q q q)
def q1CosScalarPrefix (n w q : ℕ) : BooleanDAGWord (q1CosScalarInputWidth n w) (3*(q1CosScalarWidth w q+1)) :=
  booleanDAGAppendWord (q1CosScalarPrefix0 n w q).graph
    (fun j => ⟨w+1+j.val,by have := j.isLt; dsimp only [q1CosScalarInputWidth]; omega⟩)
    (q1DyadicScalarWordProgram w q q q)
def q1CosScalarSelect (n w q : ℕ) (s : Fin 6) :
    Fin (q1CosScalarWidth w q+1) → Fin (q1CosScalarInputWidth n w+(q1CosScalarPrefix n w q).nodes) :=
  let U := q1CosScalarWidth w q
  fun j =>
    let h : Fin (3*(U+1)) := ⟨(s.val/2)*(U+1)+j.val,by
      have hs : s.val/2 < 3 := by omega
      have hj := j.isLt
      dsimp only [U]
      nlinarith⟩
    if s.val%2=0 then Fin.castLE (by
      change q1CosScalarInputWidth n w+(q1CosScalarPrefix0 n w q).nodes ≤
        q1CosScalarInputWidth n w+((q1CosScalarPrefix0 n w q).nodes+(q1DyadicScalarWordProgram w q q q).nodes)
      omega) ((q1CosScalarPrefix0 n w q).output h)
    else (q1CosScalarPrefix n w q).output h

def q1CosScalarSource (n w q : ℕ) :
    Fin (q1ScalarRitzInputWidth n (q1CosScalarWidth w q)) →
      Fin (q1CosScalarInputWidth n w+(q1CosScalarPrefix n w q).nodes) :=
  let U := q1CosScalarWidth w q
  fun j => if hj : j.val < 6*(U+1) then
    q1CosScalarSelect n w q ⟨j.val/(U+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr hj⟩
      ⟨j.val%(U+1),Nat.mod_lt _ (by omega)⟩
  else ⟨2*(w+1)+(j.val-6*(U+1)),by
    have h := j.isLt
    change j.val < 6*(U+1)+2*n+4 at h
    change 2*(w+1)+(j.val-6*(U+1)) < 2*(w+1)+2*n+4+(q1CosScalarPrefix n w q).nodes
    omega⟩
def q1CosScalarThresholdProgram (n w q b d : ℕ) : BooleanDAGWord (q1CosScalarInputWidth n w) (b+6) :=
  booleanDAGAppendWord (q1CosScalarPrefix n w q).graph (q1CosScalarSource n w q)
    (q1ScalarRitzThresholdProgram n (q1CosScalarWidth w q) q b d)
def q1CosScalarIntermediateInput (n w q : ℕ) (x : Reg (q1CosScalarInputWidth n w)) :
    Reg (q1ScalarRitzInputWidth n (q1CosScalarWidth w q)) :=
  fun j => booleanDAGValue (q1CosScalarPrefix n w q).graph x (q1CosScalarSource n w q j)
def q1CosScalarThresholdResult (n w q b d : ℕ) (x : Reg (q1CosScalarInputWidth n w)) : Reg (b+6) :=
  let p := q1CosScalarThresholdProgram n w q b d
  fun j => booleanDAGValue p.graph x (p.output j)
def q1CosScalarRawCos (n w : ℕ) (x : Reg (q1CosScalarInputWidth n w)) (s : Fin 2) : Reg (w+1) :=
  fun j => x ⟨s.val*(w+1)+j.val,by have := s.isLt; have := j.isLt; dsimp only [q1CosScalarInputWidth]; nlinarith⟩
def q1CosScalarInputValue (n w : ℕ) (x : Reg (q1CosScalarInputWidth n w)) (s : Fin 2) : ℤ :=
  q1DyadicScalarInputValue w (q1CosScalarRawCos n w x s)
def q1CosScalarRawFrequency (n w : ℕ) (x : Reg (q1CosScalarInputWidth n w)) : Reg (2*n) :=
  fun j => x ⟨2*(w+1)+j.val,by have := j.isLt; dsimp only [q1CosScalarInputWidth]; omega⟩
def q1CosScalarRawEntry (n w : ℕ) (x : Reg (q1CosScalarInputWidth n w)) : Reg 4 :=
  fun j => x ⟨2*(w+1)+2*n+j.val,by have := j.isLt; dsimp only [q1CosScalarInputWidth]; omega⟩
def q1CosScalarNodeBound (n w q b d : ℕ) : ℕ :=
  let s := w+3*q+1
  let t := 32*s+q+d+1
  let V := b+d+260*t+6
  2*4194304*s^3+144128*(32*t+1)^2+1+40*V^2+68*V+242*(65*t)^2+954*(65*t)+22*(32*t)^2+33*(32*t)+6*n+821

end QuantumAlgorithmResearch.RitzQuantumAccess
