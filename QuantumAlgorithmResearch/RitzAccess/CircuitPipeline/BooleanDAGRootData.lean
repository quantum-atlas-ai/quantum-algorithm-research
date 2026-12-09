/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDotData
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGConditionalSubtractData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

open Qatlib.Foundations.PureStateMath


namespace QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
set_option autoImplicit false

structure BooleanDAGRootState (w k : ℕ) where
  nodes : ℕ
  graph : BooleanDAG (2*w) nodes
  output : Fin k → Fin (2*w+nodes)
  zero : Fin (2*w+nodes)
  one : Fin (2*w+nodes)

def booleanRootApprox (A D : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let r := booleanRootApprox A D i
    if (2*r+1)^2*D ≤ A*2^(2*(i+1)) then 2*r+1 else 2*r

def booleanRootPair {α : Type*} (w : ℕ) (a b : Fin w → α) : Fin (2*w) → α :=
  fun j => if hj : j.val < w then a ⟨j.val,hj⟩ else b ⟨j.val-w,by have := j.isLt; omega⟩

def booleanRootMul (w : ℕ) : BooleanDAGWord (2*w) (2*w) :=
  let p := booleanWordMulProgram w
  ⟨p.nodes,p.graph,booleanWordMulSelect w,p.zero⟩

def booleanRootStart (w : ℕ) : BooleanDAGRootState w 0 :=
  ⟨2,((.nil : BooleanDAG (2*w) 0).snoc (.constant false)).snoc (.constant true),
    Fin.elim0,⟨2*w,by omega⟩,⟨2*w+1,by omega⟩⟩

def booleanRootCandidate (w i : ℕ) (p : BooleanDAGRootState w i) : Fin (i+1) → Fin (2*w+p.nodes) :=
  Fin.cons p.one p.output

def booleanRootSquare (w i : ℕ) (p : BooleanDAGRootState w i) : BooleanDAGWord (2*w) (2*(i+1)) :=
  booleanDAGAppendWord p.graph (booleanRootPair (i+1) (booleanRootCandidate w i p) (booleanRootCandidate w i p))
    (booleanRootMul (i+1))

def booleanRootProductWidth (w i : ℕ) : ℕ := max (2*(i+1)) w

def booleanRootSquarePad (w i : ℕ) (p : BooleanDAGRootState w i) :
    Fin (booleanRootProductWidth w i) → Fin (2*w+(booleanRootSquare w i p).nodes) :=
  fun j => if hj : j.val < 2*(i+1) then (booleanRootSquare w i p).output ⟨j.val,by omega⟩
    else Fin.castLE (by change 2*w+p.nodes ≤ 2*w+(p.nodes+(booleanWordMulProgram (i+1)).nodes); omega) p.zero

def booleanRootDivisorPad (w i : ℕ) (p : BooleanDAGRootState w i) :
    Fin (booleanRootProductWidth w i) → Fin (2*w+(booleanRootSquare w i p).nodes) :=
  fun j => if hj : j.val < w then ⟨w+j.val,by omega⟩
    else Fin.castLE (by change 2*w+p.nodes ≤ 2*w+(p.nodes+(booleanWordMulProgram (i+1)).nodes); omega) p.zero

def booleanRootProduct (w i : ℕ) (p : BooleanDAGRootState w i) :
    BooleanDAGWord (2*w) (2*booleanRootProductWidth w i) :=
  booleanDAGAppendWord (booleanRootSquare w i p).graph
    (booleanRootPair (booleanRootProductWidth w i) (booleanRootSquarePad w i p) (booleanRootDivisorPad w i p))
    (booleanRootMul (booleanRootProductWidth w i))

def booleanRootCompareWidth (w i : ℕ) : ℕ := max (2*booleanRootProductWidth w i) (w+2*(i+1))

def booleanRootProductPad (w i : ℕ) (p : BooleanDAGRootState w i) :
    Fin (booleanRootCompareWidth w i) → Fin (2*w+(booleanRootProduct w i p).nodes) :=
  fun j => if hj : j.val < 2*booleanRootProductWidth w i then
      (booleanRootProduct w i p).output ⟨j.val,by omega⟩
    else Fin.castLE (by
      change 2*w+p.nodes ≤ 2*w+(p.nodes+(booleanWordMulProgram (i+1)).nodes+
        (booleanWordMulProgram (booleanRootProductWidth w i)).nodes)
      omega) p.zero

def booleanRootTargetPad (w i : ℕ) (p : BooleanDAGRootState w i) :
    Fin (booleanRootCompareWidth w i) → Fin (2*w+(booleanRootProduct w i p).nodes) :=
  fun j => if hj : 2*(i+1) ≤ j.val ∧ j.val < 2*(i+1)+w then ⟨j.val-2*(i+1),by omega⟩
    else Fin.castLE (by
      change 2*w+p.nodes ≤ 2*w+(p.nodes+(booleanWordMulProgram (i+1)).nodes+
        (booleanWordMulProgram (booleanRootProductWidth w i)).nodes)
      omega) p.zero

def booleanRootCompareSource (w i : ℕ) (p : BooleanDAGRootState w i) :
    Fin (2*booleanRootCompareWidth w i) → Fin (2*w+(booleanRootProduct w i p).nodes) :=
  booleanRootPair (booleanRootCompareWidth w i) (booleanRootTargetPad w i p) (booleanRootProductPad w i p)

def booleanRootRound (w i : ℕ) (p : BooleanDAGRootState w i) : BooleanDAGRootState w (i+1) :=
  let c := booleanRootCompareWidth w i
  let q := booleanRootProduct w i p
  let r := booleanRootCompareSource w i p
  let n := 7*c+1+3*c+1
  let g := booleanDAGSplice q.graph r (booleanWordCondSubDAG c)
  let lift : Fin (2*w+p.nodes) → Fin (2*w+(q.nodes+n)) := Fin.castLE (by
    change 2*w+p.nodes ≤ 2*w+(p.nodes+(booleanWordMulProgram (i+1)).nodes+
      (booleanWordMulProgram (booleanRootProductWidth w i)).nodes+n)
    omega)
  ⟨q.nodes+n,g,
    Fin.cons (booleanSpliceSource r (booleanWordCondSubSelect c (Fin.last c))) (fun j => lift (p.output j)),
    lift p.zero,lift p.one⟩

def booleanRootPrefix (w : ℕ) : (k : ℕ) → BooleanDAGRootState w k
  | 0 => booleanRootStart w
  | i+1 => booleanRootRound w i (booleanRootPrefix w i)

def booleanRootProgram (w k : ℕ) : BooleanDAGWord (2*w) k :=
  let p := booleanRootPrefix w k
  ⟨p.nodes,p.graph,p.output,p.zero⟩

def booleanRootResult (w k : ℕ) (x : Reg (2*w)) : Reg k :=
  let p := booleanRootProgram w k
  fun j => booleanDAGValue p.graph x (p.output j)

end QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
