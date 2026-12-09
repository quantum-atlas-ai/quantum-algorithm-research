/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

open Qatlib.Foundations.PureStateMath


namespace QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
set_option autoImplicit false

inductive BooleanSignedExpr (r : ℕ) where
  | input : Fin r → BooleanSignedExpr r
  | pow2 : ℕ → BooleanSignedExpr r
  | neg : BooleanSignedExpr r → BooleanSignedExpr r
  | add : BooleanSignedExpr r → BooleanSignedExpr r → BooleanSignedExpr r
  | mul : BooleanSignedExpr r → BooleanSignedExpr r → BooleanSignedExpr r
  | shift : BooleanSignedExpr r → ℕ → BooleanSignedExpr r
  | ratio : BooleanSignedExpr r → BooleanSignedExpr r → BooleanSignedExpr r

def booleanSignedExprWidth {r : ℕ} (w : ℕ) : BooleanSignedExpr r → ℕ
  | .input _ => w
  | .pow2 q => q+1
  | .neg a => booleanSignedExprWidth w a
  | .add a b => max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)+1
  | .mul a b => 2*max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)
  | .shift a q => booleanSignedExprWidth w a+q
  | .ratio a b => max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)+2

def booleanSignedRatio (a b : ℤ) : ℤ :=
  (if b<0 then -a else a)/(b.natAbs:ℤ)

def booleanSignedExprEval {r : ℕ} (x : Fin r → ℤ) : BooleanSignedExpr r → ℤ
  | .input i => x i
  | .pow2 q => (2:ℤ)^q
  | .neg a => -booleanSignedExprEval x a
  | .add a b => booleanSignedExprEval x a+booleanSignedExprEval x b
  | .mul a b => booleanSignedExprEval x a*booleanSignedExprEval x b
  | .shift a q => (2:ℤ)^q*booleanSignedExprEval x a
  | .ratio a b => booleanSignedRatio (booleanSignedExprEval x a) (booleanSignedExprEval x b)

def booleanWordSignedRatioProgram (w : ℕ) : BooleanDAGWord (2*w+2) (w+3) :=
  let g : BooleanDAG (2*w+2) 1 := .snoc .nil (.xor ⟨2*w,by omega⟩ ⟨2*w+1,by omega⟩)
  booleanDAGAppendWord g
    (fun j => if hj : j.val < 2*w then ⟨j.val,by omega⟩ else ⟨2*w+2,by omega⟩)
    (booleanWordSignedDivProgram w)

def booleanSignedProgramBinary {M a b o : ℕ} (p : BooleanDAGWord M (a+1))
    (q : BooleanDAGWord M (b+1)) (h : BooleanDAGWord (2*max a b+2) (o+1)) : BooleanDAGWord M (o+1) :=
  let t := booleanDAGAppendWord p.graph (fun j => ⟨j.val,by have := j.isLt; omega⟩) q
  let A : Fin (a+1) → Fin (M+t.nodes) := fun j =>
    Fin.castLE (by change M+p.nodes ≤ M+(p.nodes+q.nodes); omega) (p.output j)
  let B := t.output
  let A' := booleanSignedWordPadTo a (max a b) (Nat.le_max_left _ _) t.zero A
  let B' := booleanSignedWordPadTo b (max a b) (Nat.le_max_right _ _) t.zero B
  let u := booleanDAGAppendWord t.graph (booleanSignedPairSelect (max a b) A' B') h
  ⟨u.nodes,u.graph,u.output,
    Fin.castLE (by change M+p.nodes ≤ M+(p.nodes+q.nodes+h.nodes); omega) p.zero⟩

def booleanSignedExprProgram {r : ℕ} (w : ℕ) : (e : BooleanSignedExpr r) →
    BooleanDAGWord (r*(w+1)) (booleanSignedExprWidth w e+1)
  | .input i =>
    ⟨1,.snoc .nil (.constant false),
      (fun j => ⟨i.val*(w+1)+j.val,by have := i.isLt; have hj : j.val < w+1 := j.isLt; nlinarith⟩),
      ⟨r*(w+1),by omega⟩⟩
  | .pow2 q =>
    ⟨2,(.snoc (.snoc .nil (.constant false)) (.constant true)),
      (fun j => if j.val=q then ⟨r*(w+1)+1,by omega⟩ else ⟨r*(w+1),by omega⟩),
      ⟨r*(w+1),by omega⟩⟩
  | .neg a =>
    let p := booleanSignedExprProgram w a
    let v := booleanSignedExprWidth w a
    ⟨p.nodes+1,p.graph.snoc (.neg (p.output (Fin.last v))),
      (fun j => if hj : j.val < v then Fin.castLE (by omega) (p.output (Fin.castSucc ⟨j.val,hj⟩))
        else ⟨r*(w+1)+p.nodes,by omega⟩),Fin.castLE (by omega) p.zero⟩
  | .add a b => booleanSignedProgramBinary (booleanSignedExprProgram w a) (booleanSignedExprProgram w b)
      (booleanWordSignedAddProgram (max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)))
  | .mul a b => booleanSignedProgramBinary (booleanSignedExprProgram w a) (booleanSignedExprProgram w b)
      (booleanWordSignedMulProgram (max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)))
  | .shift a q =>
    let p := booleanSignedExprProgram w a
    ⟨p.nodes,p.graph,booleanSignedWordShift (booleanSignedExprWidth w a) q p.zero p.output,p.zero⟩
  | .ratio a b => booleanSignedProgramBinary (booleanSignedExprProgram w a) (booleanSignedExprProgram w b)
      (booleanWordSignedRatioProgram (max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)))

def booleanSignedExprBudget {r : ℕ} (w : ℕ) : BooleanSignedExpr r → ℕ
  | .input _ => 1
  | .pow2 _ => 2
  | .neg a => booleanSignedExprBudget w a+1
  | .shift a _ => booleanSignedExprBudget w a
  | .add a b => booleanSignedExprBudget w a+booleanSignedExprBudget w b+
      31*max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)+12
  | .mul a b => booleanSignedExprBudget w a+booleanSignedExprBudget w b+
      11*(max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b))^2+
      max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)+2
  | .ratio a b => booleanSignedExprBudget w a+booleanSignedExprBudget w b+
      20*(max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b))^2+
      17*max (booleanSignedExprWidth w a) (booleanSignedExprWidth w b)+11

def booleanSignedExprSize {r : ℕ} : BooleanSignedExpr r → ℕ
  | .input _ => 1
  | .pow2 _ => 1
  | .neg a => booleanSignedExprSize a+1
  | .shift a _ => booleanSignedExprSize a+1
  | .add a b => booleanSignedExprSize a+booleanSignedExprSize b+1
  | .mul a b => booleanSignedExprSize a+booleanSignedExprSize b+1
  | .ratio a b => booleanSignedExprSize a+booleanSignedExprSize b+1

def booleanSignedExprInputValue {r : ℕ} (w : ℕ) (x : Reg (r*(w+1))) (i : Fin r) : ℤ :=
  let a : Reg (w+1) := fun j => x ⟨i.val*(w+1)+j.val,by have := i.isLt; have := j.isLt; nlinarith⟩
  booleanWordSignedValue w (fun j => a j.castSucc) (a (Fin.last w))

def booleanSignedExprResult {r : ℕ} (w : ℕ) (e : BooleanSignedExpr r) (x : Reg (r*(w+1))) :
    Reg (booleanSignedExprWidth w e+1) :=
  let p := booleanSignedExprProgram w e
  fun j => booleanDAGValue p.graph x (p.output j)

def booleanSignedExprValue {r : ℕ} (w : ℕ) (e : BooleanSignedExpr r) (x : Reg (r*(w+1))) : ℤ :=
  booleanWordSignedValue (booleanSignedExprWidth w e)
    (fun j => booleanSignedExprResult w e x j.castSucc)
    (booleanSignedExprResult w e x (Fin.last (booleanSignedExprWidth w e)))

end QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
