/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSelectFourData
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThresholdData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
set_option autoImplicit false

def booleanTableThresholdInputWidth (n w : ℕ) : ℕ := 22*(w+1)+2*n+4

def booleanTableSelectInputs (n w K : ℕ) (column : Bool) :
    Fin (4*(3*(w+1))+2) → Fin (booleanTableThresholdInputWidth n w+K) := fun j =>
  if hj : j.val < 4*(3*(w+1)) then ⟨j.val,by dsimp [booleanTableThresholdInputWidth]; omega⟩
  else ⟨22*(w+1)+2*n+(if column then 2 else 0)+(if j.val=4*(3*(w+1)) then 0 else 1),by
    dsimp only [booleanTableThresholdInputWidth]; split_ifs <;> omega⟩

def booleanTableSelectNodes (w : ℕ) : ℕ :=
  ((0+3*(3*(w+1)))+3*(3*(w+1)))+3*(3*(w+1))
def booleanTableRowNodes (w : ℕ) : ℕ := 0+booleanTableSelectNodes w
def booleanTableColumnNodes (w : ℕ) : ℕ := booleanTableRowNodes w+booleanTableSelectNodes w

def booleanTableRowDAG (n w : ℕ) :
    BooleanDAG (booleanTableThresholdInputWidth n w) (booleanTableRowNodes w) :=
  booleanDAGSplice .nil (booleanTableSelectInputs n w 0 false) (booleanSelectFourDAG (3*(w+1)))

def booleanTableColumnDAG (n w : ℕ) :
    BooleanDAG (booleanTableThresholdInputWidth n w) (booleanTableColumnNodes w) :=
  booleanDAGSplice (booleanTableRowDAG n w)
    (booleanTableSelectInputs n w (booleanTableRowNodes w) true) (booleanSelectFourDAG (3*(w+1)))

def booleanTableThresholdProgram (n w b d : ℕ) :
    BooleanDAGWord (booleanTableThresholdInputWidth n w) (b+6) :=
  let H := 3*(w+1)
  let K := booleanTableRowNodes w
  let C := booleanTableColumnNodes w
  let M := booleanTableThresholdInputWidth n w
  let row : Fin H → Fin (M+K) := fun j =>
    booleanSpliceSource (booleanTableSelectInputs n w 0 false) (booleanSelectFourOutput H j)
  let col : Fin H → Fin (M+C) := fun j =>
    booleanSpliceSource (booleanTableSelectInputs n w K true) (booleanSelectFourOutput H j)
  let r : Fin (booleanWordCoarseInputWidth n w) → Fin (M+C) := fun j =>
    if hj : j.val < H then Fin.castLE (by dsimp only [K,C,booleanTableColumnNodes]; omega) (row ⟨j.val,hj⟩)
    else if hk : j.val < 12*(w+1) then ⟨j.val+3*H,by
      dsimp only [M,H,booleanTableThresholdInputWidth]; omega⟩
    else if hl : j.val < 15*(w+1) then col ⟨j.val-12*(w+1),by dsimp only [H]; omega⟩
    else if hm : j.val < 16*(w+1) then ⟨21*(w+1)+(j.val-15*(w+1)),by
      dsimp only [M,booleanTableThresholdInputWidth]; omega⟩
    else ⟨22*(w+1)+(j.val-16*(w+1)),by
      have :=
          j.isLt; dsimp only
          [M,booleanTableThresholdInputWidth,booleanWordCoarseInputWidth] at *; omega⟩
  booleanDAGAppendWord (booleanTableColumnDAG n w) r (booleanWordThresholdProgram n w b d)

def booleanTableThresholdResult (n w b d : ℕ) (x : Reg (booleanTableThresholdInputWidth n w)) : Reg (b+6) :=
  fun j => booleanDAGValue (booleanTableThresholdProgram n w b d).graph x
    ((booleanTableThresholdProgram n w b d).output j)

def booleanTableThresholdInput (n w : ℕ) (table : Reg (22*(w+1))) (f : Reg (2*n)) (e : Reg 4) :
    Reg (booleanTableThresholdInputWidth n w) := fun j =>
  if hj : j.val < 22*(w+1) then table ⟨j.val,hj⟩
  else if hk : j.val < 22*(w+1)+2*n then f ⟨j.val-22*(w+1),by omega⟩
  else e ⟨j.val-(22*(w+1)+2*n),by
    have := j.isLt; dsimp only [booleanTableThresholdInputWidth] at this; omega⟩

def booleanTableThresholdEntry (n w : ℕ) (x : Reg (booleanTableThresholdInputWidth n w)) : Reg 4 :=
  fun j => x ⟨22*(w+1)+2*n+j.val,by have := j.isLt; dsimp only [booleanTableThresholdInputWidth]; omega⟩

def booleanTableSelectedInput (n w : ℕ) (x : Reg (booleanTableThresholdInputWidth n w)) :
    Reg (booleanWordCoarseInputWidth n w) :=
  let H := 3*(w+1)
  let e := booleanTableThresholdEntry n w x
  let rows : Fin 4 → Reg H := fun i j => x ⟨i.val*H+j.val,by
    have hi := i.isLt; have hj := j.isLt
    have hh : i.val*H+j.val < 4*H := by nlinarith
    dsimp only [H] at hh
    dsimp only [booleanTableThresholdInputWidth,H]
    omega⟩
  fun j => if hj : j.val < H then rows (booleanSelectFourRow (e 0) (e 1)) ⟨j.val,hj⟩
    else if hk : j.val < 12*(w+1) then x ⟨j.val+3*H,by
      dsimp only [booleanTableThresholdInputWidth,H]; omega⟩
    else if hl : j.val < 15*(w+1) then rows (booleanSelectFourRow (e 2) (e 3)) ⟨j.val-12*(w+1),by
      dsimp only [H]; omega⟩
    else if hm : j.val < 16*(w+1) then x ⟨21*(w+1)+(j.val-15*(w+1)),by
      dsimp only [booleanTableThresholdInputWidth]; omega⟩
    else x ⟨22*(w+1)+(j.val-16*(w+1)),by
      have :=
          j.isLt; dsimp only
          [booleanTableThresholdInputWidth,booleanWordCoarseInputWidth] at *; omega⟩

end QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
