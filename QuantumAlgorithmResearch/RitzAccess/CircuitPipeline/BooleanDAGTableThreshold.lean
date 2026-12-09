/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGTableThresholdData
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSelectFour
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThreshold

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

namespace QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Matrix
open scoped Classical BigOperators
set_option warningAsError false
set_option autoImplicit false
attribute [local irreducible] booleanWordThresholdProgram booleanSelectFourDAG

private abbrev tH (w : ℕ) := 3*(w+1)
private abbrev tM (n w : ℕ) := booleanTableThresholdInputWidth n w
private abbrev tK (w : ℕ) := booleanTableRowNodes w
private abbrev tC (w : ℕ) := booleanTableColumnNodes w
private def tRows (n w : ℕ) (x : Reg (tM n w)) (i : Fin 4) : Reg (tH w) := fun j =>
  x ⟨i.val*tH w+j.val,by
    have hi := i.isLt; have hj := j.isLt
    have hh : i.val*tH w+j.val < 4*tH w := by nlinarith
    dsimp only [tH] at hh
    dsimp only [tM,booleanTableThresholdInputWidth,tH]
    omega⟩
private def tChosen (n w : ℕ) (x : Reg (tM n w)) (column : Bool) : Reg (tH w) :=
  let e := booleanTableThresholdEntry n w x
  tRows n w x (booleanSelectFourRow (e (if column then 2 else 0)) (e (if column then 3 else 1)))

/-- An input vertex of a Boolean DAG evaluates to the corresponding raw input bit. -/
private theorem t_raw {M K : ℕ} (g : BooleanDAG M K) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc K g node ih =>
    change booleanDAGValue (g.snoc node) x
        (Fin.castSucc (Fin.castLE (Nat.le_add_right M K) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using! ih

/-- An input vertex indexed by a bounded natural number evaluates to that raw input bit. -/
private theorem t_raw_at {M K : ℕ} (g : BooleanDAG M K) (x : Reg M) (j : ℕ) (hj : j < M) :
    booleanDAGValue g x ⟨j,by omega⟩ = x ⟨j,hj⟩ := t_raw g x ⟨j,hj⟩

/-- The table selection input vertices evaluate to the raw selected input bits. -/
private theorem t_input_raw (n w K : ℕ) (g : BooleanDAG (tM n w) K) (x : Reg (tM n w)) (column : Bool) :
    (fun j => booleanDAGValue g x (booleanTableSelectInputs n w K column j)) =
      (fun j => x (booleanTableSelectInputs n w 0 column j)) := by
  funext j
  dsimp only [booleanTableSelectInputs]
  split_ifs <;> apply t_raw_at g x

/-- The selected four word view recovers each row word. -/
private theorem t_view_word (n w : ℕ) (x : Reg (tM n w)) (column : Bool) (i : Fin 4) :
    booleanSelectFourWord (tH w) (fun j => x (booleanTableSelectInputs n w 0 column j)) i = tRows n w x i := by
  funext j
  have hh : i.val*tH w+j.val < 4*tH w := by have := i.isLt; have := j.isLt; nlinarith
  simp only [booleanSelectFourWord,booleanSelectFourRaw,booleanTableSelectInputs,Fin.val_mk,dif_pos hh]
  rfl

/-- The high selector bit is the appropriate table threshold entry for the chosen column. -/
private theorem t_view_high (n w : ℕ) (x : Reg (tM n w)) (column : Bool) :
    x (booleanTableSelectInputs n w 0 column (booleanSelectFourHigh (tH w) 0)) =
      booleanTableThresholdEntry n w x (if column then 2 else 0) := by
  cases column <;> simp
      [booleanTableSelectInputs,booleanSelectFourHigh,booleanTableThresholdEntry,tH]

/-- The low selector bit is the appropriate table threshold entry for the chosen column. -/
private theorem t_view_low (n w : ℕ) (x : Reg (tM n w)) (column : Bool) :
    x (booleanTableSelectInputs n w 0 column (booleanSelectFourLow (tH w) 0)) =
      booleanTableThresholdEntry n w x (if column then 3 else 1) := by
  cases column <;> simp
      [booleanTableSelectInputs,booleanSelectFourLow,booleanTableThresholdEntry,tH]

/-- Splicing the four way selection DAG computes `tChosen` for the specified column. -/
private theorem t_select (n w K : ℕ) (g : BooleanDAG (tM n w) K) (x : Reg (tM n w)) (column : Bool) :
    (fun j => booleanDAGValue (booleanDAGSplice g (booleanTableSelectInputs n w K column)
      (booleanSelectFourDAG (tH w))) x
      (booleanSpliceSource (booleanTableSelectInputs n w K column) (booleanSelectFourOutput (tH w) j))) =
      tChosen n w x column := by
  have he : (fun j => booleanDAGValue (booleanDAGSplice g (booleanTableSelectInputs n w K column)
      (booleanSelectFourDAG (tH w))) x
      (booleanSpliceSource (booleanTableSelectInputs n w K column) (booleanSelectFourOutput (tH w) j))) =
      booleanSelectFourResult (tH w) (fun j => booleanDAGValue g x (booleanTableSelectInputs n w K column j)) := by
    funext j
    exact boolean_dag_splice_value g (booleanTableSelectInputs n w K column)
      (booleanSelectFourDAG (tH w)) x (booleanSelectFourOutput (tH w) j)
  rw [he,t_input_raw,boolean_select_four_value,t_view_high n w x column,
    t_view_low n w x column,t_view_word n w x column]
  rfl

private abbrev tRow (n w : ℕ) : Fin (tH w) → Fin (tM n w+tK w) := fun j =>
  booleanSpliceSource (booleanTableSelectInputs n w 0 false) (booleanSelectFourOutput (tH w) j)
private abbrev tCol (n w : ℕ) : Fin (tH w) → Fin (tM n w+tC w) := fun j =>
  booleanSpliceSource (booleanTableSelectInputs n w (tK w) true) (booleanSelectFourOutput (tH w) j)
private abbrev tSources (n w : ℕ) : Fin (booleanWordCoarseInputWidth n w) → Fin (tM n w+tC w) := fun j =>
  if hj : j.val < tH w then Fin.castLE (by dsimp only [tM,tK,tC,booleanTableColumnNodes]; omega) (tRow n w ⟨j.val,hj⟩)
  else if hk : j.val < 12*(w+1) then ⟨j.val+3*tH w,by dsimp only [tM,tH,booleanTableThresholdInputWidth]; omega⟩
  else if hl : j.val < 15*(w+1) then tCol n w ⟨j.val-12*(w+1),by dsimp only [tH]; omega⟩
  else if hm : j.val < 16*(w+1) then ⟨21*(w+1)+(j.val-15*(w+1)),by dsimp only [tM,booleanTableThresholdInputWidth]; omega⟩
  else ⟨22*(w+1)+(j.val-16*(w+1)),by
    have :=
        j.isLt; dsimp only
        [tM,booleanTableThresholdInputWidth,booleanWordCoarseInputWidth] at *; omega⟩

/-- The column output vertices evaluate to the selected column word. -/
private theorem t_col_value (n w : ℕ) (x : Reg (tM n w)) :
    (fun j => booleanDAGValue (booleanTableColumnDAG n w) x (tCol n w j)) = tChosen n w x true :=
  t_select n w (tK w) (booleanTableRowDAG n w) x true

/-- The preserved row output vertices evaluate to the selected row word. -/
private theorem t_row_value (n w : ℕ) (x : Reg (tM n w)) :
    (fun j => booleanDAGValue (booleanTableColumnDAG n w) x
      (Fin.castLE (by dsimp only [tM,tK,tC,booleanTableColumnNodes]; omega) (tRow n w j))) = tChosen n w x false := by
  have he : (fun j => booleanDAGValue (booleanTableColumnDAG n w) x
      (Fin.castLE (by dsimp only [tM,tK,tC,booleanTableColumnNodes]; omega) (tRow n w j))) =
      (fun j => booleanDAGValue (booleanTableRowDAG n w) x (tRow n w j)) := by
    funext j
    exact boolean_dag_splice_prefix _ _ _ _ _
  rw [he]
  exact t_select n w 0 .nil x false

/-- The combined source vertices evaluate to `booleanTableSelectedInput`. -/
private theorem t_selected (n w : ℕ) (x : Reg (tM n w)) :
    (fun j => booleanDAGValue (booleanTableColumnDAG n w) x (tSources n w j)) =
      booleanTableSelectedInput n w x := by
  funext j
  dsimp only [tSources,booleanTableSelectedInput]
  split_ifs with h1 h2 h3 h4
  · exact congrFun (t_row_value n w x) ⟨j.val,h1⟩
  · apply t_raw_at (booleanTableColumnDAG n w) x
  · exact congrFun (t_col_value n w x) ⟨j.val-12*(w+1),by dsimp only [tH]; omega⟩
  · apply t_raw_at (booleanTableColumnDAG n w) x
  · apply t_raw_at (booleanTableColumnDAG n w) x

/-- The table threshold program agrees with the word threshold program on the selected table
input. -/
theorem boolean_table_threshold_value (n w b d : ℕ) (x : Reg (booleanTableThresholdInputWidth n w)) :
    booleanTableThresholdResult n w b d x = booleanWordThresholdResult n w b d (booleanTableSelectedInput n w x) := by
  have he : booleanTableThresholdResult n w b d x =
      booleanWordThresholdResult n w b d (fun j => booleanDAGValue (booleanTableColumnDAG n w) x (tSources n w j)) := by
    funext j
    exact boolean_dag_splice_value (booleanTableColumnDAG n w) (tSources n w)
      (booleanWordThresholdProgram n w b d).graph x ((booleanWordThresholdProgram n w b d).output j)
  rw [he,t_selected]

/-- The zero vertex of the table threshold program evaluates to false. -/
theorem boolean_table_threshold_zero (n w b d : ℕ) (x : Reg (booleanTableThresholdInputWidth n w)) :
    let p := booleanTableThresholdProgram n w b d
    booleanDAGValue p.graph x p.zero = false := by
  (try dsimp only)
  have he : booleanDAGValue (booleanTableThresholdProgram n w b d).graph x
      (booleanTableThresholdProgram n w b d).zero =
      booleanDAGValue (booleanWordThresholdProgram n w b d).graph
        (fun j => booleanDAGValue (booleanTableColumnDAG n w) x (tSources n w j))
        (booleanWordThresholdProgram n w b d).zero :=
    boolean_dag_splice_value (booleanTableColumnDAG n w) (tSources n w)
      (booleanWordThresholdProgram n w b d).graph x (booleanWordThresholdProgram n w b d).zero
  rw [he]
  exact boolean_word_threshold_zero _ _ _ _ _

/-- Bounds the table threshold node, gate, and register counts and proves reflection legality
and zero oracle queries. -/
theorem boolean_table_threshold_resources (n w b d : ℕ) :
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanTableThresholdProgram n w b d
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ 40*V^2+68*V+242*w^2+954*w+6*n+803 ∧ reflectionLegal gs ∧
      gs.length ≤ 1200*V^2+2040*V+7260*w^2+28620*w+180*n+b+24096 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      booleanTableThresholdInputWidth n w+p.nodes+(b+6) ≤
        40*V^2+68*V+242*w^2+976*w+8*n+b+835 := by
  let V := booleanWordBilinearQuotientWidth w b d
  let p := booleanTableThresholdProgram n w b d
  have ho := (boolean_word_threshold_resources n w b d).1
  change (booleanWordThresholdProgram n w b d).nodes ≤ 40*V^2+68*V+242*w^2+900*w+6*n+749 at ho
  have hn : p.nodes ≤ 40*V^2+68*V+242*w^2+954*w+6*n+803 := by
    change booleanTableColumnNodes w+(booleanWordThresholdProgram n w b d).nodes ≤ _
    dsimp only [booleanTableColumnNodes,booleanTableRowNodes,booleanTableSelectNodes]
    omega
  obtain ⟨hl,hg,hq,hc⟩ := boolean_dag_resources p.graph p.output
  refine ⟨hn,hl,?_,hq,hc,?_⟩
  · change (booleanDAGSteps p.graph p.output).length ≤
      1200*V^2+2040*V+7260*w^2+28620*w+180*n+b+24096
    omega
  · change (22*(w+1)+2*n+4)+p.nodes+(b+6) ≤
      40*V^2+68*V+242*w^2+976*w+8*n+b+835
    omega

/-- On basis states, the compiled table threshold program XORs its result into the output
register. -/
theorem boolean_table_threshold_basis (n w b d : ℕ)
    (x : Reg (booleanTableThresholdInputWidth n w)) (y : Reg (b+6)) :
    let M := booleanTableThresholdInputWidth n w
    let p := booleanTableThresholdProgram n w b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Ket (booleanDAGInput M p.nodes (b+6) x y)) =
      Ket (booleanDAGInput M p.nodes (b+6) x (fun j => y j ^^ booleanTableThresholdResult n w b d x j)) :=
  boolean_dag_basis _ _ _ _

/-- On arbitrary embedded states, the compiled table threshold program coherently XORs its
result into the output register. -/
theorem boolean_table_threshold_coherent (n w b d : ℕ)
    (ψ : QState (Reg (booleanTableThresholdInputWidth n w) × Reg (b+6))) :
    let M := booleanTableThresholdInputWidth n w
    let p := booleanTableThresholdProgram n w b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (booleanDAGEmbed M p.nodes (b+6) ψ) =
      ∑ xy, ψ xy • Ket (booleanDAGInput M p.nodes (b+6) xy.1
        (fun j => xy.2 j ^^ booleanTableThresholdResult n w b d xy.1 j)) :=
  boolean_dag_coherent _ _ _

end QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
