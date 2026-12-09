import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiftTable
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators
set_option autoImplicit false

example (w q : ℕ) (x : Reg (4*(w+1))) :
    let L := q1IntegerRitzLiftScan (q1LiftInputValue w x 0) (q1LiftInputValue w x 1)
      (q1LiftInputValue w x 2) (q1LiftInputValue w x 3) q
    (∀ i k, q1LiftTableValue w q x (q1LiftEntrySlot i k) = L.entries i k) ∧
      q1LiftTableValue w q x 12 = L.denominator :=
  q1_lift_table_value w q x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_table_value

example (w q : ℕ) (x : Reg (4*(w+1))) :
    booleanDAGValue (q1LiftTableProgram w q).graph x (q1LiftTableProgram w q).zero = false :=
  q1_lift_table_zero w q x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_table_zero

example (w q : ℕ) :
    let U := q1LiftTableWidth w q
    let p := q1LiftTableProgram w q
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ 22*w^2+33*w+18 ∧ reflectionLegal gs ∧
      gs.length ≤ 660*w^2+990*w+13*U+553 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      4*(w+1)+p.nodes+13*(U+1) ≤ 22*w^2+37*w+13*U+35 :=
  q1_lift_table_resources w q

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_table_resources

example (w q : ℕ) (x : Reg (4*(w+1)))
    (y : Reg (13*(q1LiftTableWidth w q+1))) :
    let M := 4*(w+1)
    let O := 13*(q1LiftTableWidth w q+1)
    let p := q1LiftTableProgram w q
    Run (1 : Matrix (Reg (M+p.nodes+O)) (Reg (M+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes O x (fun j => y j ^^ q1LiftTableResult w q x j)) :=
  q1_lift_table_basis w q x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_table_basis

example (w q : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (4*(w+1)) × Reg (13*(q1LiftTableWidth w q+1)))) :
    let M := 4*(w+1)
    let O := 13*(q1LiftTableWidth w q+1)
    let p := q1LiftTableProgram w q
    Run (1 : Matrix (Reg (M+p.nodes+O)) (Reg (M+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed M p.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes O xy.1
        (fun j => xy.2 j ^^ q1LiftTableResult w q xy.1 j)) :=
  q1_lift_table_coherent w q ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_lift_table_coherent

private def raw (w : ℕ) (z : Fin 4 → ℤ) : Reg (4*(w+1)) := fun j =>
  let s : Fin 4 := ⟨j.val/(w+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr j.isLt⟩
  let t : Fin (w+1) := ⟨j.val%(w+1),Nat.mod_lt _ (by omega)⟩
  (Fin.snoc (booleanWordEncode w (z s).natAbs) (decide (z s<0)) : Reg (w+1)) t
private def expectedLift : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ := fun i =>
  if i=(0,0) then ![18,49,0] else if i=(0,1) then ![52,0,0]
  else if i=(1,0) then ![0,52,0] else ![0,0,52]

-- All twelve entries preserve the full 3-bit sum 7+6=13 and both products.
example : (fun i k => q1LiftTableValue 3 2 (raw 3 ![7,6,-7,-3]) (q1LiftEntrySlot i k)) = expectedLift := by
  funext i k
  have h := (q1_lift_table_value 3 2 (raw 3 ![7,6,-7,-3])).1 i k
  have he : ∀ i k, (q1IntegerRitzLiftScan
      (q1LiftInputValue 3 (raw 3 ![7,6,-7,-3]) 0) (q1LiftInputValue 3 (raw 3 ![7,6,-7,-3]) 1)
      (q1LiftInputValue 3 (raw 3 ![7,6,-7,-3]) 2) (q1LiftInputValue 3 (raw 3 ![7,6,-7,-3]) 3) 2).entries i k =
      expectedLift i k := by decide
  exact h.trans (he i k)

example : q1LiftTableValue 3 2 (raw 3 ![7,6,-7,-3]) 12 = 52 := by
  have h := (q1_lift_table_value 3 2 (raw 3 ![7,6,-7,-3])).2
  exact h.trans (by decide)
example : q1LiftTableValue 3 0 (raw 3 ![7,6,-7,-3]) 12 = 13 := by
  have h := (q1_lift_table_value 3 0 (raw 3 ![7,6,-7,-3])).2
  exact h.trans (by decide)

example : q1LiftTableValue 3 0 (raw 3 ![-7,7,2,-3]) 0 = 21 := by
  have h := (q1_lift_table_value 3 0 (raw 3 ![-7,7,2,-3])).1 (0,0) 0
  exact h.trans (by decide)
example : q1LiftTableValue 3 0 (raw 3 ![-7,7,2,-3]) 1 = 14 := by
  have h := (q1_lift_table_value 3 0 (raw 3 ![-7,7,2,-3])).1 (0,0) 1
  exact h.trans (by decide)
example : q1LiftTableValue 3 0 (raw 3 ![-7,7,2,-3]) 12 = 0 := by
  have h := (q1_lift_table_value 3 0 (raw 3 ![-7,7,2,-3])).2
  exact h.trans (by decide)
example : q1LiftTableValue 3 0 (raw 3 ![7,6,7,3]) 0 = -18 := by
  have h := (q1_lift_table_value 3 0 (raw 3 ![7,6,7,3])).1 (0,0) 0
  exact h.trans (by decide)
example : q1LiftTableValue 3 0 (raw 3 ![7,6,7,3]) 1 = -49 := by
  have h := (q1_lift_table_value 3 0 (raw 3 ![7,6,7,3])).1 (0,0) 1
  exact h.trans (by decide)

-- Actual sign bits expose negative zero, which decoding alone cannot test.
example : q1LiftTableResult 0 0 (fun _ => false) 0 = false := by decide +kernel
example : q1LiftTableResult 0 0 (fun _ => false) 1 = true := by decide +kernel
example : q1LiftTableResult 0 0 (fun _ => false) 3 = true := by decide +kernel
example : q1LiftTableResult 0 0 (fun _ => false) 25 = false := by decide +kernel
example : q1LiftTableValue 0 0 (fun _ => true) 12 = 0 := by
  have h := (q1_lift_table_value 0 0 (fun _ => true)).2
  exact h.trans (by decide)
example : (q1LiftTableProgram 0 0).nodes = 18 := by decide
example : QueryCount (reflectionCompile (booleanDAGSteps
    (q1LiftTableProgram 3 2).graph (q1LiftTableProgram 3 2).output)) = 0 :=
  (q1_lift_table_resources 3 2).2.2.2.1
