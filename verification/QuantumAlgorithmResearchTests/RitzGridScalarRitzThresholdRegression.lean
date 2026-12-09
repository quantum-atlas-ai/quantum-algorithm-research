import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ScalarRitzThreshold
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncodingData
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
attribute [local irreducible] q1ScalarRitzThresholdProgram q1ScalarRitzPrefix q1SchurInverseWordProgram q1SchurInverseWordWidth

example (n w q b d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) :
    q1ScalarRitzThresholdResult n w q b d x =
      q1LiftThresholdResult n (q1ScalarRitzLiftWidth w q d) q b d (q1ScalarRitzIntermediateInput n w q d x) :=
  q1_scalar_ritz_threshold_value n w q b d x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_scalar_ritz_threshold_value

example (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) :
    let W := q1ScalarRitzLiftWidth w q d
    let v := q1ScalarRitzWordWidth w q d
    let z := booleanSignedExprInputValue w (q1ScalarRitzRawInput n w x)
    let R := q1IntegerSchurMatrixScan (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) q
    let L := q1IntegerRitzLiftScan (z 0) (z 1) (z 2) (z 3) q
    let Y := q1ScalarRitzIntermediateInput n w q d x
    let a := q1LiftProducedTable n W q d Y
    q1RawTableLift v a=L.entries ∧ q1RawTableValue v a 21=L.denominator ∧
      q1RawTableInverse v a=(q1IntegerSchurInverseScan R.denominator R.entries d).entries ∧
      q1LiftThresholdFrequency n W q d Y=q1ScalarRitzRawFrequency n w x ∧
      q1LiftThresholdEntry n W q d Y=q1ScalarRitzRawEntry n w x :=
  q1_scalar_ritz_produced_values n w q d x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_scalar_ritz_produced_values

example (n w q b d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) :
    let p := q1ScalarRitzThresholdProgram n w q b d
    booleanDAGValue p.graph x p.zero=false :=
  q1_scalar_ritz_threshold_zero n w q b d x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_scalar_ritz_threshold_zero

example (n w q b d : ℕ) :
    let s := w+q+d+1
    let V := b+d+260*s+6
    let C := 144128*(32*s+1)^2+1+40*V^2+68*V+242*(65*s)^2+954*(65*s)+22*(32*s)^2+33*(32*s)+6*n+821
    let p := q1ScalarRitzThresholdProgram n w q b d
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+b+6 ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧
      q1ScalarRitzInputWidth n w+p.nodes+(b+6) ≤ 6*(w+1)+2*n+4+C+b+6 :=
  q1_scalar_ritz_threshold_resources n w q b d

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_scalar_ritz_threshold_resources

example (n w q b d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) (y : Reg (b+6)) :
    let M := q1ScalarRitzInputWidth n w
    let p := q1ScalarRitzThresholdProgram n w q b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x (fun j => y j ^^ q1ScalarRitzThresholdResult n w q b d x j)) :=
  q1_scalar_ritz_threshold_basis n w q b d x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_scalar_ritz_threshold_basis

example (n w q b d : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1ScalarRitzInputWidth n w) × Reg (b+6))) :
    let M := q1ScalarRitzInputWidth n w
    let p := q1ScalarRitzThresholdProgram n w q b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed M p.nodes (b+6) ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) xy.1
        (fun j => xy.2 j ^^ q1ScalarRitzThresholdResult n w q b d xy.1 j)) :=
  q1_scalar_ritz_threshold_coherent n w q b d ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_scalar_ritz_threshold_coherent

private def sixWords (w : ℕ) (z : Fin 6 → ℤ) : Reg (6*(w+1)) := fun h =>
  let i : Fin 6 := ⟨h.val/(w+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr h.isLt⟩
  let j : Fin (w+1) := ⟨h.val%(w+1),Nat.mod_lt _ (by omega)⟩
  (Fin.snoc (booleanWordEncode w (z i).natAbs) (decide (z i<0)) : Reg (w+1)) j
private def scalarInput (n w : ℕ) (z : Fin 6 → ℤ) (f : Reg (2*n)) (e : Reg 4) : Reg (q1ScalarRitzInputWidth n w) := fun j =>
  if hj : j.val < 6*(w+1) then sixWords w z ⟨j.val,hj⟩
  else if hk : j.val < 6*(w+1)+2*n then f ⟨j.val-6*(w+1),by omega⟩
  else e ⟨j.val-(6*(w+1)+2*n),by have := j.isLt; dsimp only [q1ScalarRitzInputWidth] at this; omega⟩
private def produced (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) : Reg (22*(q1ScalarRitzWordWidth w q d+1)) :=
  q1LiftProducedTable n (q1ScalarRitzLiftWidth w q d) q d (q1ScalarRitzIntermediateInput n w q d x)

example (i j : Fin 3) : q1RawTableInverse (q1ScalarRitzWordWidth 3 0 3) (produced 1 3 0 3 (scalarInput 1 3 ![1,1,0,0,3,3] ![true,false] ![true,false,true,false])) i j =
    (!![2,0,0;0,2,0;0,0,1] : Matrix (Fin 3) (Fin 3) ℤ) i j := by
  have h := (q1_scalar_ritz_produced_values 1 3 0 3 (scalarInput 1 3 ![1,1,0,0,3,3] ![true,false] ![true,false,true,false])).2.2.1
  exact (congrFun (congrFun h i) j).trans (by fin_cases i <;> fin_cases j <;> decide)

example (i j : Fin 3) : q1RawTableInverse (q1ScalarRitzWordWidth 3 0 3) (produced 1 3 0 3 (scalarInput 1 3 ![1,1,0,0,-3,-3] ![true,false] ![true,false,true,false])) i j =
    (!![-4,0,0;0,-4,0;0,0,-2] : Matrix (Fin 3) (Fin 3) ℤ) i j := by
  have h := (q1_scalar_ritz_produced_values 1 3 0 3 (scalarInput 1 3 ![1,1,0,0,-3,-3] ![true,false] ![true,false,true,false])).2.2.1
  exact (congrFun (congrFun h i) j).trans (by fin_cases i <;> fin_cases j <;> decide)

example (i j : Fin 3) : q1RawTableInverse (q1ScalarRitzWordWidth 3 0 6) (produced 1 3 0 6 (scalarInput 1 3 ![1,2,1,-1,3,4] ![true,false] ![true,false,true,false])) i j =
    (!![11,-2,-2;-2,12,2;-2,2,7] : Matrix (Fin 3) (Fin 3) ℤ) i j := by
  have h := (q1_scalar_ritz_produced_values 1 3 0 6 (scalarInput 1 3 ![1,2,1,-1,3,4] ![true,false] ![true,false,true,false])).2.2.1
  exact (congrFun (congrFun h i) j).trans (by fin_cases i <;> fin_cases j <;> decide)

set_option maxRecDepth 10000 in
example (i j : Fin 3) : q1RawTableInverse (q1ScalarRitzWordWidth 3 1 6) (produced 1 3 1 6 (scalarInput 1 3 ![1,2,1,-1,3,4] ![true,false] ![true,false,true,false])) i j =
    (!![24,-2,-2;-2,25,3;-2,3,17] : Matrix (Fin 3) (Fin 3) ℤ) i j := by
  have h := (q1_scalar_ritz_produced_values 1 3 1 6 (scalarInput 1 3 ![1,2,1,-1,3,4] ![true,false] ![true,false,true,false])).2.2.1
  exact (congrFun (congrFun h i) j).trans (by fin_cases i <;> fin_cases j <;> decide)

example (i j : Fin 3) : q1RawTableInverse (q1ScalarRitzWordWidth 3 0 3) (produced 1 3 0 3 (scalarInput 1 3 ![1,-1,1,-1,0,0] ![true,false] ![true,false,true,false])) i j =
    (!![0,0,0;0,0,0;0,0,0] : Matrix (Fin 3) (Fin 3) ℤ) i j := by
  have h := (q1_scalar_ritz_produced_values 1 3 0 3 (scalarInput 1 3 ![1,-1,1,-1,0,0] ![true,false] ![true,false,true,false])).2.2.1
  exact (congrFun (congrFun h i) j).trans (by fin_cases i <;> fin_cases j <;> decide)

example (i : Fin 2 × Fin 2) (k : Fin 3) :
    q1RawTableLift (q1ScalarRitzWordWidth 3 0 3)
      (produced 1 3 0 3 (scalarInput 1 3 ![1,2,1,-1,3,4] ![true,false] ![false,true,false,true])) i k =
      (if i.1=0 then (if i.2=0 then ![2,-1,0] else ![3,0,0]) else
        (if i.2=0 then ![0,3,0] else ![0,0,3]) : Fin 3 → ℤ) k := by
  have h := (q1_scalar_ritz_produced_values 1 3 0 3 (scalarInput 1 3 ![1,2,1,-1,3,4] ![true,false] ![false,true,false,true])).1
  refine (congrFun (congrFun h i) k).trans ?_
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

example : q1RawTableValue (q1ScalarRitzWordWidth 3 0 3)
    (produced 1 3 0 3 (scalarInput 1 3 ![1,2,1,-1,3,4] ![true,false] ![false,true,false,true])) 21 = (3:ℤ) := by
  have h := (q1_scalar_ritz_produced_values 1 3 0 3 (scalarInput 1 3 ![1,2,1,-1,3,4] ![true,false] ![false,true,false,true])).2.1
  exact h.trans (by decide)

example : q1RawTableValue (q1ScalarRitzWordWidth 3 0 3)
    (produced 1 3 0 3 (scalarInput 1 3 ![-1,-2,1,-1,3,4] ![true,false] ![false,true,false,true])) 21 = (-3:ℤ) := by
  have h := (q1_scalar_ritz_produced_values 1 3 0 3 (scalarInput 1 3 ![-1,-2,1,-1,3,4] ![true,false] ![false,true,false,true])).2.1
  exact h.trans (by decide)

example : q1RawTableValue (q1ScalarRitzWordWidth 3 0 3)
    (produced 1 3 0 3 (scalarInput 1 3 ![1,-1,1,-1,0,0] ![true,false] ![false,true,false,true])) 21 = (0:ℤ) := by
  have h := (q1_scalar_ritz_produced_values 1 3 0 3 (scalarInput 1 3 ![1,-1,1,-1,0,0] ![true,false] ![false,true,false,true])).2.1
  exact h.trans (by decide)

example : q1LiftThresholdFrequency 2 (q1ScalarRitzLiftWidth 3 0 3) 0 3
    (q1ScalarRitzIntermediateInput 2 3 0 3 (scalarInput 2 3 ![1,2,1,-1,3,4] ![true,false,true,false] ![false,true,false,true])) =
    ![true,false,true,false] := by
  have h := (q1_scalar_ritz_produced_values 2 3 0 3 (scalarInput 2 3 ![1,2,1,-1,3,4] ![true,false,true,false] ![false,true,false,true])).2.2.2.1
  exact h.trans (by decide)
example : q1LiftThresholdEntry 2 (q1ScalarRitzLiftWidth 3 0 3) 0 3
    (q1ScalarRitzIntermediateInput 2 3 0 3 (scalarInput 2 3 ![1,2,1,-1,3,4] ![true,false,true,false] ![false,true,false,true])) =
    ![false,true,false,true] := by
  have h := (q1_scalar_ritz_produced_values 2 3 0 3 (scalarInput 2 3 ![1,2,1,-1,3,4] ![true,false,true,false] ![false,true,false,true])).2.2.2.2
  exact h.trans (by decide)

private def zeroInput (i k : Fin 2 × Fin 2) : Reg (q1ScalarRitzInputWidth 0 0) := fun j =>
  if hj : j.val<6 then true else q1FormedEntryBits i k ⟨j.val-6,by have := j.isLt; change j.val<10 at this; omega⟩
private theorem zero_entry (i k : Fin 2 × Fin 2) : q1ScalarRitzRawEntry 0 0 (zeroInput i k)=q1FormedEntryBits i k := by
  funext j
  have hn : ¬6+j.val<6 := by omega
  change zeroInput i k ⟨6+j.val,by have := j.isLt; change 6+j.val<10; omega⟩=q1FormedEntryBits i k j
  unfold zeroInput
  rw [dite_eq_right hn]
  simp only [Nat.add_sub_cancel_left]
private theorem empty_frequency (f : Reg 0) : booleanWordLSBValue 0 f=0 := by
  rw [boolean_word_lsb_value]
  simp

-- Full actual new program, with physical negative-zero scalar inputs and no supplied W table.
example : (bitVecEquiv 12 (q1ScalarRitzThresholdResult 0 0 0 6 0 (zeroInput (0,1) (0,1)))).val=2053 := by
  rw [q1_scalar_ritz_threshold_value,q1_lift_threshold_value]
  have he := (q1_scalar_ritz_produced_values 0 0 0 0 (zeroInput (0,1) (0,1))).2.2.2.2
  rw [he,zero_entry,q1_raw_table_threshold_word]
  simp only [q1RawTableThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  rw [q1RawTableCorrection,ite_eq_left (empty_frequency _)]
  decide

example : q1ScalarRitzInputWidth 0 0=10 := by decide
example : q1ScalarRitzInputWidth 3 2=28 := by decide
example : QueryCount (reflectionCompile (booleanDAGSteps (q1ScalarRitzThresholdProgram 0 0 0 0 0).graph
    (q1ScalarRitzThresholdProgram 0 0 0 0 0).output))=0 :=
  (q1_scalar_ritz_threshold_resources 0 0 0 0 0).2.2.2.1
example (x : Reg (q1ScalarRitzInputWidth 0 0)) :
    let M := q1ScalarRitzInputWidth 0 0
    let p := q1ScalarRitzThresholdProgram 0 0 0 0 0
    Run (1 : Matrix (Reg (M+p.nodes+6)) (Reg (M+p.nodes+6)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes 6 x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes 6 x (fun j => true ^^ q1ScalarRitzThresholdResult 0 0 0 0 0 x j)) :=
  q1_scalar_ritz_threshold_basis 0 0 0 0 0 x (fun _ => true)
