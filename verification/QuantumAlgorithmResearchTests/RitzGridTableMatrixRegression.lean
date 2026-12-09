import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TableMatrix
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FormedThreshold
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranch
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThresholdData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

example (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) :
    let p := booleanTableThresholdProgram n w b d
    let e := q1TableMatrixLabelInject n w b d
    let s := q1TableMatrixBackground n w b d a f
    (q1EntryLabelFrame e s)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * q1EntryLabelFrame e s =
      Matrix.diagonal (fun j => q1TableEntrySignal n w b d a f j.1 j.2) :=
  q1_table_entry_corner n w b d a f

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_table_entry_corner

example (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) :
    (q1TableMatrixFrame n w b d a f)ᴴ * reflectionProgramMatrix (q1TableMatrixSteps n w b d) *
      q1TableMatrixFrame n w b d a f = (fun i k => q1TableEntrySignal n w b d a f i k/4) :=
  q1_table_matrix_corner n w b d a f

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_table_matrix_corner

example (n w b d : ℕ) :
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanTableThresholdProgram n w b d
    let gs := q1TableMatrixSteps n w b d
    reflectionLegal gs ∧ gs.length=(q1ComputedMeanSteps p).length+10 ∧
      gs.length ≤ 2400*V^2+4080*V+14520*w^2+57240*w+360*n+16*(b+6)^2+30*b+48371 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1ComputedMeanWires p ≤ 40*V^2+68*V+242*w^2+976*w+8*n+4*b+854 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ :=
  q1_table_matrix_resources n w b d

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_table_matrix_resources

example (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1TableEntrySignal n w b d a f)
      (reflectionProgramMatrix (q1TableMatrixSteps n w b d))
      (q1TableMatrixFrame n w b d a f) (q1TableMatrixFrame n w b d a f) 4 0 :=
  q1_table_matrix_block_encoding n w b d a f

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_table_matrix_block_encoding

private def suppliedL : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ := fun i =>
  if i=(0,0) then ![1,0,0] else if i=(0,1) then ![0,1,0]
  else if i=(1,0) then ![0,0,1] else ![0,0,0]
private def suppliedW : Matrix (Fin 3) (Fin 3) ℤ := !![0,1,2; 3,0,4; 5,6,0]
private def suppliedTable : Reg (22*(4+1)) := q1FormingTableInput 4 1 suppliedL suppliedW
private def suppliedValue (i k : Fin 2 × Fin 2) : ℤ :=
  (q1IntegerRitzCorrectionScan 1 suppliedL suppliedW 0 0).entries i k
private def selected (i k : Fin 2 × Fin 2) : Reg (booleanWordCoarseInputWidth 1 4) :=
  booleanWordCoarseInput 1 4 (q1FormedQuotientInput 4 1 suppliedL suppliedW i k)
    ![true,false] (q1FormedEntryBits i k)

private theorem selected_value (i k : Fin 2 × Fin 2) :
    booleanWordCoarseValue 1 4 0 0 (selected i k) = suppliedValue i k := by
  have hf : booleanWordLSBValue 2 (booleanWordCoarseFrequency 1 4 (selected i k)) ≠ 0 := by
    have hall : ∀ i k, booleanWordLSBValue 2 (booleanWordCoarseFrequency 1 4 (selected i k)) ≠ 0 := by decide
    exact hall i k
  have ha : booleanWordCoarseCoefficients 1 4 (selected i k) =
      q1FormedQuotientInput 4 1 suppliedL suppliedW i k := by
    funext j
    simp [booleanWordCoarseCoefficients,selected,booleanWordCoarseInput,j.isLt]
  rw [boolean_word_coarse_value,ite_eq_right hf,ha]
  exact q1_correction_formed_quotient_kernel 1 suppliedL suppliedW 0 0 4 4
    (by decide) (by decide) (by decide) i k

private theorem table_signal (i k : Fin 2 × Fin 2) :
    q1TableEntrySignal 1 4 0 0 suppliedTable ![true,false] i k = (suppliedValue i k : ℂ)/32 := by
  have hz : -(18*(2:ℤ)^0) ≤ suppliedValue i k ∧ suppliedValue i k ≤ 18*(2:ℤ)^0 := by
    have hall : ∀ i k, -(18*(2:ℤ)^0) ≤ suppliedValue i k ∧ suppliedValue i k ≤ 18*(2:ℤ)^0 := by decide
    exact hall i k
  have hb : -(18*(2:ℤ)^0) ≤ booleanWordCoarseValue 1 4 0 0 (selected i k) ∧
      booleanWordCoarseValue 1 4 0 0 (selected i k) ≤ 18*(2:ℤ)^0 := by
    rw [selected_value]; exact hz
  unfold q1TableEntrySignal
  rw [boolean_table_threshold_value]
  change (q1ComparisonValue 6 (booleanWordThresholdResult 1 4 0 0
    (booleanTableSelectedInput 1 4 (booleanTableThresholdInput 1 4
      (q1FormingTableInput 4 1 suppliedL suppliedW) ![true,false] (q1FormedEntryBits i k)))) : ℂ) = _
  rw [q1_table_selected_input]
  change (q1ComparisonValue 6 (booleanWordThresholdResult 1 4 0 0 (selected i k)) : ℂ) = _
  rw [q1_formed_threshold_word _ _ _ _ _ hb,selected_value,(q1_signed_threshold_mean 0 _ hz).1]
  push_cast
  norm_num

-- Opposite off-diagonal entries of the actual table circuit must differ.
example : ((q1TableMatrixFrame 1 4 0 0 suppliedTable ![true,false])ᴴ *
    reflectionProgramMatrix (q1TableMatrixSteps 1 4 0 0) *
    q1TableMatrixFrame 1 4 0 0 suppliedTable ![true,false]) (0,0) (0,1) = (1:ℂ)/128 := by
  rw [q1_table_matrix_corner]
  change q1TableEntrySignal 1 4 0 0 suppliedTable ![true,false] (0,0) (0,1)/4 = _
  rw [table_signal]
  have hv : suppliedValue (0,0) (0,1) = 1 := by decide
  rw [hv]
  norm_num

example : ((q1TableMatrixFrame 1 4 0 0 suppliedTable ![true,false])ᴴ *
    reflectionProgramMatrix (q1TableMatrixSteps 1 4 0 0) *
    q1TableMatrixFrame 1 4 0 0 suppliedTable ![true,false]) (0,1) (0,0) = (3:ℂ)/128 := by
  rw [q1_table_matrix_corner]
  change q1TableEntrySignal 1 4 0 0 suppliedTable ![true,false] (0,1) (0,0)/4 = _
  rw [table_signal]
  have hv : suppliedValue (0,1) (0,0) = 3 := by decide
  rw [hv]
  norm_num

example : (q1TableMatrixSteps 0 0 0 0).length =
    (q1ComputedMeanSteps (booleanTableThresholdProgram 0 0 0 0)).length+10 :=
  (q1_table_matrix_resources 0 0 0 0).2.1

example (a : Reg 22) : Qatlib.Concepts.BlockEncoding.BlockEncoding
    (q1TableEntrySignal 0 0 0 0 a (fun _ => false))
    (reflectionProgramMatrix (q1TableMatrixSteps 0 0 0 0))
    (q1TableMatrixFrame 0 0 0 0 a (fun _ => false))
    (q1TableMatrixFrame 0 0 0 0 a (fun _ => false)) 4 0 :=
  q1_table_matrix_block_encoding 0 0 0 0 a (fun _ => false)

-- No frequency wires and zero coefficient width retain the actual zero branch.
example : ((q1TableMatrixFrame 0 0 0 0 (fun _ => false) (fun _ => false))ᴴ *
    reflectionProgramMatrix (q1TableMatrixSteps 0 0 0 0) *
    q1TableMatrixFrame 0 0 0 0 (fun _ => false) (fun _ => false)) (0,0) (0,0) = 0 := by
  rw [q1_table_matrix_corner]
  change q1TableEntrySignal 0 0 0 0 (fun _ => false) (fun _ => false) (0,0) (0,0)/4 = _
  let x := booleanTableSelectedInput 0 0 (booleanTableThresholdInput 0 0
    (fun _ => false) (fun _ => false) (q1FormedEntryBits (0,0) (0,0)))
  have hz : booleanWordCoarseValue 0 0 0 0 x = 0 := by
    rw [boolean_word_coarse_value]
    decide
  have hb : -(18*(2:ℤ)^0) ≤ booleanWordCoarseValue 0 0 0 0 x ∧
      booleanWordCoarseValue 0 0 0 0 x ≤ 18*(2:ℤ)^0 := by rw [hz]; norm_num
  have hm := (q1_signed_threshold_mean 0 0 (by norm_num)).1
  unfold q1TableEntrySignal
  rw [boolean_table_threshold_value]
  change (q1ComparisonValue 6 (booleanWordThresholdResult 0 0 0 0 x) : ℂ)/4 = _
  rw [q1_formed_threshold_word _ _ _ _ _ hb,hz,hm]
  norm_num
