import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RawTable
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

example (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :
    booleanWordCoarseValue n w b d (booleanTableSelectedInput n w
      (booleanTableThresholdInput n w a f (q1FormedEntryBits i k))) = q1RawTableCorrection n w b d a f i k :=
  q1_raw_table_coarse_value n w b d a f i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_raw_table_coarse_value

example (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) (i k : Fin 2 × Fin 2) :
    booleanTableThresholdResult n w b d (booleanTableThresholdInput n w a f (q1FormedEntryBits i k)) =
      q1RawTableThresholdWord b (q1RawTableCorrection n w b d a f i k) :=
  q1_raw_table_threshold_word n w b d a f i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_raw_table_threshold_word

example (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n))
    (hz : ∀ i k, -(18*(2:ℤ)^b) ≤ q1RawTableCorrection n w b d a f i k ∧
      q1RawTableCorrection n w b d a f i k ≤ 18*(2:ℤ)^b) :
    (q1TableMatrixFrame n w b d a f)ᴴ * reflectionProgramMatrix (q1TableMatrixSteps n w b d) *
      q1TableMatrixFrame n w b d a f =
      (fun i k => (((q1RawTableCorrection n w b d a f i k : ℝ)/(128*(2:ℝ)^b) : ℝ) : ℂ)) :=
  q1_raw_table_matrix_corner n w b d a f hz

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_raw_table_matrix_corner

example (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n))
    (hz : ∀ i k, -(18*(2:ℤ)^b) ≤ q1RawTableCorrection n w b d a f i k ∧
      q1RawTableCorrection n w b d a f i k ≤ 18*(2:ℤ)^b) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (fun i k => (((q1RawTableCorrection n w b d a f i k : ℝ)/(2:ℝ)^b : ℝ) : ℂ))
      (reflectionProgramMatrix (q1TableMatrixSteps n w b d))
      (q1TableMatrixFrame n w b d a f) (q1TableMatrixFrame n w b d a f) 128 0 :=
  q1_raw_table_matrix_block_encoding n w b d a f hz

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_raw_table_matrix_block_encoding

private def suppliedL : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ := fun i =>
  if i=(0,0) then ![1,0,0] else if i=(0,1) then ![0,1,0]
  else if i=(1,0) then ![0,0,1] else ![0,0,0]
private def suppliedW : Matrix (Fin 3) (Fin 3) ℤ := !![0,1,2; 3,0,4; 5,6,0]
private def supplied (K : ℤ) : Reg (22*(4+1)) := q1FormingTableInput 4 K suppliedL suppliedW
private theorem supplied_bound : ∀ i k,
    -(18*(2:ℤ)^0) ≤ q1RawTableCorrection 1 4 0 0 (supplied 1) ![true,false] i k ∧
      q1RawTableCorrection 1 4 0 0 (supplied 1) ![true,false] i k ≤ 18*(2:ℤ)^0 := by decide

example : ((q1TableMatrixFrame 1 4 0 0 (supplied 1) ![true,false])ᴴ *
    reflectionProgramMatrix (q1TableMatrixSteps 1 4 0 0) *
    q1TableMatrixFrame 1 4 0 0 (supplied 1) ![true,false]) (0,0) (0,1) = (1:ℂ)/128 := by
  rw [q1_raw_table_matrix_corner 1 4 0 0 (supplied 1) ![true,false] supplied_bound]
  have hv : q1RawTableCorrection 1 4 0 0 (supplied 1) ![true,false] (0,0) (0,1) = 1 := by decide
  simp [hv]

example : ((q1TableMatrixFrame 1 4 0 0 (supplied 1) ![true,false])ᴴ *
    reflectionProgramMatrix (q1TableMatrixSteps 1 4 0 0) *
    q1TableMatrixFrame 1 4 0 0 (supplied 1) ![true,false]) (0,1) (0,0) = (3:ℂ)/128 := by
  rw [q1_raw_table_matrix_corner 1 4 0 0 (supplied 1) ![true,false] supplied_bound]
  have hv : q1RawTableCorrection 1 4 0 0 (supplied 1) ![true,false] (0,1) (0,0) = 3 := by decide
  simp [hv]

example : booleanWordCoarseValue 1 4 0 0 (booleanTableSelectedInput 1 4
    (booleanTableThresholdInput 1 4 (supplied (-1)) ![false,true] (q1FormedEntryBits (0,0) (0,1)))) = 1 := by
  rw [q1_raw_table_coarse_value]
  decide
example : booleanWordCoarseValue 1 4 0 0 (booleanTableSelectedInput 1 4
    (booleanTableThresholdInput 1 4 (supplied 0) ![true,false] (q1FormedEntryBits (0,1) (0,0)))) = 0 := by
  rw [q1_raw_table_coarse_value]
  decide

private def negativeZero : Reg (22*(1+1)) := fun j => decide (j.val%2=1)
example : booleanTableThresholdResult 1 1 0 0
    (booleanTableThresholdInput 1 1 negativeZero ![true,false] (q1FormedEntryBits (0,1) (1,0))) =
    booleanTableThresholdResult 1 1 0 0
    (booleanTableThresholdInput 1 1 (fun _ => false) ![true,false] (q1FormedEntryBits (0,1) (1,0))) := by
  rw [q1_raw_table_threshold_word,q1_raw_table_threshold_word]
  have hn : q1RawTableCorrection 1 1 0 0 negativeZero ![true,false] (0,1) (1,0) = 0 := by decide
  have hp : q1RawTableCorrection 1 1 0 0 (fun _ => false) ![true,false] (0,1) (1,0) = 0 := by decide
  rw [hn,hp]

-- Zero-width physical negative-zero words still use the real zero-frequency branch.
example : (bitVecEquiv 12 (booleanTableThresholdResult 0 0 6 0
    (booleanTableThresholdInput 0 0 (fun _ => true) (fun _ => false) (q1FormedEntryBits (0,1) (0,1))))).val = 2053 := by
  rw [q1_raw_table_threshold_word]
  have hz : q1RawTableCorrection 0 0 6 0 (fun _ => true) (fun _ => false) (0,1) (0,1) = 5 := by decide
  rw [hz]
  simp only [q1RawTableThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

private def largeL : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ := fun _ => ![4,0,0]
private def largeW (negative : Bool) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![if negative then -15 else 15,0,0; 0,0,0; 0,0,0]
private def largeTable (negative : Bool) := q1FormingTableInput 4 1 largeL (largeW negative)

-- Both signs exceed the legal range; total natAbs/mod semantics still applies.
example : booleanWordCoarseValue 1 4 0 0 (booleanTableSelectedInput 1 4
    (booleanTableThresholdInput 1 4 (largeTable false) ![true,false] (q1FormedEntryBits (0,0) (1,1)))) = 240 := by
  rw [q1_raw_table_coarse_value]
  decide
example : booleanWordCoarseValue 1 4 0 0 (booleanTableSelectedInput 1 4
    (booleanTableThresholdInput 1 4 (largeTable true) ![true,false] (q1FormedEntryBits (0,0) (1,1)))) = -240 := by
  rw [q1_raw_table_coarse_value]
  decide
example : (bitVecEquiv 6 (booleanTableThresholdResult 1 4 0 0
    (booleanTableThresholdInput 1 4 (largeTable false) ![true,false] (q1FormedEntryBits (0,0) (1,1))))).val = 16 := by
  rw [q1_raw_table_threshold_word]
  have hv : q1RawTableCorrection 1 4 0 0 (largeTable false) ![true,false] (0,0) (1,1) = 240 := by decide
  rw [hv]
  simp only [q1RawTableThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide
example : (bitVecEquiv 6 (booleanTableThresholdResult 1 4 0 0
    (booleanTableThresholdInput 1 4 (largeTable true) ![true,false] (q1FormedEntryBits (0,0) (1,1))))).val = 16 := by
  rw [q1_raw_table_threshold_word]
  have hv : q1RawTableCorrection 1 4 0 0 (largeTable true) ![true,false] (0,0) (1,1) = -240 := by decide
  rw [hv]
  simp only [q1RawTableThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide
