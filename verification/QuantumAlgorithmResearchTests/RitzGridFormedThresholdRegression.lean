import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FormedThreshold
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThresholdData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators
set_option autoImplicit false

example (n w b d : ℕ) (x : Reg (booleanWordCoarseInputWidth n w))
    (hz : -(18*(2:ℤ)^b) ≤ booleanWordCoarseValue n w b d x ∧
      booleanWordCoarseValue n w b d x ≤ 18*(2:ℤ)^b) :
    booleanWordThresholdResult n w b d x = q1SignedThresholdWord b (booleanWordCoarseValue n w b d x) :=
  q1_formed_threshold_word n w b d x hz

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_formed_threshold_word

example (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1AllFormedThresholdWord N j l B d b i k =
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) :=
  q1_all_retained_threshold_word N j l B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_all_retained_threshold_word

example (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let w := q1AngleFormingWidth N B d
    let V := booleanWordBilinearQuotientWidth w b d
    let C := q1AngleRetainedAllRitzCorrectionScan N j l B d b
    let t := q1AllFormedThresholdWord N j l B d b i k
    let p := booleanWordThresholdProgram N.size w b d
    let gs := booleanDAGSteps p.graph p.output
    q1ComparisonValue (b+6) t = (C.entries i k : ℝ)/(32*(2:ℝ)^b) ∧
      ((q1ComparisonFrame (b+6))ᴴ *
        reflectionProgramMatrix (q1ComparisonMeanSteps (b+6)) *
        q1ComparisonFrame (b+6)) t t = (((C.entries i k : ℝ)/(32*(2:ℝ)^b) : ℝ) : ℂ) ∧
      reflectionLegal gs ∧
      gs.length ≤ 1200*V^2+2040*V+7260*w^2+27000*w+180*N.size+b+22476 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      booleanWordCoarseInputWidth N.size w+p.nodes+(b+6) ≤
        40*V^2+68*V+242*w^2+916*w+8*N.size+b+775 ∧
      (q1ComparisonMeanSteps (b+6)).length = 16*(b+6)^2+28*(b+6)+1 ∧
      QueryCount (reflectionCompile (q1ComparisonMeanSteps (b+6))) = 0 :=
  q1_all_retained_threshold_kernel N j l B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_all_retained_threshold_kernel


example : (bitVecEquiv (0+6) (q1AllFormedThresholdWord 1 0 0 0 0 0 (0,0) (0,0))).val = 32 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (0+6) (q1AllFormedThresholdWord 1 0 0 0 0 0 (0,1) (0,1))).val = 32 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (0+6) (q1AllFormedThresholdWord 1 0 0 0 0 0 (1,1) (1,1))).val = 32 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (0,0) (0,0))).val = 2048 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (0,0) (0,1))).val = 2048 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (0,0) (1,0))).val = 2048 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (0,0) (1,1))).val = 2048 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (0,1) (0,0))).val = 2048 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (0,1) (0,1))).val = 2053 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (0,1) (1,0))).val = 2048 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (0,1) (1,1))).val = 2048 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (1,0) (0,0))).val = 2048 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (1,0) (0,1))).val = 2048 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (1,0) (1,0))).val = 2053 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (1,0) (1,1))).val = 2048 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (1,1) (0,0))).val = 2048 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (1,1) (0,1))).val = 2048 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (1,1) (1,0))).val = 2048 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (6+6) (q1AllFormedThresholdWord 1 0 0 0 0 6 (1,1) (1,1))).val = 2050 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (7+6) (q1AllFormedThresholdWord 1 0 0 0 0 7 (0,1) (0,1))).val = 4106 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (7+6) (q1AllFormedThresholdWord 1 0 0 0 0 7 (1,0) (1,0))).val = 4106 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : (bitVecEquiv (7+6) (q1AllFormedThresholdWord 1 0 0 0 0 7 (1,1) (1,1))).val = 4101 := by
  rw [q1_all_retained_threshold_word]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

-- These actual MSB output bits encode 2053, so reversal errors cannot hide.
example : q1AllFormedThresholdWord 1 0 0 0 0 6 (0,1) (0,1) =
    (fun j => decide (j.val=0 ∨ j.val=9 ∨ j.val=11)) := by
  rw [q1_all_retained_threshold_word]
  apply (bitVecEquiv 12).injective
  apply Fin.ext
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

-- Both nonzero frequency directions and nonsymmetric row/column indices.
example : q1AllFormedThresholdWord 4 0 2 0 1 0 (0,1) (1,0) =
    q1SignedThresholdWord 0 ((q1AngleRetainedAllRitzCorrectionScan 4 0 2 0 1 0).entries (0,1) (1,0)) :=
  q1_all_retained_threshold_word 4 0 2 0 1 0 (0,1) (1,0)
example : q1AllFormedThresholdWord 4 2 0 0 1 6 (1,1) (0,1) =
    q1SignedThresholdWord 6 ((q1AngleRetainedAllRitzCorrectionScan 4 2 0 0 1 6).entries (1,1) (0,1)) :=
  q1_all_retained_threshold_word 4 2 0 0 1 6 (1,1) (0,1)

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1ComparisonValue (b+6) (q1AllFormedThresholdWord N j l B d b i k) =
      ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k : ℝ)/(32*(2:ℝ)^b) :=
  (q1_all_retained_threshold_kernel N j l B d b i k).1

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    QueryCount (reflectionCompile (booleanDAGSteps
      (booleanWordThresholdProgram N.size (q1AngleFormingWidth N B d) b d).graph
      (booleanWordThresholdProgram N.size (q1AngleFormingWidth N B d) b d).output)) = 0 :=
  (q1_all_retained_threshold_kernel N j l B d b i k).2.2.2.2.1
