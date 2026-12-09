import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosRitzThreshold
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
attribute [local irreducible] q1CosScalarThresholdProgram q1CosScalarPrefix q1CosScalarPrefix0
  q1DyadicScalarWordProgram q1ScalarRitzThresholdProgram q1SchurInverseWordProgram

example (n w q b d : ℕ) (x : Reg (q1CosScalarInputWidth n w)) :
    q1CosScalarThresholdResult n w q b d x=
      q1ScalarRitzThresholdResult n (q1CosScalarWidth w q) q b d (q1CosScalarIntermediateInput n w q x) :=
  q1_cos_scalar_threshold_value n w q b d x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_scalar_threshold_value

example (n w q : ℕ) (x : Reg (q1CosScalarInputWidth n w)) :
    let U := q1CosScalarWidth w q
    let Y := q1CosScalarIntermediateInput n w q x
    let z := q1CosScalarInputValue n w x
    (∀ s : Fin 6, booleanSignedExprInputValue U (q1ScalarRitzRawInput n U Y) s=
      (![q1DyadicTNumerator (z 0) q q,q1DyadicTNumerator (z 1) q q,
        q1DyadicRNumerator (z 0) q q q,q1DyadicRNumerator (z 1) q q q,
        q1DyadicSNumerator (z 0) q q,q1DyadicSNumerator (z 1) q q] : Fin 6 → ℤ) s) ∧
      q1ScalarRitzRawFrequency n U Y=q1CosScalarRawFrequency n w x ∧
      q1ScalarRitzRawEntry n U Y=q1CosScalarRawEntry n w x :=
  q1_cos_scalar_produced_values n w q x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_scalar_produced_values

example (n w q b d : ℕ) (x : Reg (q1CosScalarInputWidth n w)) :
    let p := q1CosScalarThresholdProgram n w q b d
    booleanDAGValue p.graph x p.zero=false :=
  q1_cos_scalar_threshold_zero n w q b d x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_scalar_threshold_zero

example (n w q b d : ℕ) :
    let C := q1CosScalarNodeBound n w q b d
    let p := q1CosScalarThresholdProgram n w q b d
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+b+6 ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧
      q1CosScalarInputWidth n w+p.nodes+(b+6) ≤ 2*(w+1)+2*n+4+C+b+6 :=
  q1_cos_scalar_threshold_resources n w q b d

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_scalar_threshold_resources

example (n w q b d : ℕ) (x : Reg (q1CosScalarInputWidth n w)) (y : Reg (b+6)) :
    let M := q1CosScalarInputWidth n w
    let p := q1CosScalarThresholdProgram n w q b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x (fun j => y j ^^ q1CosScalarThresholdResult n w q b d x j)) :=
  q1_cos_scalar_threshold_basis n w q b d x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_scalar_threshold_basis

example (n w q b d : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1CosScalarInputWidth n w) × Reg (b+6))) :
    let M := q1CosScalarInputWidth n w
    let p := q1CosScalarThresholdProgram n w q b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed M p.nodes (b+6) ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) xy.1 (fun j => xy.2 j ^^ q1CosScalarThresholdResult n w q b d xy.1 j)) :=
  q1_cos_scalar_threshold_coherent n w q b d ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_scalar_threshold_coherent

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1CosScalarThresholdResult N.size (q1CosRitzCosWidth N B) (q1ScalarRitzPrecision N B) b d
      (q1CosRitzInput N j l B i k)=
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) :=
  q1_cos_ritz_threshold_word N j l B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_ritz_threshold_word

private def cosWord (w : ℕ) (z : ℤ) : Reg (w+1) :=
  Fin.snoc (booleanWordEncode w z.natAbs) (decide (z<0))
private def cosInput (w : ℕ) (a b : Reg (w+1)) : Reg (q1CosScalarInputWidth 0 w) :=
  fun h => if hh : h.val < w+1 then a ⟨h.val,hh⟩
    else if hk : h.val < 2*(w+1) then b ⟨h.val-(w+1),by omega⟩ else false

example : (fun s : Fin 6 => booleanSignedExprInputValue (q1CosScalarWidth 2 0)
    (q1ScalarRitzRawInput 0 (q1CosScalarWidth 2 0) (q1CosScalarIntermediateInput 0 2 0 (cosInput 2 (cosWord 2 (1)) (cosWord 2 (-1))))) s) =
    (![0,0,1,-2,12,12] : Fin 6 → ℤ) := by
  funext s
  rw [(q1_cos_scalar_produced_values 0 2 0 (cosInput 2 (cosWord 2 (1)) (cosWord 2 (-1)))).1 s]
  fin_cases s <;> decide

example : (fun s : Fin 6 => booleanSignedExprInputValue (q1CosScalarWidth 2 0)
    (q1ScalarRitzRawInput 0 (q1CosScalarWidth 2 0) (q1CosScalarIntermediateInput 0 2 0 (cosInput 2 (cosWord 2 (3)) (cosWord 2 (-3))))) s) =
    (![-2,-2,4,-5,45,45] : Fin 6 → ℤ) := by
  funext s
  rw [(q1_cos_scalar_produced_values 0 2 0 (cosInput 2 (cosWord 2 (3)) (cosWord 2 (-3)))).1 s]
  fin_cases s <;> decide

example : (fun s : Fin 6 => booleanSignedExprInputValue (q1CosScalarWidth 2 0)
    (q1ScalarRitzRawInput 0 (q1CosScalarWidth 2 0) (q1CosScalarIntermediateInput 0 2 0 (cosInput 2 (cosWord 2 (2)) (cosWord 2 (-2))))) s) =
    (![-1,-1,3,-3,0,0] : Fin 6 → ℤ) := by
  funext s
  rw [(q1_cos_scalar_produced_values 0 2 0 (cosInput 2 (cosWord 2 (2)) (cosWord 2 (-2)))).1 s]
  fin_cases s <;> decide

example : (fun s : Fin 6 => booleanSignedExprInputValue (q1CosScalarWidth 2 1)
    (q1ScalarRitzRawInput 0 (q1CosScalarWidth 2 1) (q1CosScalarIntermediateInput 0 2 1 (cosInput 2 (cosWord 2 (1)) (cosWord 2 (-1))))) s) =
    (![3,3,1,-2,9,9] : Fin 6 → ℤ) := by
  funext s
  rw [(q1_cos_scalar_produced_values 0 2 1 (cosInput 2 (cosWord 2 (1)) (cosWord 2 (-1)))).1 s]
  fin_cases s <;> decide

-- The first physical input has a true sign bit and zero magnitude.
example : (fun s : Fin 6 => booleanSignedExprInputValue (q1CosScalarWidth 0 0)
    (q1ScalarRitzRawInput 0 (q1CosScalarWidth 0 0) (q1CosScalarIntermediateInput 0 0 0
      (cosInput 0 (fun _ => true) (fun _ => false)))) s) = (![3,3,0,0,3,3] : Fin 6 → ℤ) := by
  funext s
  rw [(q1_cos_scalar_produced_values 0 0 0 (cosInput 0 (fun _ => true) (fun _ => false))).1 s]
  fin_cases s <;> decide

example : q1CosScalarInputWidth 0 0=6 := by decide
example : q1CosRitzCosWidth 1 0=10 ∧ q1CosRitzPrefixWidth 1 0+4=28 := by decide
example : q1CosRitzCosWidth 4 0=14 ∧ q1CosRitzPrefixWidth 4 0+4=40 := by decide
example : QueryCount (reflectionCompile (booleanDAGSteps (q1CosScalarThresholdProgram 0 0 0 0 0).graph
    (q1CosScalarThresholdProgram 0 0 0 0 0).output))=0 :=
  (q1_cos_scalar_threshold_resources 0 0 0 0 0).2.2.2.1

example : (bitVecEquiv 12 (q1CosScalarThresholdResult (1:ℕ).size (q1CosRitzCosWidth 1 0)
    (q1ScalarRitzPrecision 1 0) 6 0 (q1CosRitzInput 1 0 0 0 (0,1) (0,1)))).val=2053 := by
  rw [q1_cos_ritz_threshold_word 1 0 0 0 0 6 (0,1) (0,1)]
  simp only [q1SignedThresholdWord,Equiv.apply_symm_apply,Fin.val_mk]
  decide

example : q1CosScalarThresholdResult (1:ℕ).size (q1CosRitzCosWidth 1 0)
    (q1ScalarRitzPrecision 1 0) 0 0 (q1CosRitzInput 1 0 0 0 (0,1) (0,1)) =
    q1SignedThresholdWord 0 (0) := by
  rw [q1_cos_ritz_threshold_word]
  congr 1

example : q1CosScalarThresholdResult (1:ℕ).size (q1CosRitzCosWidth 1 0)
    (q1ScalarRitzPrecision 1 0) 7 0 (q1CosRitzInput 1 0 0 0 (0,1) (0,1)) =
    q1SignedThresholdWord 7 (10) := by
  rw [q1_cos_ritz_threshold_word]
  congr 1

example : q1CosScalarThresholdResult 3 (q1CosRitzCosWidth 4 0) (q1ScalarRitzPrecision 4 0) 0 1
    (q1CosRitzInput 4 0 2 0 (0,1) (1,0)) =
    q1SignedThresholdWord 0 ((q1AngleRetainedAllRitzCorrectionScan 4 0 2 0 1 0).entries (0,1) (1,0)) :=
  q1_cos_ritz_threshold_word 4 0 2 0 1 0 (0,1) (1,0)

example : q1CosScalarThresholdResult 3 (q1CosRitzCosWidth 4 0) (q1ScalarRitzPrecision 4 0) 6 1
    (q1CosRitzInput 4 2 0 0 (1,1) (0,1)) =
    q1SignedThresholdWord 6 ((q1AngleRetainedAllRitzCorrectionScan 4 2 0 0 1 6).entries (1,1) (0,1)) :=
  q1_cos_ritz_threshold_word 4 2 0 0 1 6 (1,1) (0,1)

example (n w q b d : ℕ) (x : Reg (q1CosScalarInputWidth n w)) :
    let M := q1CosScalarInputWidth n w
    let p := q1CosScalarThresholdProgram n w q b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x (fun j => true ^^ q1CosScalarThresholdResult n w q b d x j)) :=
  q1_cos_scalar_threshold_basis n w q b d x (fun _ => true)
