import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyRitzThreshold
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
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1FrequencyRitzThresholdProgram q1FrequencyRitzPrefix q1FrequencyRitzPrefix0
  q1CosWordProgram q1CosScalarThresholdProgram

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ)
    (i k : Fin 2 × Fin 2) (x : Reg (q1CosScalarInputWidth N.size (q1CosRitzCosWidth N B)))
    (hc : ∀ s : Fin 2, q1CosScalarInputValue N.size (q1CosRitzCosWidth N B) x s=
      (![q1AngleCosineNumerator N j (q1ScalarRitzPrecision N B) (q1ScalarRitzPrecision N B) (q1ScalarRitzPrecision N B),
        q1AngleCosineNumerator N l (q1ScalarRitzPrecision N B) (q1ScalarRitzPrecision N B) (q1ScalarRitzPrecision N B)] : Fin 2 → ℤ) s)
    (hf : q1CosScalarRawFrequency N.size (q1CosRitzCosWidth N B) x=
      booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val))
    (he : q1CosScalarRawEntry N.size (q1CosRitzCosWidth N B) x=q1FormedEntryBits i k) :
    q1CosScalarThresholdResult N.size (q1CosRitzCosWidth N B) (q1ScalarRitzPrecision N B) b d x=
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) :=
  q1_cos_ritz_threshold_of_raw N j l B d b i k x hc hf he

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_cos_ritz_threshold_of_raw

example (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    let U := q1CosScalarWidth (q+1) q
    let X := q1FrequencyRitzIntermediateInput N n q x
    let Y := q1FrequencyRitzScalarInput N n q x
    let z := fun s : Fin 2 => q1CosWordExpected N n q (q1FrequencyRitzFrequency n x s)
    (∀ s : Fin 2, q1CosScalarInputValue n (q+1) X s=z s) ∧
      (∀ s : Fin 6, booleanSignedExprInputValue U (q1ScalarRitzRawInput n U Y) s=
        (![q1DyadicTNumerator (z 0) q q,q1DyadicTNumerator (z 1) q q,
          q1DyadicRNumerator (z 0) q q q,q1DyadicRNumerator (z 1) q q q,
          q1DyadicSNumerator (z 0) q q,q1DyadicSNumerator (z 1) q q] : Fin 6 → ℤ) s) ∧
      q1ScalarRitzRawFrequency n U Y=q1FrequencyRitzRawFrequency n x ∧
      q1ScalarRitzRawEntry n U Y=q1FrequencyRitzRawEntry n x :=
  q1_frequency_ritz_produced_values N n q x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_frequency_ritz_produced_values

example (N n q b d : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    let P := q1FrequencyRitzThresholdProgram N n q b d
    booleanDAGValue P.graph x P.zero=false :=
  q1_frequency_ritz_threshold_zero N n q b d x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_frequency_ritz_threshold_zero

example (N n q b d : ℕ) :
    let C := q1FrequencyRitzNodeBound N n q b d
    let M := q1FrequencyRitzInputWidth n
    let P := q1FrequencyRitzThresholdProgram N n q b d
    let gs := booleanDAGSteps P.graph P.output
    P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+b+6 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      M+P.nodes+(b+6) ≤ M+C+b+6 :=
  q1_frequency_ritz_threshold_resources N n q b d

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_frequency_ritz_threshold_resources

example (N n q b d : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) (y : Reg (b+6)) :
    let M := q1FrequencyRitzInputWidth n
    let O := b+6
    let P := q1FrequencyRitzThresholdProgram N n q b d
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => y k ^^ q1FrequencyRitzThresholdResult N n q b d x k)) :=
  q1_frequency_ritz_threshold_basis N n q b d x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_frequency_ritz_threshold_basis

example (N n q b d : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1FrequencyRitzInputWidth n) × Reg (b+6))) :
    let M := q1FrequencyRitzInputWidth n
    let O := b+6
    let P := q1FrequencyRitzThresholdProgram N n q b d
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed M P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O xy.1 (fun k => xy.2 k ^^ q1FrequencyRitzThresholdResult N n q b d xy.1 k)) :=
  q1_frequency_ritz_threshold_coherent N n q b d ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_frequency_ritz_threshold_coherent

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1FrequencyRitzThresholdResult N N.size (q1ScalarRitzPrecision N B) b d (q1FrequencyRitzInput N j l i k)=
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k) :=
  q1_frequency_ritz_threshold_word N j l B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_frequency_ritz_threshold_word

example : q1FrequencyRitzInputWidth (1:ℕ).size=6 := by decide
example : q1FrequencyRitzInputWidth (4:ℕ).size=10 := by decide

example : q1FrequencyRitzFrequency 3
    (q1FrequencyRitzInput 4 1 2 (1,0) (0,1)) 0=booleanWordEncode 3 1 := by decide
example : q1FrequencyRitzFrequency 3
    (q1FrequencyRitzInput 4 1 2 (1,0) (0,1)) 1=booleanWordEncode 3 2 := by decide
example : q1FrequencyRitzRawFrequency 3
    (q1FrequencyRitzInput 4 1 2 (1,0) (0,1))=
      booleanWordAdderInput 3 (booleanWordEncode 3 1) (booleanWordEncode 3 2) := by decide
example : q1FrequencyRitzRawEntry 3
    (q1FrequencyRitzInput 4 1 2 (1,0) (0,1))=q1FormedEntryBits (1,0) (0,1) := by decide

example (x : Reg (q1FrequencyRitzInputWidth 0)) :
    q1CosScalarInputValue 0 1 (q1FrequencyRitzIntermediateInput 0 0 0 x) 0=(1:ℤ) := by
  have h := (q1_frequency_ritz_produced_values 0 0 0 x).1 0
  have hz : booleanWordLSBValue 0 (q1FrequencyRitzFrequency 0 x 0)=0 := by
    rw [boolean_word_lsb_value]
    simp
  simpa only [q1CosWordExpected,hz,ite_true,pow_zero] using h

example (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1FrequencyRitzThresholdResult 1 1 (q1ScalarRitzPrecision 1 B) b d (q1FrequencyRitzInput 1 0 0 i k)=
      q1SignedThresholdWord b ((q1AngleRetainedAllRitzCorrectionScan 1 0 0 B d b).entries i k) :=
  q1_frequency_ritz_threshold_word 1 0 0 B d b i k

example : QueryCount (reflectionCompile (booleanDAGSteps
    (q1FrequencyRitzThresholdProgram 0 0 0 0 0).graph (q1FrequencyRitzThresholdProgram 0 0 0 0 0).output))=0 :=
  (q1_frequency_ritz_threshold_resources 0 0 0 0 0).2.2.2.1

example (N n q b d : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    let M := q1FrequencyRitzInputWidth n
    let O := b+6
    let P := q1FrequencyRitzThresholdProgram N n q b d
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => true ^^ q1FrequencyRitzThresholdResult N n q b d x k)) :=
  q1_frequency_ritz_threshold_basis N n q b d x (fun _ => true)
