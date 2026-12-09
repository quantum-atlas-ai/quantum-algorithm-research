import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThreshold
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FormedQuotient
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

open Qatlib Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators
set_option autoImplicit false

example (W m : ℕ) (hm : m ≤ W) (a : Reg W) :
    booleanWordLSBValue m (booleanWordLow W m hm a) = booleanWordLSBValue W a % 2^m :=
  boolean_word_low_value W m hm a

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_word_low_value

example (n w b d : ℕ)
    (x : Reg (booleanWordCoarseInputWidth n w)) :
    booleanWordThresholdOffsetValue n w b d x = booleanWordCoarseValue n w b d x + 32*(2:ℤ)^b :=
  boolean_word_threshold_offset_value n w b d x

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_word_threshold_offset_value

example (n w b d : ℕ)
    (x : Reg (booleanWordCoarseInputWidth n w)) :
    (bitVecEquiv (b+6) (booleanWordThresholdResult n w b d x)).val =
      (booleanWordCoarseValue n w b d x + 32*(2:ℤ)^b).natAbs % 2^(b+6) :=
  boolean_word_threshold_value n w b d x

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_word_threshold_value

example (n w b d : ℕ) (x : Reg (booleanWordCoarseInputWidth n w)) :
    let p := booleanWordThresholdProgram n w b d
    booleanDAGValue p.graph x p.zero = false :=
  boolean_word_threshold_zero n w b d x

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_word_threshold_zero

example (n w b d : ℕ) :
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanWordThresholdProgram n w b d
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ 40*V^2+68*V+242*w^2+900*w+6*n+749 ∧ reflectionLegal gs ∧
      gs.length ≤ 1200*V^2+2040*V+7260*w^2+27000*w+180*n+b+22476 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      booleanWordCoarseInputWidth n w+p.nodes+(b+6) ≤
        40*V^2+68*V+242*w^2+916*w+8*n+b+775 :=
  boolean_word_threshold_resources n w b d

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_word_threshold_resources

example (n w b d : ℕ) (x : Reg (booleanWordCoarseInputWidth n w))
    (y : Reg (b+6)) :
    let M := booleanWordCoarseInputWidth n w
    let p := booleanWordThresholdProgram n w b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x (fun j => y j ^^ booleanWordThresholdResult n w b d x j)) :=
  boolean_word_threshold_basis n w b d x y

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_word_threshold_basis

example (n w b d : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (booleanWordCoarseInputWidth n w) × Reg (b+6))) :
    let M := booleanWordCoarseInputWidth n w
    let p := booleanWordThresholdProgram n w b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (booleanDAGEmbed M p.nodes (b+6) ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) xy.1
        (fun j => xy.2 j ^^ booleanWordThresholdResult n w b d xy.1 j)) :=
  boolean_word_threshold_coherent n w b d ψ

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_word_threshold_coherent

private theorem coeff_view (n w : ℕ) (a : Reg (16*(w+1))) (f : Reg (2*n)) (e : Reg 4) :
    booleanWordCoarseCoefficients n w (booleanWordCoarseInput n w a f e) = a := by
  funext j
  simp only [booleanWordCoarseCoefficients,booleanWordCoarseInput,dite_eq_left j.isLt]
private theorem freq_view (n w : ℕ) (a : Reg (16*(w+1))) (f : Reg (2*n)) (e : Reg 4) :
    booleanWordCoarseFrequency n w (booleanWordCoarseInput n w a f e) = f := by
  funext j
  have h0 : ¬16*(w+1)+j.val < 16*(w+1) := by omega
  have h1 : 16*(w+1)+j.val < 16*(w+1)+2*n := by have := j.isLt; omega
  simp only [booleanWordCoarseFrequency,booleanWordCoarseInput,dite_eq_right h0,dite_eq_left h1,Nat.add_sub_cancel_left]
private theorem entry_view (n w : ℕ) (a : Reg (16*(w+1))) (f : Reg (2*n)) (e : Reg 4) :
    booleanWordCoarseEntry n w (booleanWordCoarseInput n w a f e) = e := by
  funext j
  have h0 : ¬16*(w+1)+2*n+j.val < 16*(w+1) := by omega
  have h1 : ¬16*(w+1)+2*n+j.val < 16*(w+1)+2*n := by omega
  simp only [booleanWordCoarseEntry,booleanWordCoarseInput,dite_eq_right h0,dite_eq_right h1,Nat.add_sub_cancel_left]

private theorem zero_case (n w b d : ℕ) (a : Reg (16*(w+1))) (e : Reg 4) :
    booleanWordCoarseValue n w b d (booleanWordCoarseInput n w a (fun _ => false) e) =
      (if booleanZeroDetailMask e then (2 : ℤ)^b else 0) / (booleanZeroDetailDivisor e : ℤ) := by
  rw [boolean_word_coarse_value,freq_view,entry_view]
  simp [boolean_word_lsb_value]
private theorem nonzero_case (n w b d : ℕ) (a : Reg (16*(w+1))) (f : Reg (2*n)) (e : Reg 4)
    (hf : booleanWordLSBValue (2*n) f ≠ 0) :
    booleanWordCoarseValue n w b d (booleanWordCoarseInput n w a f e) =
      booleanWordBilinearQuotientValue w b d a := by
  rw [boolean_word_coarse_value,freq_view,coeff_view,ite_eq_right hf]


-- Empty, full-width, and asymmetric low-bit projections.
example : booleanWordLSBValue 0 (booleanWordLow 0 0 (by omega) (fun _ => false)) = 0 := by
  rw [boolean_word_low_value]; decide
example : booleanWordLSBValue 2 (booleanWordLow 5 2 (by omega) ![true,false,true,true,true]) = 1 := by
  rw [boolean_word_low_value]; decide
example : booleanWordLSBValue 5 (booleanWordLow 5 5 (by omega) ![true,false,true,true,true]) = 29 := by
  rw [boolean_word_low_value]; decide

private def rawL : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ := fun _ => ![1,0,0]
private def rawW (z : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := fun i j => if i=0 ∧ j=0 then z else 0
private def rawInput (z : ℤ) : Reg (booleanWordCoarseInputWidth 1 6) :=
  booleanWordCoarseInput 1 6 (q1FormedQuotientInput 6 1 rawL (rawW z) (0,0) (0,0))
    ![true,false] (fun _ => false)
private theorem raw_coarse (z : ℤ) (hz : z.natAbs.size ≤ 6) :
    booleanWordCoarseValue 1 6 0 0 (rawInput z) =
      (q1IntegerRitzCorrectionScan 1 rawL (rawW z) 0 0).entries (0,0) (0,0) := by
  have hw : ∀ i j, (rawW z i j).natAbs.size ≤ 6 := by
    intro i j
    dsimp only [rawW]
    split_ifs
    · exact hz
    · decide
  have hv := q1_correction_formed_quotient_kernel 1 rawL (rawW z) 0 0 6 6
    (by decide) (by decide) hw (0,0) (0,0)
  rw [rawInput,nonzero_case 1 6 0 0 _ _ _ (by decide)]
  exact hv

example : booleanWordThresholdOffsetValue 1 6 0 0 (rawInput (-40)) = -8 := by
  rw [boolean_word_threshold_offset_value,raw_coarse (-40) (by decide)]
  decide
example : (bitVecEquiv 6 (booleanWordThresholdResult 1 6 0 0 (rawInput (-40)))).val = 8 := by
  rw [boolean_word_threshold_value,raw_coarse (-40) (by decide)]
  decide

example : booleanWordThresholdOffsetValue 1 6 0 0 (rawInput (-32)) = 0 := by
  rw [boolean_word_threshold_offset_value,raw_coarse (-32) (by decide)]
  decide
example : (bitVecEquiv 6 (booleanWordThresholdResult 1 6 0 0 (rawInput (-32)))).val = 0 := by
  rw [boolean_word_threshold_value,raw_coarse (-32) (by decide)]
  decide

example : booleanWordThresholdOffsetValue 1 6 0 0 (rawInput (-18)) = 14 := by
  rw [boolean_word_threshold_offset_value,raw_coarse (-18) (by decide)]
  decide
example : (bitVecEquiv 6 (booleanWordThresholdResult 1 6 0 0 (rawInput (-18)))).val = 14 := by
  rw [boolean_word_threshold_value,raw_coarse (-18) (by decide)]
  decide

example : booleanWordThresholdOffsetValue 1 6 0 0 (rawInput (18)) = 50 := by
  rw [boolean_word_threshold_offset_value,raw_coarse (18) (by decide)]
  decide
example : (bitVecEquiv 6 (booleanWordThresholdResult 1 6 0 0 (rawInput (18)))).val = 50 := by
  rw [boolean_word_threshold_value,raw_coarse (18) (by decide)]
  decide

-- Actual zero-detail coefficient 5 plus offset 2048: MSB positions 0,9,11.
private def detailInput : Reg (booleanWordCoarseInputWidth 0 0) :=
  booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![true,false,true,false]
example : booleanWordThresholdResult 0 0 6 0 detailInput =
    (fun j => decide (j.val=0 ∨ j.val=9 ∨ j.val=11)) := by
  apply (bitVecEquiv 12).injective
  apply Fin.ext
  rw [boolean_word_threshold_value]
  have hc : booleanWordCoarseValue 0 0 6 0 detailInput = 5 :=
    (zero_case 0 0 6 0 (fun _ => true) ![true,false,true,false]).trans (by decide)
  rw [hc]
  decide


example : (booleanWordThresholdProgram 0 0 6 0).nodes = 5960 := by decide
example : booleanWordCoarseInputWidth 0 0+(booleanWordThresholdProgram 0 0 6 0).nodes+12 = 5992 := by decide
example (x : Reg (booleanWordCoarseInputWidth 0 0)) :
    booleanDAGValue (booleanWordThresholdProgram 0 0 0 0).graph x
      (booleanWordThresholdProgram 0 0 0 0).zero = false := boolean_word_threshold_zero 0 0 0 0 x
