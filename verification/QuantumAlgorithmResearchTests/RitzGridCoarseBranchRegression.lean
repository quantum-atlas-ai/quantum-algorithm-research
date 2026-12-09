import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranch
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

example (V b : ℕ) (hb : b < V) (hV : 5 ≤ V) (e : Reg 4) :
    booleanZeroDetailValue V b hb hV e =
      (if booleanZeroDetailMask e then (2 : ℤ)^b else 0) / (booleanZeroDetailDivisor e : ℤ) :=
  boolean_zero_detail_value V b hb hV e

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_zero_detail_value

example (n w b d : ℕ) (x : Reg (booleanWordCoarseInputWidth n w)) :
    booleanWordCoarseFlag n w b d x =
      decide (booleanWordLSBValue (2*n) (booleanWordCoarseFrequency n w x) = 0) :=
  boolean_word_coarse_flag n w b d x

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_word_coarse_flag

example (n w b d : ℕ) (x : Reg (booleanWordCoarseInputWidth n w)) :
    let p := booleanWordCoarseProgram n w b d
    booleanDAGValue p.graph x p.zero = false :=
  boolean_word_coarse_zero n w b d x

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_word_coarse_zero

example (n w b d : ℕ) (x : Reg (booleanWordCoarseInputWidth n w)) :
    booleanWordCoarseValue n w b d x =
      if booleanWordLSBValue (2*n) (booleanWordCoarseFrequency n w x) = 0 then
        (if booleanZeroDetailMask (booleanWordCoarseEntry n w x) then (2 : ℤ)^b else 0) /
          (booleanZeroDetailDivisor (booleanWordCoarseEntry n w x) : ℤ)
      else booleanWordBilinearQuotientValue w b d (booleanWordCoarseCoefficients n w x) :=
  boolean_word_coarse_value n w b d x

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_word_coarse_value

example (n w b d : ℕ) :
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanWordCoarseProgram n w b d
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ 40*V^2+37*V+242*w^2+900*w+6*n+674 ∧ reflectionLegal gs ∧
      gs.length ≤ 1200*V^2+1111*V+7260*w^2+27000*w+180*n+20223 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      booleanWordCoarseInputWidth n w+p.nodes+(V+3) ≤ 40*V^2+38*V+242*w^2+916*w+8*n+697 :=
  boolean_word_coarse_resources n w b d

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_word_coarse_resources

example (n w b d : ℕ) (x : Reg (booleanWordCoarseInputWidth n w))
    (y : Reg (booleanWordBilinearQuotientWidth w b d+3)) :
    let M := booleanWordCoarseInputWidth n w
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanWordCoarseProgram n w b d
    Run (1 : Matrix (Reg (M+p.nodes+(V+3))) (Reg (M+p.nodes+(V+3))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (V+3) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (V+3) x (fun j => y j ^^ booleanWordCoarseResult n w b d x j)) :=
  boolean_word_coarse_basis n w b d x y

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_word_coarse_basis

example (n w b d : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (booleanWordCoarseInputWidth n w) × Reg (booleanWordBilinearQuotientWidth w b d+3))) :
    let M := booleanWordCoarseInputWidth n w
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanWordCoarseProgram n w b d
    Run (1 : Matrix (Reg (M+p.nodes+(V+3))) (Reg (M+p.nodes+(V+3))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (booleanDAGEmbed M p.nodes (V+3) ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (V+3) xy.1
        (fun j => xy.2 j ^^ booleanWordCoarseResult n w b d xy.1 j)) :=
  boolean_word_coarse_coherent n w b d ψ

#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_word_coarse_coherent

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

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![false,false,false,false]) = 0 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![false,false,false,false]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![false,false,true,false]) = 0 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![false,false,true,false]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![false,false,false,true]) = 0 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![false,false,false,true]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![false,false,true,true]) = 0 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![false,false,true,true]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![true,false,false,false]) = 0 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![true,false,false,false]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![true,false,true,false]) = 5 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![true,false,true,false]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![true,false,false,true]) = 0 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![true,false,false,true]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![true,false,true,true]) = 0 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![true,false,true,true]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![false,true,false,false]) = 0 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![false,true,false,false]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![false,true,true,false]) = 0 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![false,true,true,false]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![false,true,false,true]) = 5 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![false,true,false,true]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![false,true,true,true]) = 0 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![false,true,true,true]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![true,true,false,false]) = 0 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![true,true,false,false]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![true,true,true,false]) = 0 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![true,true,true,false]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![true,true,false,true]) = 0 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![true,true,false,true]
  exact h.trans (by decide)

example : booleanWordCoarseValue 0 0 6 0
    (booleanWordCoarseInput 0 0 (fun _ => true) (fun _ => false) ![true,true,true,true]) = 2 := by
  have h := zero_case 0 0 6 0 (fun _ => true) ![true,true,true,true]
  exact h.trans (by decide)

example : booleanWordCoarseValue 1 0 7 0
    (booleanWordCoarseInput 1 0 (fun _ => true) (fun _ => false) ![true,false,true,false]) = 10 := by
  have h := zero_case 1 0 7 0 (fun _ => true) ![true,false,true,false]
  exact h.trans (by decide)

example : booleanWordCoarseValue 1 0 7 0
    (booleanWordCoarseInput 1 0 (fun _ => true) (fun _ => false) ![true,true,true,true]) = 5 := by
  have h := zero_case 1 0 7 0 (fun _ => true) ![true,true,true,true]
  exact h.trans (by decide)

private def floorL : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ := fun _ => ![1,0,0]
private def floorW : Matrix (Fin 3) (Fin 3) ℤ := !![-1,0,0; 0,0,0; 0,0,0]
private def floorInput : Reg (16*(2+1)) := q1FormedQuotientInput 2 2 floorL floorW (0,0) (1,1)
private theorem old_negative : booleanWordBilinearQuotientValue 2 6 0 floorInput = -16 := by
  have h := q1_correction_formed_quotient_kernel 2 floorL floorW 0 6 2 2
    (by decide) (by decide) (by decide) (0,0) (1,1)
  exact h.trans (by decide)
example : booleanWordCoarseValue 1 2 6 0
    (booleanWordCoarseInput 1 2 floorInput ![true,false] ![true,true,true,true]) = -16 := by
  have h := nonzero_case 1 2 6 0 floorInput ![true,false] ![true,true,true,true] (by decide)
  exact h.trans old_negative
example : booleanWordCoarseValue 1 2 6 0
    (booleanWordCoarseInput 1 2 floorInput ![false,true] ![true,true,true,true]) = -16 := by
  have h := nonzero_case 1 2 6 0 floorInput ![false,true] ![true,true,true,true] (by decide)
  exact h.trans old_negative
example : booleanWordCoarseValue 1 2 6 0
    (booleanWordCoarseInput 1 2 floorInput (fun _ => false) ![true,true,true,true]) = 2 := by
  have h := zero_case 1 2 6 0 floorInput ![true,true,true,true]
  exact h.trans (by decide)

example : booleanWordCoarseFlag 0 0 6 0 (fun _ => true) = true := by
  rw [boolean_word_coarse_flag]
  decide
example : booleanWordCoarseFlag 1 2 6 0
    (booleanWordCoarseInput 1 2 floorInput ![false,true] ![true,true,true,true]) = false := by
  rw [boolean_word_coarse_flag,freq_view]
  decide
example :
    let p := booleanWordCoarseProgram 0 0 6 0
    booleanDAGValue p.graph (fun _ => true) p.zero = false := boolean_word_coarse_zero 0 0 6 0 _
example : (booleanWordCoarseProgram 0 0 6 0).nodes = 5513 := by decide
example : (booleanWordCoarseProgram 1 1 6 1).nodes = 11091 := by decide
example : booleanWordCoarseInputWidth 0 0+(booleanWordCoarseProgram 0 0 6 0).nodes+
    (booleanWordBilinearQuotientWidth 0 6 0+3) = 5548 := by decide
