import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PiDispatch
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
attribute [local irreducible] q1PiDispatchProgram q1PiDispatchPrefix q1PiDispatchStep q1PiDispatchWidth
  q1AnglePiProgram q1AngleWordProgram q1AngleWordMul booleanWordMuxDAG

example (w b : ℕ) (x : Reg (w+1)) :
    let U := q1PiDispatchWidth w b
    let k := b+(q1DyadicScalarInputValue w x).natAbs.size+2
    q1PiDispatchResult w b x=q1PiDispatchEncode U k ∧
      ∀ s : Fin 2, q1PiDispatchDecode U (q1PiDispatchResult w b x) s=
        (![(gaussianIntegerPi k).numerator,((gaussianIntegerPi k).denominator : ℤ)] : Fin 2 → ℤ) s :=
  q1_pi_dispatch_value w b x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_pi_dispatch_value

example (w b : ℕ) (x : Reg (w+1)) :
    let P := q1PiDispatchProgram w b
    booleanDAGValue P.graph x P.zero=false :=
  q1_pi_dispatch_zero w b x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_pi_dispatch_zero

example (w b : ℕ) :
    let U := q1PiDispatchWidth w b
    let C := q1PiDispatchNodeBound w b
    let P := q1PiDispatchProgram w b
    let gs := booleanDAGSteps P.graph P.output
    U ≤ 16*(b+w+10)^2+1 ∧ P.nodes ≤ C ∧ reflectionLegal gs ∧
      gs.length ≤ 30*C+2*(16*(b+w+10)^2+2) ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧ w+1+P.nodes+2*(U+1) ≤ w+1+C+2*(16*(b+w+10)^2+2) :=
  q1_pi_dispatch_resources w b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_pi_dispatch_resources

example (w b : ℕ) (x : Reg (w+1)) (y : Reg (2*(q1PiDispatchWidth w b+1))) :
    let O := 2*(q1PiDispatchWidth w b+1)
    let P := q1PiDispatchProgram w b
    Run (1 : Matrix (Reg (w+1+P.nodes+O)) (Reg (w+1+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (w+1) P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (w+1) P.nodes O x (fun j => y j ^^ q1PiDispatchResult w b x j)) :=
  q1_pi_dispatch_basis w b x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_pi_dispatch_basis

example (w b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (w+1) × Reg (2*(q1PiDispatchWidth w b+1)))) :
    let O := 2*(q1PiDispatchWidth w b+1)
    let P := q1PiDispatchProgram w b
    Run (1 : Matrix (Reg (w+1+P.nodes+O)) (Reg (w+1+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed (w+1) P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (w+1) P.nodes O xy.1 (fun j => xy.2 j ^^ q1PiDispatchResult w b xy.1 j)) :=
  q1_pi_dispatch_coherent w b ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_pi_dispatch_coherent

example (N n a p b : ℕ) (x : Reg n) :
    let w := q1AngleWordDivWidth N n a p+2
    let U := q1PiDispatchWidth w b
    let P := q1AnglePiProgram N n a p b
    let k := b+(q1AngleScan (gaussianIntegerPi p) N (booleanWordLSBValue n x) a).quotient.natAbs.size+2
    (fun j => booleanDAGValue P.graph x (q1AnglePiAngle N n a p b j))=q1AngleWordResult N n a p x ∧
      q1AnglePiResult N n a p b x=q1PiDispatchEncode U k ∧
      ∀ s : Fin 2, q1PiDispatchDecode U (q1AnglePiResult N n a p b x) s=
        (![(gaussianIntegerPi k).numerator,((gaussianIntegerPi k).denominator : ℤ)] : Fin 2 → ℤ) s :=
  q1_angle_pi_value N n a p b x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_pi_value

example (N n a p b : ℕ) (x : Reg n) :
    let P := q1AnglePiProgram N n a p b
    booleanDAGValue P.graph x P.zero=false :=
  q1_angle_pi_zero N n a p b x

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_pi_zero

example (N n a p b : ℕ) :
    let w := q1AngleWordDivWidth N n a p+2
    let H := q1AnglePiHeightBound N n a p
    let U := q1PiDispatchWidth w b
    let C := q1AnglePiNodeBound N n a p b
    let P := q1AnglePiProgram N n a p b
    let gs := booleanDAGSteps P.graph P.output
    w ≤ H ∧ U ≤ 16*(b+H+10)^2+1 ∧ P.nodes ≤ C ∧ reflectionLegal gs ∧
      gs.length ≤ 30*C+2*(16*(b+H+10)^2+2) ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧ n+P.nodes+2*(U+1) ≤ n+C+2*(16*(b+H+10)^2+2) :=
  q1_angle_pi_resources N n a p b

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_pi_resources

example (N n a p b : ℕ) (x : Reg n)
    (y : Reg (2*(q1PiDispatchWidth (q1AngleWordDivWidth N n a p+2) b+1))) :
    let O := 2*(q1PiDispatchWidth (q1AngleWordDivWidth N n a p+2) b+1)
    let P := q1AnglePiProgram N n a p b
    Run (1 : Matrix (Reg (n+P.nodes+O)) (Reg (n+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O x (fun j => y j ^^ q1AnglePiResult N n a p b x j)) :=
  q1_angle_pi_basis N n a p b x y

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_pi_basis

example (N n a p b : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*(q1PiDispatchWidth (q1AngleWordDivWidth N n a p+2) b+1)))) :
    let O := 2*(q1PiDispatchWidth (q1AngleWordDivWidth N n a p+2) b+1)
    let P := q1AnglePiProgram N n a p b
    Run (1 : Matrix (Reg (n+P.nodes+O)) (Reg (n+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed n P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O xy.1 (fun j => xy.2 j ^^ q1AnglePiResult N n a p b xy.1 j)) :=
  q1_angle_pi_coherent N n a p b ψ

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_pi_coherent

private def signedWord (w : ℕ) (z : ℤ) : Reg (w+1) :=
  Fin.snoc (booleanWordEncode w z.natAbs) (decide (z<0))

example (s : Fin 2) : q1PiDispatchDecode (q1PiDispatchWidth 3 0) (q1PiDispatchResult 3 0 (signedWord 3 (0))) s =
    (![(gaussianIntegerPi 2).numerator,((gaussianIntegerPi 2).denominator : ℤ)] : Fin 2 → ℤ) s := by
  rw [(q1_pi_dispatch_value 3 0 (signedWord 3 (0))).2 s]
  have hk : 0+(q1DyadicScalarInputValue 3 (signedWord 3 (0))).natAbs.size+2=2 := by decide
  rw [hk]

example (s : Fin 2) : q1PiDispatchDecode (q1PiDispatchWidth 3 0) (q1PiDispatchResult 3 0 (signedWord 3 (1))) s =
    (![(gaussianIntegerPi 3).numerator,((gaussianIntegerPi 3).denominator : ℤ)] : Fin 2 → ℤ) s := by
  rw [(q1_pi_dispatch_value 3 0 (signedWord 3 (1))).2 s]
  have hk : 0+(q1DyadicScalarInputValue 3 (signedWord 3 (1))).natAbs.size+2=3 := by decide
  rw [hk]

example (s : Fin 2) : q1PiDispatchDecode (q1PiDispatchWidth 3 0) (q1PiDispatchResult 3 0 (signedWord 3 (5))) s =
    (![(gaussianIntegerPi 5).numerator,((gaussianIntegerPi 5).denominator : ℤ)] : Fin 2 → ℤ) s := by
  rw [(q1_pi_dispatch_value 3 0 (signedWord 3 (5))).2 s]
  have hk : 0+(q1DyadicScalarInputValue 3 (signedWord 3 (5))).natAbs.size+2=5 := by decide
  rw [hk]

example (s : Fin 2) : q1PiDispatchDecode (q1PiDispatchWidth 3 1) (q1PiDispatchResult 3 1 (signedWord 3 (-4))) s =
    (![(gaussianIntegerPi 6).numerator,((gaussianIntegerPi 6).denominator : ℤ)] : Fin 2 → ℤ) s := by
  rw [(q1_pi_dispatch_value 3 1 (signedWord 3 (-4))).2 s]
  have hk : 1+(q1DyadicScalarInputValue 3 (signedWord 3 (-4))).natAbs.size+2=6 := by decide
  rw [hk]

example (s : Fin 2) : q1PiDispatchDecode (q1PiDispatchWidth 3 2) (q1PiDispatchResult 3 2 (signedWord 3 (7))) s =
    (![(gaussianIntegerPi 7).numerator,((gaussianIntegerPi 7).denominator : ℤ)] : Fin 2 → ℤ) s := by
  rw [(q1_pi_dispatch_value 3 2 (signedWord 3 (7))).2 s]
  have hk : 2+(q1DyadicScalarInputValue 3 (signedWord 3 (7))).natAbs.size+2=7 := by decide
  rw [hk]

example (s : Fin 2) : q1PiDispatchDecode (q1PiDispatchWidth 3 0) (q1PiDispatchResult 3 0 (signedWord 3 (-5))) s =
    (![(gaussianIntegerPi 5).numerator,((gaussianIntegerPi 5).denominator : ℤ)] : Fin 2 → ℤ) s := by
  rw [(q1_pi_dispatch_value 3 0 (signedWord 3 (-5))).2 s]
  have hk : 0+(q1DyadicScalarInputValue 3 (signedWord 3 (-5))).natAbs.size+2=5 := by decide
  rw [hk]

example (s : Fin 2) : q1PiDispatchDecode (q1PiDispatchWidth 1 0) (q1PiDispatchResult 1 0 (signedWord 1 (1))) s =
    (![(gaussianIntegerPi 3).numerator,((gaussianIntegerPi 3).denominator : ℤ)] : Fin 2 → ℤ) s := by
  rw [(q1_pi_dispatch_value 1 0 (signedWord 1 (1))).2 s]
  have hk : 0+(q1DyadicScalarInputValue 1 (signedWord 1 (1))).natAbs.size+2=3 := by decide
  rw [hk]

-- The only raw bit is the true physical sign of zero.
example (s : Fin 2) : q1PiDispatchDecode (q1PiDispatchWidth 0 0) (q1PiDispatchResult 0 0 (fun _ => true)) s =
    (![(gaussianIntegerPi 2).numerator,((gaussianIntegerPi 2).denominator : ℤ)] : Fin 2 → ℤ) s := by
  rw [(q1_pi_dispatch_value 0 0 (fun _ => true)).2 s]
  have hk : 0+(q1DyadicScalarInputValue 0 (fun _ => true)).natAbs.size+2=2 := by decide
  rw [hk]

example (n a p b : ℕ) (x : Reg n) :
    q1AnglePiResult 0 n a p b x =
      q1PiDispatchEncode (q1PiDispatchWidth (q1AngleWordDivWidth 0 n a p+2) b) (b+2) := by
  have hq : (q1AngleScan (gaussianIntegerPi p) 0 (booleanWordLSBValue n x) a).quotient=0 := by
    rw [(q1_angle_scan_value _ _ _ _).2.2]
    simp
  have h := (q1_angle_pi_value 0 n a p b x).2.1
  simpa only [hq,Int.natAbs_zero,Nat.size_zero,add_zero] using h

example (s : Fin 2) :
    q1PiDispatchDecode (q1PiDispatchWidth (q1AngleWordDivWidth 4 3 0 0+2) 0)
      (q1AnglePiResult 4 3 0 0 0 (booleanWordEncode 3 3)) s =
      (![(gaussianIntegerPi 4).numerator,((gaussianIntegerPi 4).denominator : ℤ)] : Fin 2 → ℤ) s := by
  have h := (q1_angle_pi_value 4 3 0 0 0 (booleanWordEncode 3 3)).2.2 s
  have hq : (q1AngleScan (gaussianIntegerPi 0) 4 (booleanWordLSBValue 3 (booleanWordEncode 3 3)) 0).quotient=2 := by
    rw [(q1_angle_scan_value _ _ _ _).2.2,boolean_word_encode_exact 3 3 (by decide)]
    decide
  have hk : 0+(q1AngleScan (gaussianIntegerPi 0) 4 (booleanWordLSBValue 3 (booleanWordEncode 3 3)) 0).quotient.natAbs.size+2=4 := by
    rw [hq]
    decide
  simpa only [hk] using h

example (N n a p b : ℕ) (x : Reg n) :
    (fun j => booleanDAGValue (q1AnglePiProgram N n a p b).graph x (q1AnglePiAngle N n a p b j)) =
      q1AngleWordResult N n a p x := (q1_angle_pi_value N n a p b x).1
example : QueryCount (reflectionCompile (booleanDAGSteps (q1PiDispatchProgram 0 0).graph
    (q1PiDispatchProgram 0 0).output))=0 := (q1_pi_dispatch_resources 0 0).2.2.2.2.1
example : QueryCount (reflectionCompile (booleanDAGSteps (q1AnglePiProgram 0 0 0 0 0).graph
    (q1AnglePiProgram 0 0 0 0 0).output))=0 := (q1_angle_pi_resources 0 0 0 0 0).2.2.2.2.2.1

example (N n a p b : ℕ) (x : Reg n) :
    let O := 2*(q1PiDispatchWidth (q1AngleWordDivWidth N n a p+2) b+1)
    let P := q1AnglePiProgram N n a p b
    Run (1 : Matrix (Reg (n+P.nodes+O)) (Reg (n+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O x (fun _ => true))) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O x (fun j => true ^^ q1AnglePiResult N n a p b x j)) :=
  q1_angle_pi_basis N n a p b x (fun _ => true)
