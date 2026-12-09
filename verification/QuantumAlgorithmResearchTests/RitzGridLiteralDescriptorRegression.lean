import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiteralDescriptor
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

open QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
attribute [local irreducible] q1LiteralBits q1LiteralPointers q1AngleLiteralDescriptor gaussianIntegerPi

example (w : ℕ) (z : ℤ) :
    (q1LiteralBits w z).value.length=w+1 :=
  q1_literal_bits_length w z

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_literal_bits_length

example (w : ℕ) (z : ℤ) (k : Fin (w+1)) :
    (q1LiteralBits w z).value.getD k.val false=
      (Fin.snoc (booleanWordEncode w z.natAbs) (decide (z<0)) : Reg (w+1)) k :=
  q1_literal_bits_value w z k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_literal_bits_value

example (w : ℕ) (z : ℤ) :
    (q1LiteralBits w z).charge ≤ q1LiteralBitsChargeBound w z :=
  q1_literal_bits_resources w z

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_literal_bits_resources

example (zeroWire oneWire w : ℕ) (z : ℤ) :
    let r := q1LiteralPointers zeroWire oneWire w z
    r.value.length=w+1 ∧
      (∀ k : Fin (w+1), r.value.getD k.val zeroWire=
        if (Fin.snoc (booleanWordEncode w z.natAbs) (decide (z<0)) : Reg (w+1)) k then oneWire else zeroWire) ∧
      ∀ v ∈ r.value, v=zeroWire ∨ v=oneWire :=
  q1_literal_pointers_value zeroWire oneWire w z

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_literal_pointers_value

example (zeroWire oneWire w : ℕ) (z : ℤ) :
    (q1LiteralPointers zeroWire oneWire w z).charge ≤ q1LiteralPointersChargeBound zeroWire oneWire w z :=
  q1_literal_pointers_resources zeroWire oneWire w z

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_literal_pointers_resources

example (N n q : ℕ) :
    let W := q1AngleWordMagnitudeWidth N n q
    let R := q1AngleWordDivWidth N n q q
    let r := q1AngleLiteralDescriptor N n q
    r.magnitudeWidth=W ∧ r.divWidth=R ∧ r.numerator.length=W+1 ∧ r.denominator.length=R+1 ∧
      (∀ k : Fin (W+1), r.numerator.getD k.val n=(q1AngleWordLiteral n W (gaussianIntegerPi q).numerator k).val) ∧
      ∀ k : Fin (R+1), r.denominator.getD k.val n=
        (q1AngleWordLiteral n R (((gaussianIntegerPi q).denominator*N:ℕ):ℤ) k).val :=
  q1_angle_literal_descriptor_value N n q

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_literal_descriptor_value

example (N n q : ℕ) :
    let S := q+N.size+n+16
    let r := q1AngleLiteralDescriptor N n q
    r.charge ≤ q1AngleLiteralDescriptorChargeBound N n q ∧
      r.magnitudeWidth ≤ 32*S^2 ∧ r.divWidth ≤ 65*S^2 :=
  q1_angle_literal_descriptor_resources N n q

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_literal_descriptor_resources

attribute [local semireducible] q1LiteralBits q1LiteralPointers

example : (q1LiteralBits 0 0).value=[false] := by decide
example : (q1LiteralBits 0 (-8)).value=[true] := by decide
example : (q1LiteralBits 2 (-8)).value=[false,false,true] := by decide
example : (q1LiteralBits 4 13).value=[true,false,true,true,false] := by decide
example : (q1LiteralBits 4 (-13)).value=[true,false,true,true,true] := by decide
example : (q1LiteralPointers 7 42 4 (-13)).value=[42,7,42,42,42] := by decide
example : (q1LiteralPointers 7 7 4 (-13)).value=[7,7,7,7,7] := by decide

example (n q : ℕ) (k : Fin (q1AngleWordDivWidth 0 n q q+1)) :
    (q1AngleLiteralDescriptor 0 n q).denominator.getD k.val n=
      (q1AngleWordLiteral n (q1AngleWordDivWidth 0 n q q) 0 k).val := by
  simpa only [Nat.mul_zero,Nat.cast_zero] using (q1_angle_literal_descriptor_value 0 n q).2.2.2.2.2 k

example (N n q : ℕ) :
    (q1AngleLiteralDescriptor N n q).magnitudeWidth=q1AngleWordMagnitudeWidth N n q :=
  (q1_angle_literal_descriptor_value N n q).1
example (N n q : ℕ) (k : Fin (q1AngleWordMagnitudeWidth N n q+1)) :
    (q1AngleLiteralDescriptor N n q).numerator.getD k.val n=
      (q1AngleWordLiteral n (q1AngleWordMagnitudeWidth N n q) (gaussianIntegerPi q).numerator k).val :=
  (q1_angle_literal_descriptor_value N n q).2.2.2.2.1 k
