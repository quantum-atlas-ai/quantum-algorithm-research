import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PowerScaleDescriptor
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

open QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
attribute [local irreducible] q1PowerTwo q1PowerLiteralDescriptor q1TaylorScaleDescriptor q1FixedExpScale
  q1CosWordControl q1PrecisionClipDivide

example (e : ℕ) :
    (q1PowerTwo e).value=2^e ∧ (q1PowerTwo e).value.size=e+1 :=
  q1_power_two_value e

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_power_two_value

example (e : ℕ) :
    (q1PowerTwo e).charge ≤ q1PowerTwoChargeBound e :=
  q1_power_two_resources e

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_power_two_resources

example (zeroWire oneWire w e : ℕ) :
    let r := q1PowerLiteralDescriptor zeroWire oneWire w e
    r.value.length=w+1 ∧
      (∀ k : Fin (w+1), r.value.getD k.val zeroWire=
        if (Fin.snoc (booleanWordEncode w (2^e)) false : Reg (w+1)) k then oneWire else zeroWire) ∧
      ∀ v ∈ r.value, v=zeroWire ∨ v=oneWire :=
  q1_power_literal_descriptor_value zeroWire oneWire w e

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_power_literal_descriptor_value

example (zeroWire oneWire w e : ℕ) :
    (q1PowerLiteralDescriptor zeroWire oneWire w e).charge ≤
      q1PowerLiteralDescriptorChargeBound zeroWire oneWire w e :=
  q1_power_literal_descriptor_resources zeroWire oneWire w e

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_power_literal_descriptor_resources

example (w q : ℕ) (k : Fin (q1PrecisionClipWorkWidth w q)) :
    (q1PowerLiteralDescriptor (q1PrecisionClipDivide w).zero.val (q1PrecisionClipOne w).val
      (q1PrecisionClipWorkWidth w q) q).value.getD k.val (q1PrecisionClipDivide w).zero.val=
      (q1PrecisionClipCap w q k).val :=
  q1_power_literal_clip_consumer w q k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_power_literal_clip_consumer

example (N n q : ℕ) (k : Fin (q+2)) :
    (q1PowerLiteralDescriptor (q1CosWordControl N n q).zero.val ((q1CosWordControl N n q).output 1).val
      (q+1) q).value.getD k.val (q1CosWordControl N n q).zero.val=
      (q1CosWordLiteral N n q k).val :=
  q1_power_literal_cos_consumer N n q k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_power_literal_cos_consumer

example (w a j : ℕ) :
    let D := q1FixedExpScale a
    let E := q1TaylorStepOperandWidth w D j
    let r := q1TaylorScaleDescriptor w a j
    r.scale=q1TaylorStepScale D j ∧ r.width=E ∧ r.value.length=E+1 ∧
      ∀ k : Fin (E+1), r.value.getD k.val (7*(w+1))=
        (q1TaylorStepSource w D j (q1TaylorStepLiteralSlot w D j k)).val :=
  q1_taylor_scale_descriptor_value w a j

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_taylor_scale_descriptor_value

example (w a j : ℕ) :
    let S := w+a+j.size+16
    let r := q1TaylorScaleDescriptor w a j
    r.charge ≤ q1TaylorScaleDescriptorChargeBound w a j ∧ r.width ≤ 2*S ∧ r.scale.size ≤ S :=
  q1_taylor_scale_descriptor_resources w a j

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_taylor_scale_descriptor_resources

attribute [local semireducible] q1PowerTwo q1PowerLiteralDescriptor q1TaylorScaleDescriptor q1FixedExpScale

example : (q1PowerTwo 0).value=1 ∧ (q1PowerTwo 0).charge=64 := by decide
example : (q1PowerTwo 1).value=2 ∧ (q1PowerTwo 1).charge=208 := by decide
example : (q1PowerTwo 2).value=4 ∧ (q1PowerTwo 2).charge=416 := by decide
example : (q1PowerTwo 8).value=256 ∧ (q1PowerTwo 8).value.size=9 := by decide
example : (q1PowerLiteralDescriptor 7 42 0 0).value=[7] := by decide
example : (q1PowerLiteralDescriptor 7 42 1 0).value=[42,7] := by decide
example : (q1PowerLiteralDescriptor 7 42 2 3).value=[7,7,7] := by decide
example : (q1PowerLiteralDescriptor 7 42 4 3).value=[7,7,7,42,7] := by decide
example : (q1PowerLiteralDescriptor 7 7 4 3).value=[7,7,7,7,7] := by decide
example : (q1TaylorScaleDescriptor 0 0 0).scale=32 ∧ (q1TaylorScaleDescriptor 0 0 0).width=7 ∧
    (q1TaylorScaleDescriptor 0 0 0).value=[7,7,7,7,7,8,7,7] := by decide
example : (q1TaylorScaleDescriptor 1 0 1).scale=64 ∧ (q1TaylorScaleDescriptor 1 0 1).width=8 ∧
    (q1TaylorScaleDescriptor 1 0 1).value=[14,14,14,14,14,14,15,14,14] := by decide
example : (q1TaylorScaleDescriptor 2 1 2).scale=192 ∧ (q1TaylorScaleDescriptor 2 1 2).width=9 ∧
    (q1TaylorScaleDescriptor 2 1 2).value=[21,21,21,21,21,21,22,22,21,21] := by decide
