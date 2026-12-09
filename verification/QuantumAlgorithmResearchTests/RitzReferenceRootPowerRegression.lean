import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootPower
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootNorm
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.ReferenceRootPower
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurReferenceRootMean.program
  ShiftedSchurReferenceRootRun.program ShiftedSchurReferenceRootArguments.program
  ShiftedSchurPaidCodePredicate.program ShiftedSchurMaterialThreshold.program
  ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram

/-- The actual three-word corner is tested against the literal material-mean
sandwich, rather than an arbitrary matrix supplied as a correct power. -/
example (n t J q u : ℕ) (ell a b sigma : ℚ) (H d : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let X := Matrix.diagonal (fun z : ValidLabel n =>
      (ShiftedSchurReferenceRootAccess.actualValue n u z : ℂ))
    let T := (ShiftedSchurMaterialSandwich.Vhat n t)ᴴ * Matrix.diagonal
      (fun x : Reg (ShiftedSchurCellColumn.width n t) =>
        (ShiftedSchurMaterialMean.value n J q a b sigma H
          (ShiftedSchurMaterialFrame.selected (ShiftedSchurMaterialFrame.actualInputs n
            (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)) x) : ℂ)) *
      ShiftedSchurMaterialSandwich.Vhat n t
    (ShiftedSchurReferenceRootPower.frame n t J q u a b sigma H d)ᴴ *
      reflectionProgramMatrix (ShiftedSchurReferenceRootPower.whole n t J q u a b sigma H d) *
      ShiftedSchurReferenceRootPower.frame n t J q u a b sigma H d = X*T^d*X :=
  ShiftedSchurReferenceRootPower.actual_corner n t J q u ell a b sigma H d hell ha hb hH

example (n t J q u : ℕ) (a b sigma : ℚ) (H d : ℕ) :
    (ShiftedSchurReferenceRootPower.frame n t J q u a b sigma H d)ᴴ *
      ShiftedSchurReferenceRootPower.frame n t J q u a b sigma H d=1 :=
  ShiftedSchurReferenceRootPower.frame_isometry n t J q u a b sigma H d

/-- Zero material rounds still execute TWO roots, so the successful corner
is X squared. It is not the identity word on the whole workspace. -/
example (n t J q u : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    (ShiftedSchurReferenceRootPower.frame n t J q u a b sigma H 0)ᴴ *
      reflectionProgramMatrix (ShiftedSchurReferenceRootPower.whole n t J q u a b sigma H 0) *
      ShiftedSchurReferenceRootPower.frame n t J q u a b sigma H 0 =
        (ShiftedSchurReferenceRootPower.X n u)^2 := by
  simpa only [pow_zero,Matrix.mul_one,pow_two] using
    ShiftedSchurReferenceRootPower.actual_corner n t J q u ell a b sigma H 0 hell ha hb hH

example (n t J q u : ℕ) (a b sigma : ℚ) (H d : ℕ) :
    let p := ShiftedSchurPaidSquare.material n J q a b sigma H
    let L := d*((ShiftedSchurPaidSquare.oldSteps n t J q a b sigma H).length+
        (PaidFilterSquare.checkSteps (ShiftedSchurPaidSquare.checker n t p)).length)+
      2*(ShiftedSchurReferenceRootAccess.steps n u).length
    reflectionLegal (ShiftedSchurReferenceRootPower.whole n t J q u a b sigma H d) ∧
      (ShiftedSchurReferenceRootPower.whole n t J q u a b sigma H d).length=L ∧
      QueryCount (reflectionCompile (ShiftedSchurReferenceRootPower.whole n t J q u a b sigma H d))=0 ∧
      GateCount (reflectionCompile (ShiftedSchurReferenceRootPower.whole n t J q u a b sigma H d))=L ∧
      reflectionProgramMatrix (ShiftedSchurReferenceRootPower.whole n t J q u a b sigma H d) ∈
        Matrix.unitaryGroup (Reg (RootPowerBanks.width
          (ShiftedSchurReferenceRootPower.V n t J q a b sigma H d)
          (ShiftedSchurReferenceRootPower.A n u))) ℂ :=
  ShiftedSchurReferenceRootPower.actual_resources n t J q u a b sigma H d

example (n u : ℕ) : ‖ShiftedSchurReferenceRootPower.X n u‖ ≤ Real.sqrt 5 / 4 :=
  ShiftedSchurReferenceRootNorm.actual_norm n u

#print axioms ShiftedSchurPaidPower.actual_ritz_power
#print axioms ShiftedSchurPaidPower.actual_ritz_power_cost
#print axioms ShiftedSchurPaidPower.actual_ritz_power_root_prefix
#print axioms ShiftedSchurReferenceRootPower.actual_corner
#print axioms ShiftedSchurReferenceRootPower.frame_isometry
#print axioms ShiftedSchurReferenceRootPower.actual_resources
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.ReferenceRootPower
