import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterPower
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPaidSquare
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootAccess
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPaidPower
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurPaidCodePredicate.program
  ShiftedSchurMaterialThreshold.program ShiftedSchurWeightSearch.program
  ShiftedSchurWeightPair.program ShiftedSchurBracketStep.program
  q1CosWordProgram booleanSignedExprProgram

private theorem material_word_legal (n t J q : ℕ) (a c sigma : ℚ) (H : ℕ) :
    reflectionLegal (ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H) :=
  (ShiftedSchurMaterialSandwich.resources (ShiftedSchurPaidSquare.material n J q a c sigma H)
    (ShiftedSchurMaterialFrame.actualInputs n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1))
    (ShiftedSchurCellFourier.steps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1))
    (ShiftedSchurCellFourier.resources n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)).1).1

theorem actual_ritz_power (n t J q : ℕ) (ell a c sigma : ℚ) (H d : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hc : ell ≤ c ∧ c ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let p := ShiftedSchurPaidSquare.material n J q a c sigma H
    let ck := ShiftedSchurPaidSquare.checker n t p
    let code := ShiftedSchurCodeImage.code n t p
    let gs := ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H
    (PaidFilterPower.frame ck d code)ᴴ * reflectionProgramMatrix (PaidFilterPower.wholeWord ck gs d) *
        PaidFilterPower.frame ck d code =
      (ShiftedSchurPaidSquare.T n t J q a c sigma H)^d := by
  let p := ShiftedSchurPaidSquare.material n J q a c sigma H
  let ck := ShiftedSchurPaidSquare.checker n t p
  let gs := ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H
  have h := PaidFilterPower.power_corner ck (ShiftedSchurCodeImage.code n t p)
    (ShiftedSchurPaidSquare.code_injective n t p) gs
    (material_word_legal n t J q a c sigma H) (ShiftedSchurPaidSquare.checker_value n t p) d
  rw [←ShiftedSchurCodeImage.frame_eq_padding] at h
  have ht := ShiftedSchurMaterialSandwich.code_corner n t J q ell a c sigma H hell ha hc hH
  dsimp only at ht
  change (ShiftedSchurCodeImage.frame n t p)ᴴ * reflectionProgramMatrix gs *
    ShiftedSchurCodeImage.frame n t p=ShiftedSchurPaidSquare.T n t J q a c sigma H at ht
  rw [ht] at h
  exact h

theorem actual_ritz_power_cost (n t J q : ℕ) (a c sigma : ℚ) (H d : ℕ) :
    let p := ShiftedSchurPaidSquare.material n J q a c sigma H
    let ck := ShiftedSchurPaidSquare.checker n t p
    let gs := ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H
    let w := ShiftedSchurCodeImage.W n t p
    reflectionLegal (PaidFilterPower.wholeWord ck gs d) ∧
      (PaidFilterPower.wholeWord ck gs d).length=d*(gs.length+(PaidFilterSquare.checkSteps ck).length) ∧
      (PaidFilterPower.wholeWord ck gs d).length ≤ d*(gs.length+30*(3*w+3*n+9)+1) ∧
      QueryCount (reflectionCompile (PaidFilterPower.wholeWord ck gs d))=0 ∧
      GateCount (reflectionCompile (PaidFilterPower.wholeWord ck gs d))=
        d*(gs.length+(PaidFilterSquare.checkSteps ck).length) ∧
      reflectionProgramMatrix (PaidFilterPower.wholeWord ck gs d) ∈
        Matrix.unitaryGroup (Reg (PaidFilterPower.width ck d)) ℂ ∧
      PaidFilterPower.width ck d=4*w+3*n+9+d := by
  let p := ShiftedSchurPaidSquare.material n J q a c sigma H
  let ck := ShiftedSchurPaidSquare.checker n t p
  have hr := PaidFilterPower.resources ck (ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H)
    (material_word_legal n t J q a c sigma H) d
  have hn0 := ShiftedSchurPaidCodePredicate.nodes (2^n).size n
    (ShiftedSchurCodeImage.W n t p) Nat.size_pow (ShiftedSchurCodeImage.input_le_width n t p)
  have hn : ck.nodes=3*ShiftedSchurCodeImage.W n t p+3*n+9 := by
    simpa only [ck,ShiftedSchurPaidSquare.checker] using hn0
  refine ⟨hr.1,hr.2.1,?_,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,?_⟩
  · simpa only [hn] using hr.2.2.1
  · change ShiftedSchurCodeImage.W n t p+ck.nodes+d=4*ShiftedSchurCodeImage.W n t p+3*n+9+d
    rw [hn]
    omega

/-- The root word reads the ORIGINAL input prefix of the actual full power
register, including arbitrary d and all original labels. -/
theorem actual_ritz_power_root_prefix (n t J q : ℕ) (a c sigma : ℚ) (H d : ℕ)
    (z : ValidLabel n) (j : Fin (q1NodalGreenInputWidth (2^n).size)) :
    let p := ShiftedSchurPaidSquare.material n J q a c sigma H
    let ck := ShiftedSchurPaidSquare.checker n t p
    let i : Fin (ShiftedSchurCodeImage.W n t p) :=
      ⟨j.val,j.isLt.trans_le (ShiftedSchurCodeImage.input_le_width n t p)⟩
    PaidFilterHistoryStep.address ck ((fun _ : Fin d => false),ShiftedSchurCodeImage.code n t p z)
      (PaidFilterHistoryStep.dataWires ck d i)=ShiftedSchurReferenceRootAccess.labelInput n z j := by
  dsimp only
  rw [PaidFilterHistoryStep.address_data,ShiftedSchurCodeImage.code_prefix]
  simp only [ShiftedSchurCodeImage.zeroPad,dif_pos j.isLt]
  rfl


end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPaidPower
