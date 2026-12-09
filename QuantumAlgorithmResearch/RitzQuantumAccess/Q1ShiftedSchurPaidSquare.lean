import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterSquare
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidCodePredicate
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCodeImage
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! actual Ritz consumer. The checker is produced from
literal wires and its image specification is proved here. The squared corner
is the UNSCALED material-mean corner T^2; rbar is not a free physical gate.
One whole U bank is shared, with separate checker work and one history flag.
This file asserts neither all powers nor LCU or physical energy error. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPaidSquare
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurPaidCodePredicate.program
  ShiftedSchurMaterialThreshold.program ShiftedSchurWeightSearch.program
  ShiftedSchurWeightPair.program ShiftedSchurBracketStep.program
  q1CosWordProgram booleanSignedExprProgram

abbrev W {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) := ShiftedSchurCodeImage.W n t p
def checker {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) : BooleanDAGWord (W n t p) 1 :=
  ShiftedSchurPaidCodePredicate.program (2^n).size n (W n t p) Nat.size_pow
    (ShiftedSchurCodeImage.input_le_width n t p)
abbrev width {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) := PaidFilterSquare.width (checker n t p)
noncomputable def frame {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) :
    Matrix (Reg (width n t p)) (ValidLabel n) ℂ :=
  PaidFilterSquare.codeFrame (checker n t p) (ShiftedSchurCodeImage.code n t p)

theorem code_injective {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) :
    Function.Injective (ShiftedSchurCodeImage.code n t p) := by
  intro a b h
  rw [ShiftedSchurCodeImage.code_prefix n t p a,ShiftedSchurCodeImage.code_prefix n t p b] at h
  apply Subtype.ext
  apply ShiftedSchurCoherentMagnitude.nodal_input_injective (2^n)
  funext i
  let j : Fin (W n t p) := ⟨i.val,i.isLt.trans_le (ShiftedSchurCodeImage.input_le_width n t p)⟩
  have hv := congrFun h j
  simpa only [j,ShiftedSchurCodeImage.zeroPad,dif_pos i.isLt] using hv

/-- Actual raw checker output, with no supplied membership/flag premise. -/
theorem checker_value {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) (x : Reg (W n t p)) :
    PaidFilterSquare.bit (checker n t p) x=
      decide (¬∃ a : ValidLabel n, ShiftedSchurCodeImage.code n t p a=x) := by
  let ns := (2^n).size
  let V := W n t p
  let hW := ShiftedSchurCodeImage.input_le_width n t p
  have ho : (∃ i : Fin V, ¬ShiftedSchurPaidCodePredicate.active ns n i.val ∧ x i=true) ↔
      ¬(∀ i : Fin V, ¬ShiftedSchurCodeImage.active n i.val → x i=false) := by
    simp only [not_forall,Bool.eq_true_eq_not_eq_false,exists_prop,
      ShiftedSchurPaidCodePredicate.active,ShiftedSchurCodeImage.active,ShiftedSchurCodeImage.ns,ns]
  have ht : (¬∃ j : Fin (n+1), x (ShiftedSchurPaidCodePredicate.transverseWire ns n V
        Nat.size_pow hW j)=true) ↔
      ¬(ShiftedSchurCodeImage.bits n V hW x 1≠(fun _ => false) ∨
        ShiftedSchurCodeImage.ebit n V hW x=true) := by
    simpa only [ShiftedSchurCodeImage.bits,ShiftedSchurCodeImage.ebit,
      Fin.val_one,one_mul,funext_iff,not_or,not_not,Bool.eq_false_eq_not_eq_true] using
      ShiftedSchurPaidCodePredicate.transverse_empty ns n V Nat.size_pow hW x
  change ShiftedSchurPaidCodePredicate.result ns n V Nat.size_pow hW x=_
  rw [ShiftedSchurPaidCodePredicate.value]
  dsimp only [ShiftedSchurPaidCodePredicate.invalid]
  rw [←decide_not,←Bool.decide_or]
  apply Bool.decide_congr
  rw [ShiftedSchurCodeImage.image_iff]
  change _ ↔ ¬((∀ i : Fin V, ¬ShiftedSchurCodeImage.active n i.val → x i=false) ∧
    (ShiftedSchurCodeImage.bits n V hW x 1≠(fun _ => false) ∨
      ShiftedSchurCodeImage.ebit n V hW x=true))
  rw [not_and_or]
  exact or_congr ho ht

theorem frame_isometry {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (frame n t p) :=
  PaidFilterSquare.frame_isometry (checker n t p) (ShiftedSchurCodeImage.code n t p)
    (code_injective n t p)

theorem generic_corner {M m : ℕ} (n t : ℕ) (p : BooleanDAGWord M m)
    (gs : List (ReflectionGate (W n t p))) (hgs : reflectionLegal gs) :
    (frame n t p)ᴴ*reflectionProgramMatrix (PaidFilterSquare.steps (checker n t p) gs)*frame n t p=
      ((ShiftedSchurCodeImage.frame n t p)ᴴ*reflectionProgramMatrix gs*
        ShiftedSchurCodeImage.frame n t p)^2 := by
  rw [ShiftedSchurCodeImage.frame_eq_padding]
  exact PaidFilterSquare.square_corner (checker n t p) (ShiftedSchurCodeImage.code n t p)
    (code_injective n t p) gs hgs (checker_value n t p)

abbrev material (n J q : ℕ) (a c sigma : ℚ) (H : ℕ) :=
  ShiftedSchurMaterialThreshold.program n J q a c sigma (H:ℚ)
noncomputable def oldSteps (n t J q : ℕ) (a c sigma : ℚ) (H : ℕ) :
    List (ReflectionGate (W n t (material n J q a c sigma H))) :=
  ShiftedSchurMaterialSandwich.actualSteps n (2*t+2*n+12) (2*t+8) (2*t+8)
    ((2*t+8)-1) J q a c sigma H
noncomputable def steps (n t J q : ℕ) (a c sigma : ℚ) (H : ℕ) :
    List (ReflectionGate (width n t (material n J q a c sigma H))) :=
  PaidFilterSquare.steps (checker n t (material n J q a c sigma H)) (oldSteps n t J q a c sigma H)

private theorem old_legal (n t J q : ℕ) (a c sigma : ℚ) (H : ℕ) :
    reflectionLegal (oldSteps n t J q a c sigma H) :=
  (ShiftedSchurMaterialSandwich.resources (material n J q a c sigma H)
    (ShiftedSchurMaterialFrame.actualInputs n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1))
    (ShiftedSchurCellFourier.steps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1))
    (ShiftedSchurCellFourier.resources n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)).1).1

noncomputable def T (n t J q : ℕ) (a c sigma : ℚ) (H : ℕ) :
    Matrix (ValidLabel n) (ValidLabel n) ℂ :=
  (ShiftedSchurMaterialSandwich.Vhat n t)ᴴ*Matrix.diagonal
    (fun x : Reg (ShiftedSchurCellColumn.width n t) =>
      (ShiftedSchurMaterialMean.value n J q a c sigma H
        (ShiftedSchurMaterialFrame.selected (ShiftedSchurMaterialFrame.actualInputs n
          (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)) x):ℂ))*
    ShiftedSchurMaterialSandwich.Vhat n t

/-- The literal paid U;actual-invalid-checker;U corner. The material
contracts are consumed only to identify T with the real mean sandwich. -/
theorem actual_corner (n t J q : ℕ) (ell a c sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hc : ell ≤ c ∧ c ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let p := material n J q a c sigma H
    (frame n t p)ᴴ*reflectionProgramMatrix (steps n t J q a c sigma H)*frame n t p=
      (T n t J q a c sigma H)^2 := by
  have hs := generic_corner n t (material n J q a c sigma H)
    (oldSteps n t J q a c sigma H) (old_legal n t J q a c sigma H)
  have ht := ShiftedSchurMaterialSandwich.code_corner n t J q ell a c sigma H hell ha hc hH
  dsimp only at ht
  change (ShiftedSchurCodeImage.frame n t (material n J q a c sigma H))ᴴ*
    reflectionProgramMatrix (oldSteps n t J q a c sigma H)*
    ShiftedSchurCodeImage.frame n t (material n J q a c sigma H)=T n t J q a c sigma H at ht
  rw [ht] at hs
  exact hs

/-- Full shared-U/checker/history register and same elementary word ledger.
This preserves the two complete U calls; no failure work is discarded. -/
theorem resources (n t J q : ℕ) (a c sigma : ℚ) (H : ℕ) :
    let p := material n J q a c sigma H
    let w := W n t p
    let cs := PaidFilterSquare.checkSteps (checker n t p)
    reflectionLegal (steps n t J q a c sigma H) ∧
      (steps n t J q a c sigma H).length=2*(oldSteps n t J q a c sigma H).length+cs.length ∧
      (steps n t J q a c sigma H).length ≤
        2*(oldSteps n t J q a c sigma H).length+30*(3*w+3*n+9)+1 ∧
      QueryCount (reflectionCompile (steps n t J q a c sigma H))=0 ∧
      GateCount (reflectionCompile (steps n t J q a c sigma H))=(steps n t J q a c sigma H).length ∧
      reflectionProgramMatrix (steps n t J q a c sigma H) ∈ Matrix.unitaryGroup (Reg (width n t p)) ℂ ∧
      width n t p=4*w+3*n+10 := by
  let p := material n J q a c sigma H
  have hr := PaidFilterSquare.resources (checker n t p) (oldSteps n t J q a c sigma H)
    (old_legal n t J q a c sigma H)
  have hn0 := ShiftedSchurPaidCodePredicate.nodes ((2^n).size) n (W n t p) Nat.size_pow
    (ShiftedSchurCodeImage.input_le_width n t p)
  have hw0 := ShiftedSchurPaidCodePredicate.width_exact ((2^n).size) n (W n t p) Nat.size_pow
    (ShiftedSchurCodeImage.input_le_width n t p)
  have hn : (checker n t p).nodes=3*W n t p+3*n+9 := by simpa only [checker] using hn0
  have hw : width n t p=4*W n t p+3*n+10 := by
    simpa only [checker,width,PaidFilterSquare.width] using hw0
  have hb := hr.2.2.1
  rw [hn] at hb
  exact ⟨hr.1,hr.2.1,hb,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hw⟩

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPaidSquare
