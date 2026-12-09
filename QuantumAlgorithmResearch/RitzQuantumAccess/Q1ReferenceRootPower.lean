import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPaidPower
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RootPowerBanks
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! Actual paid root/power/root consumer. Root ALL-raw semantics is essential: the middle
word is not assumed to preserve the material code. Both root failure banks
and every power/checker flag remain in the physical register. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootPower
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurReferenceRootMean.program
  ShiftedSchurReferenceRootRun.program ShiftedSchurReferenceRootArguments.program
  ShiftedSchurPaidCodePredicate.program ShiftedSchurMaterialThreshold.program
  ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurReferenceRootMean.value ShiftedSchurReferenceRootAccess.actualValue

abbrev I (n : ℕ) := q1NodalGreenInputWidth (2^n).size
abbrev A (n u : ℕ) := (ShiftedSchurReferenceRootAccess.program n u).nodes+(4*(u+3)+1)
private noncomputable def rewidth {R S : ℕ} (h : R=S)
    (gs : List (ReflectionGate R)) : List (ReflectionGate S) := h ▸ gs
private theorem rewidth_laws {R S : ℕ} (h : R=S) (gs : List (ReflectionGate R)) :
    (reflectionLegal (rewidth h gs) ↔ reflectionLegal gs) ∧
      (rewidth h gs).length=gs.length := by subst S; exact ⟨Iff.rfl,rfl⟩
private theorem rewidth_corner {M R T : ℕ} (h : R=M+T) (hM : M ≤ R)
    (gs : List (ReflectionGate R)) (f : Reg M → ℂ)
    (hc : (finiteBasisPadding (RootPowerBanks.zeroPad hM))ᴴ*reflectionProgramMatrix gs*
      finiteBasisPadding (RootPowerBanks.zeroPad hM)=Matrix.diagonal f) :
    (RootPowerBanks.rootFrame M T)ᴴ*reflectionProgramMatrix (rewidth h gs)*
      RootPowerBanks.rootFrame M T=Matrix.diagonal f := by subst R; exact hc
private theorem root_width (n u : ℕ) : ShiftedSchurReferenceRootAccess.width n u=I n+A n u := by
  simp only [ShiftedSchurReferenceRootAccess.width,q1ComputedMeanWires,I,A,Nat.add_assoc]
noncomputable def root (n u : ℕ) : List (ReflectionGate (I n+A n u)) :=
  rewidth (root_width n u) (ShiftedSchurReferenceRootAccess.steps n u)
noncomputable def X (n u : ℕ) : Matrix (ValidLabel n) (ValidLabel n) ℂ :=
  Matrix.diagonal (fun z => (ShiftedSchurReferenceRootAccess.actualValue n u z:ℂ))
private theorem root_corner (n u : ℕ) :
    (RootPowerBanks.rootFrame (I n) (A n u))ᴴ*reflectionProgramMatrix (root n u)*
      RootPowerBanks.rootFrame (I n) (A n u)=Matrix.diagonal (fun x =>
        (ShiftedSchurReferenceRootMean.value (2^n) (2^n).size
          (ShiftedSchurReferenceRootAccess.precision n u) (u+2) x:ℂ)) := by
  apply rewidth_corner (root_width n u) (show I n ≤ ShiftedSchurReferenceRootAccess.width n u by
    rw [root_width]; exact Nat.le_add_right _ _)
  have hc := ShiftedSchurReferenceRootMean.corner (2^n) (2^n).size
    (ShiftedSchurReferenceRootAccess.precision n u) (u+2)
  unfold ShiftedSchurReferenceRootAccess.steps RootPowerBanks.zeroPad finiteBasisPadding
  unfold q1ComputedMeanFrame q1ComputedMeanInput at hc
  exact hc
private theorem root_legal (n u : ℕ) : reflectionLegal (root n u) :=
  ((rewidth_laws (root_width n u) _).1).mpr (ShiftedSchurReferenceRootAccess.resources n u).1
private theorem root_length (n u : ℕ) :
    (root n u).length=(ShiftedSchurReferenceRootAccess.steps n u).length :=
  (rewidth_laws (root_width n u) _).2
abbrev p (n J q : ℕ) (a c sigma : ℚ) (H : ℕ) := ShiftedSchurPaidSquare.material n J q a c sigma H
abbrev ck (n t J q : ℕ) (a c sigma : ℚ) (H : ℕ) := ShiftedSchurPaidSquare.checker n t (p n J q a c sigma H)
abbrev V (n t J q : ℕ) (a c sigma : ℚ) (H d : ℕ) := PaidFilterPower.width (ck n t J q a c sigma H) d
private theorem input_le (n t J q : ℕ) (a c sigma : ℚ) (H d : ℕ) : I n ≤ V n t J q a c sigma H d := by
  have h := ShiftedSchurCodeImage.input_le_width n t (p n J q a c sigma H)
  change I n ≤ ShiftedSchurCodeImage.W n t (p n J q a c sigma H) at h
  change I n ≤ ShiftedSchurCodeImage.W n t (p n J q a c sigma H)+_+d
  omega
noncomputable def power (n t J q : ℕ) (a c sigma : ℚ) (H d : ℕ) :=
  PaidFilterPower.wholeWord (ck n t J q a c sigma H)
    (ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H) d
noncomputable def F (n t J q : ℕ) (a c sigma : ℚ) (H d : ℕ) :=
  PaidFilterPower.frame (ck n t J q a c sigma H) d
    (ShiftedSchurCodeImage.code n t (p n J q a c sigma H))
noncomputable def whole (n t J q u : ℕ) (a c sigma : ℚ) (H d : ℕ) :=
  RootPowerBanks.wholeWord (I n) (A n u) (V n t J q a c sigma H d)
    (input_le n t J q a c sigma H d) (root n u) (power n t J q a c sigma H d)
noncomputable def frame (n t J q u : ℕ) (a c sigma : ℚ) (H d : ℕ) :=
  RootPowerBanks.frame (V n t J q a c sigma H d) (A n u)*F n t J q a c sigma H d
theorem frame_isometry (n t J q u : ℕ) (a c sigma : ℚ) (H d : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (frame n t J q u a c sigma H d) := by
  have hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (F n t J q a c sigma H d) :=
    PaidFilterPower.frame_isometry (ck n t J q a c sigma H) d _
      (ShiftedSchurPaidSquare.code_injective n t (p n J q a c sigma H))
  exact Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul
    (P := RootPowerBanks.frame (V n t J q a c sigma H d) (A n u))
    (L := F n t J q a c sigma H d)
    (RootPowerBanks.frame_isometry (V n t J q a c sigma H d) (A n u)) hF
private theorem diagonal_frame (n t J q u : ℕ) (a c sigma : ℚ) (H d : ℕ) :
    RootPowerBanks.rawDiagonal (I n) (V n t J q a c sigma H d)
      (input_le n t J q a c sigma H d) (fun x => (ShiftedSchurReferenceRootMean.value
        (2^n) (2^n).size (ShiftedSchurReferenceRootAccess.precision n u) (u+2) x:ℂ))*
        F n t J q a c sigma H d=F n t J q a c sigma H d*X n u := by
  rw [F,PaidFilterPower.frame_eq_padding]
  ext x z
  simp only [RootPowerBanks.rawDiagonal,Matrix.diagonal_mul,X,Matrix.mul_diagonal,finiteBasisPadding]
  by_cases hx : x=PaidFilterHistoryStep.address (ck n t J q a c sigma H)
      ((fun _ : Fin d => false),ShiftedSchurCodeImage.code n t (p n J q a c sigma H) z)
  · subst x
    have hp : RootPowerBanks.rawInput (I n) (V n t J q a c sigma H d)
        (input_le n t J q a c sigma H d)
        (PaidFilterHistoryStep.address (ck n t J q a c sigma H)
          ((fun _ : Fin d => false),ShiftedSchurCodeImage.code n t (p n J q a c sigma H) z))=
        ShiftedSchurReferenceRootAccess.labelInput n z := by
      funext j
      simpa only [RootPowerBanks.rawInput,PaidFilterHistoryStep.dataWires,
        Function.Embedding.coeFn_mk] using ShiftedSchurPaidPower.actual_ritz_power_root_prefix n t J q a c sigma H d z j
    simp only [if_true,mul_one,one_mul]
    change (ShiftedSchurReferenceRootMean.value (2^n) (2^n).size
      (ShiftedSchurReferenceRootAccess.precision n u) (u+2)
      (RootPowerBanks.rawInput (I n) (V n t J q a c sigma H d)
        (input_le n t J q a c sigma H d)
        (PaidFilterHistoryStep.address (ck n t J q a c sigma H)
          ((fun _ : Fin d => false),ShiftedSchurCodeImage.code n t (p n J q a c sigma H) z))):ℂ)=
      (ShiftedSchurReferenceRootAccess.actualValue n u z:ℂ)
    rw [hp,ShiftedSchurReferenceRootAccess.actualValue]
  · simp only [if_neg hx,mul_zero,zero_mul]

theorem actual_corner (n t J q u : ℕ) (ell a c sigma : ℚ) (H d : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hc : ell ≤ c ∧ c ≤ sigma) (hH : 2*sigma/ell ≤ (H:ℚ)) :
    (frame n t J q u a c sigma H d)ᴴ*reflectionProgramMatrix (whole n t J q u a c sigma H d)*
      frame n t J q u a c sigma H d=X n u*(ShiftedSchurPaidSquare.T n t J q a c sigma H)^d*X n u := by
  let B := RootPowerBanks.frame (V n t J q a c sigma H d) (A n u)
  let E := F n t J q a c sigma H d
  let D := RootPowerBanks.rawDiagonal (I n) (V n t J q a c sigma H d)
    (input_le n t J q a c sigma H d) (fun x => (ShiftedSchurReferenceRootMean.value
      (2^n) (2^n).size (ShiftedSchurReferenceRootAccess.precision n u) (u+2) x:ℂ))
  have hp := ShiftedSchurPaidPower.actual_ritz_power_cost n t J q a c sigma H d
  have hb := RootPowerBanks.whole_corner (I n) (A n u) (V n t J q a c sigma H d)
    (input_le n t J q a c sigma H d) (root n u) (power n t J q a c sigma H d)
    (root_legal n u) hp.1 _ (root_corner n u)
  change Bᴴ*reflectionProgramMatrix (whole n t J q u a c sigma H d)*B=
    D*reflectionProgramMatrix (power n t J q a c sigma H d)*D at hb
  have hpower := ShiftedSchurPaidPower.actual_ritz_power n t J q ell a c sigma H d hell ha hc hH
  change Eᴴ*reflectionProgramMatrix (power n t J q a c sigma H d)*E=
    (ShiftedSchurPaidSquare.T n t J q a c sigma H)^d at hpower
  have hDE : D*E=E*X n u := diagonal_frame n t J q u a c sigma H d
  have hD : Dᴴ=D := by simp [D,RootPowerBanks.rawDiagonal,Matrix.diagonal_conjTranspose]
  have hX : (X n u)ᴴ=X n u := by simp [X,Matrix.diagonal_conjTranspose]
  have hED := congrArg Matrix.conjTranspose hDE
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hD,hX] at hED
  change (B*E)ᴴ*reflectionProgramMatrix (whole n t J q u a c sigma H d)*(B*E)=_
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Eᴴ*(Bᴴ*reflectionProgramMatrix (whole n t J q u a c sigma H d)*B)*E := by simp only [Matrix.mul_assoc]
    _ = Eᴴ*(D*reflectionProgramMatrix (power n t J q a c sigma H d)*D)*E := by rw [hb]
    _ = (Eᴴ*D)*reflectionProgramMatrix (power n t J q a c sigma H d)*(D*E) := by simp only [Matrix.mul_assoc]
    _ = X n u*(Eᴴ*reflectionProgramMatrix (power n t J q a c sigma H d)*E)*X n u := by rw [hED,hDE]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hpower]

theorem actual_resources (n t J q u : ℕ) (a c sigma : ℚ) (H d : ℕ) :
    let L := d*((ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H).length+
      (PaidFilterSquare.checkSteps (ck n t J q a c sigma H)).length)+
        2*(ShiftedSchurReferenceRootAccess.steps n u).length
    reflectionLegal (whole n t J q u a c sigma H d) ∧
      (whole n t J q u a c sigma H d).length=L ∧
      QueryCount (reflectionCompile (whole n t J q u a c sigma H d))=0 ∧
      GateCount (reflectionCompile (whole n t J q u a c sigma H d))=L ∧
      reflectionProgramMatrix (whole n t J q u a c sigma H d) ∈
        Matrix.unitaryGroup (Reg (RootPowerBanks.width (V n t J q a c sigma H d) (A n u))) ℂ := by
  have hp := ShiftedSchurPaidPower.actual_ritz_power_cost n t J q a c sigma H d
  have hr := RootPowerBanks.resources (I n) (A n u) (V n t J q a c sigma H d)
    (input_le n t J q a c sigma H d) (root n u) (power n t J q a c sigma H d) (root_legal n u) hp.1
  have hl : (power n t J q a c sigma H d).length=
      d*((ShiftedSchurPaidSquare.oldSteps n t J q a c sigma H).length+
        (PaidFilterSquare.checkSteps (ck n t J q a c sigma H)).length) := hp.2.1
  unfold whole
  simpa only [hl,root_length] using hr

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootPower
