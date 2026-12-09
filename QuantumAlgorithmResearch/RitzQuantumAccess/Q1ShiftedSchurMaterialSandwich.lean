import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurMaterialFrame
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCellColumn
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! bounded candidate. Literal old-word / paid material mean /
reverse-adjoint old-word, with the whole material mean tail appended fresh.
All statements concern successful corners of the same full unitary. They do
not claim comparison failure is clean, or that a dirty-work operator equals
the material diagonal. No correct-V or ideal-oracle premise is supplied.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurMaterialSandwich
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurMaterialThreshold.program
  ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurSearchPrep.steps ShiftedSchurSearchPrep.searchSteps ShiftedSchurSearchPrep.prepSteps
  ShiftedSchurSignedPrep.steps ShiftedSchurSignedPrep.prepSteps ShiftedSchurSignedPrep.phaseSteps
  ShiftedSchurCellFourier.steps ShiftedSchurCellFourier.cellSteps

abbrev width {M m : ℕ} (S : ℕ) (p : BooleanDAGWord M m) := ShiftedSchurMaterialFrame.width S p

/-- Every old gate stays in the original prefix. The material mean tail is
appended and cannot be borrowed from old graph or phase scratch. -/
noncomputable def oldSteps {M m S : ℕ} (p : BooleanDAGWord M m)
    (gs : List (ReflectionGate S)) : List (ReflectionGate (width S p)) :=
  gs.map (knownWireGateMap (knownPrefixWires S (ShiftedSchurMaterialFrame.extra p)))

noncomputable def steps {M m S : ℕ} (p : BooleanDAGWord M m) (f : Fin M ↪ Fin S)
    (gs : List (ReflectionGate S)) : List (ReflectionGate (width S p)) :=
  oldSteps p gs ++ ShiftedSchurMaterialFrame.mappedSteps p f ++ reflectionAdjoint (oldSteps p gs)

private theorem prefix_pad {M m S : ℕ} (p : BooleanDAGWord M m) (x : Reg S) :
    knownWireExtend (knownPrefixWires S (ShiftedSchurMaterialFrame.extra p)) x =
      ShiftedSchurMaterialFrame.pad S p x := by
  funext j
  by_cases hj : j.val<S
  · let i : Fin S := ⟨j.val,hj⟩
    have he : j=knownPrefixWires S (ShiftedSchurMaterialFrame.extra p) i := Fin.ext rfl
    rw [he,knownWireExtend_at]
    simp only [ShiftedSchurMaterialFrame.pad,knownPrefixWires,
      Function.Embedding.coeFn_mk,Fin.val_castAdd,dif_pos i.isLt]
  · have hout : ¬∃ i, knownPrefixWires S (ShiftedSchurMaterialFrame.extra p) i=j := by
      rintro ⟨i,hi⟩
      have hv := congrArg (fun z : Fin (width S p) => z.val) hi
      have := i.isLt
      change i.val=j.val at hv
      omega
    rw [knownWireExtend,Function.extend_apply' _ _ j hout]
    simp only [ShiftedSchurMaterialFrame.pad,dif_neg hj]

private theorem frame_mulVec {M m S : ℕ} (p : BooleanDAGWord M m) (psi : Qatlib.Foundations.PureStateMath.QState (Reg S)) :
    ShiftedSchurMaterialFrame.frame S p *ᵥ psi =
      knownWireEmbed (knownPrefixWires S (ShiftedSchurMaterialFrame.extra p)) psi := by
  funext z
  simp only [ShiftedSchurMaterialFrame.frame,Matrix.mulVec,dotProduct,
    knownWireEmbed,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,prefix_pad,Qatlib.Foundations.PureStateMath.Ket,
    ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero]

/-- Exact intertwining of the ACTUAL mapped old word and the explicit fresh
mean frame, on arbitrary old states. Legality is a gate-list property only. -/
theorem old_word_frame {M m S : ℕ} (p : BooleanDAGWord M m)
    (gs : List (ReflectionGate S)) (hgs : reflectionLegal gs) :
    reflectionProgramMatrix (oldSteps p gs) * ShiftedSchurMaterialFrame.frame S p =
      ShiftedSchurMaterialFrame.frame S p * reflectionProgramMatrix gs := by
  apply Matrix.ext_iff_mulVec.mpr
  intro psi
  simp only [← Matrix.mulVec_mulVec]
  rw [frame_mulVec,frame_mulVec]
  have h := knownWireProgram_embed
    (knownPrefixWires S (ShiftedSchurMaterialFrame.extra p)) gs hgs psi
  simpa only [oldSteps,run_reflectionCompile,ApplyGate] using h

/-- Purely representational identity for the SAME three paid lists. It uses
the real old table and its real reverse-adjoint, never a supplied V matrix. -/
theorem corner_transport {M m S : ℕ} (p : BooleanDAGWord M m) (f : Fin M ↪ Fin S)
    (gs : List (ReflectionGate S)) (hgs : reflectionLegal gs) :
    (ShiftedSchurMaterialFrame.frame S p)ᴴ * reflectionProgramMatrix (steps p f gs) *
      ShiftedSchurMaterialFrame.frame S p =
      (reflectionProgramMatrix gs)ᴴ *
        ((ShiftedSchurMaterialFrame.frame S p)ᴴ *
          reflectionProgramMatrix (ShiftedSchurMaterialFrame.mappedSteps p f) *
          ShiftedSchurMaterialFrame.frame S p) * reflectionProgramMatrix gs := by
  have hold : reflectionLegal (oldSteps p gs) := knownWireMapList_legal _ gs hgs
  have hi := old_word_frame p gs hgs
  simp only [steps,reflectionProgramMatrix_append,reflectionAdjoint_matrix _ hold]
  calc
    _ = (reflectionProgramMatrix (oldSteps p gs)*ShiftedSchurMaterialFrame.frame S p)ᴴ *
        reflectionProgramMatrix (ShiftedSchurMaterialFrame.mappedSteps p f) *
        (reflectionProgramMatrix (oldSteps p gs)*ShiftedSchurMaterialFrame.frame S p) := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = (ShiftedSchurMaterialFrame.frame S p*reflectionProgramMatrix gs)ᴴ *
        reflectionProgramMatrix (ShiftedSchurMaterialFrame.mappedSteps p f) *
        (ShiftedSchurMaterialFrame.frame S p*reflectionProgramMatrix gs) := by rw [hi]
    _ = _ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem corner {M m S : ℕ} (p : BooleanDAGWord M m) (f : Fin M ↪ Fin S)
    (gs : List (ReflectionGate S)) (hgs : reflectionLegal gs) :
    (ShiftedSchurMaterialFrame.frame S p)ᴴ * reflectionProgramMatrix (steps p f gs) *
      ShiftedSchurMaterialFrame.frame S p =
      (reflectionProgramMatrix gs)ᴴ *
        Matrix.diagonal (fun x : Reg S =>
          (q1ComparisonValue m (q1ComputedMeanWord p (ShiftedSchurMaterialFrame.selected f x)):ℂ)) *
        reflectionProgramMatrix gs := by
  rw [corner_transport p f gs hgs,ShiftedSchurMaterialFrame.whole_register_corner]

theorem resources {M m S : ℕ} (p : BooleanDAGWord M m) (f : Fin M ↪ Fin S)
    (gs : List (ReflectionGate S)) (hgs : reflectionLegal gs) :
    reflectionLegal (steps p f gs) ∧
      (steps p f gs).length=2*gs.length+(q1ComputedMeanSteps p).length ∧
      QueryCount (reflectionCompile (steps p f gs))=0 ∧
      GateCount (reflectionCompile (steps p f gs))=2*gs.length+(q1ComputedMeanSteps p).length ∧
      reflectionProgramMatrix (steps p f gs) ∈ Matrix.unitaryGroup (Reg (width S p)) ℂ := by
  have ho : reflectionLegal (oldSteps p gs) := knownWireMapList_legal _ gs hgs
  have hm := (ShiftedSchurMaterialFrame.whole_register_resources p f).1
  have hl : reflectionLegal (steps p f gs) := by
    simp only [steps,reflectionLegal_append]
    exact ⟨⟨ho,hm⟩,reflectionAdjoint_legal _ ho⟩
  have hlen : (steps p f gs).length=2*gs.length+(q1ComputedMeanSteps p).length := by
    simp only [steps,List.length_append,reflectionAdjoint_length,oldSteps,
      ShiftedSchurMaterialFrame.mappedSteps,List.length_map]
    omega
  exact ⟨hl,hlen,queryCount_reflectionCompile _,
    (gateCount_reflectionCompile _).trans hlen,reflectionProgramMatrix_unitary _ hl⟩

/-- No old-word correctness assumption: this is the literal current paid
source/PREP/source/phase/in-place-cell-QFT table. -/
noncomputable def actualSteps (n qw b qe s J q : ℕ) (a c sigma : ℚ) (H : ℕ) :
    List (ReflectionGate (width (ShiftedSchurCellFourier.width n qw b qe s)
      (ShiftedSchurMaterialThreshold.program n J q a c sigma (H:ℚ)))) :=
  steps (ShiftedSchurMaterialThreshold.program n J q a c sigma (H:ℚ))
    (ShiftedSchurMaterialFrame.actualInputs n qw b qe s)
    (ShiftedSchurCellFourier.steps n qw b qe s)

theorem actual_corner (n qw b qe s J q : ℕ) (ell a c sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hc : ell ≤ c ∧ c ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let S := ShiftedSchurCellFourier.width n qw b qe s
    let p := ShiftedSchurMaterialThreshold.program n J q a c sigma (H:ℚ)
    let U := reflectionProgramMatrix (ShiftedSchurCellFourier.steps n qw b qe s)
    let f := ShiftedSchurMaterialFrame.actualInputs n qw b qe s
    (ShiftedSchurMaterialFrame.frame S p)ᴴ *
      reflectionProgramMatrix (actualSteps n qw b qe s J q a c sigma H) *
      ShiftedSchurMaterialFrame.frame S p = Uᴴ *
        Matrix.diagonal (fun x : Reg S =>
          (ShiftedSchurMaterialMean.value n J q a c sigma H
            (ShiftedSchurMaterialFrame.selected f x):ℂ)) * U := by
  dsimp only [actualSteps]
  rw [corner_transport _ _ _ (ShiftedSchurCellFourier.resources n qw b qe s).1,
    ShiftedSchurMaterialFrame.actual_corner n qw b qe s J q ell a c sigma H hell ha hc hH]

/-- The originallabel CLEAN input code, expressed as actual physical basis
addresses. This matrix is a representation, not a free preparation word. -/
noncomputable def inputFrame (n t : ℕ) :
    Matrix (Reg (ShiftedSchurCellColumn.width n t)) (ShiftedSchurCoherentMagnitude.ValidLabel n) ℂ :=
  fun z a => if z=ShiftedSchurPhaseContext.extendedInput n (2*t+2*n+12)
      (2*t+8) (2*t+8) ((2*t+8)-1) a.val.1 a.val.2.1 a.val.2.2 false false then 1 else 0

/-- The actual cell-column matrix, rather than a promise about an ideal V. -/
noncomputable def Vhat (n t : ℕ) :
    Matrix (Reg (ShiftedSchurCellColumn.width n t)) (ShiftedSchurCoherentMagnitude.ValidLabel n) ℂ :=
  reflectionProgramMatrix (ShiftedSchurCellFourier.steps n (2*t+2*n+12)
    (2*t+8) (2*t+8) ((2*t+8)-1)) * inputFrame n t

theorem code_corner (n t J q : ℕ) (ell a c sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hc : ell ≤ c ∧ c ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let S := ShiftedSchurCellColumn.width n t
    let p := ShiftedSchurMaterialThreshold.program n J q a c sigma (H:ℚ)
    let F := ShiftedSchurMaterialFrame.frame S p * inputFrame n t
    let f := ShiftedSchurMaterialFrame.actualInputs n (2*t+2*n+12)
      (2*t+8) (2*t+8) ((2*t+8)-1)
    Fᴴ * reflectionProgramMatrix
      (actualSteps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1) J q a c sigma H) * F =
      (Vhat n t)ᴴ * Matrix.diagonal (fun x : Reg S =>
        (ShiftedSchurMaterialMean.value n J q a c sigma H
          (ShiftedSchurMaterialFrame.selected f x):ℂ)) * Vhat n t := by
  dsimp only
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  have h := actual_corner n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)
    J q ell a c sigma H hell ha hc hH
  dsimp only at h
  calc
    _ = (inputFrame n t)ᴴ *
        ((ShiftedSchurMaterialFrame.frame (ShiftedSchurCellColumn.width n t)
          (ShiftedSchurMaterialThreshold.program n J q a c sigma (H:ℚ)))ᴴ *
          reflectionProgramMatrix (actualSteps n (2*t+2*n+12) (2*t+8) (2*t+8)
            ((2*t+8)-1) J q a c sigma H) *
          ShiftedSchurMaterialFrame.frame (ShiftedSchurCellColumn.width n t)
            (ShiftedSchurMaterialThreshold.program n J q a c sigma (H:ℚ))) * inputFrame n t := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Vhat,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem input_address_extension (n t : ℕ)
    (a : ShiftedSchurCoherentMagnitude.ValidLabel n) :
    wireContextExtend
      (ShiftedSchurPhaseContext.oldPrefix
        (ShiftedSchurPhaseContext.actualSourceWidth n (2*t+2*n+12)
          (2*t+8) (2*t+8) ((2*t+8)-1)) n)
      (fun _ => false) (ShiftedSchurCoherentMagnitude.inputAddress n t a) =
      ShiftedSchurPhaseContext.extendedInput n (2*t+2*n+12)
        (2*t+8) (2*t+8) ((2*t+8)-1) a.val.1 a.val.2.1 a.val.2.2 false false := by
  dsimp only [ShiftedSchurPhaseContext.extendedInput,ShiftedSchurPhaseContext.extendOld,
    ShiftedSchurCoherentMagnitude.inputAddress,ShiftedSchurCoherentMagnitude.labelAddress,
    ShiftedSchurCoherentMagnitude.rowAddress,ShiftedSchurCoherentMagnitude.labelInput]
  rfl

private theorem source_pad_expansion {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}
    (e : I → Reg b) (alpha : Qatlib.Foundations.PureStateMath.QState I) :
    finiteBasisPadState e alpha = ∑ a, alpha a • Qatlib.Foundations.PureStateMath.Ket (e a) := by
  calc
    _ = finiteBasisPadState e (∑ a, alpha a • Qatlib.Foundations.PureStateMath.Ket a) :=
      congrArg (finiteBasisPadState e) (state_ket_expansion alpha)
    _ = _ := by
      rw [finiteBasisPadState_sum]
      simp only [finiteBasisPadState_smul,finiteBasisPadState_ket]

private theorem context_embed_sum_ket {a L : ℕ} {I : Type} [Fintype I]
    (f : Fin a ↪ Fin L) (Z : Reg L) (c : I → ℂ) (x : I → Reg a) :
    wireContextEmbed f Z (∑ i, c i • Qatlib.Foundations.PureStateMath.Ket (x i)) =
      ∑ i, c i • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f Z (x i)) := by
  simp only [wireContextEmbed,Finset.sum_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (∑ y : Reg a, (c i • Qatlib.Foundations.PureStateMath.Ket (x i)) y • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f Z y)) =
      c i • wireContextEmbed f Z (Qatlib.Foundations.PureStateMath.Ket (x i)) by
    simp only [wireContextEmbed,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]]
  rw [wire_context_ket]

/-- The literal clean-code frame is exactly the already proved physical
input state, including the original source frame and appended phase scratch.
This identity neither prepares alpha nor supplies an input-address promise. -/
theorem inputFrame_mulVec (n t : ℕ)
    (alpha : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    inputFrame n t *ᵥ alpha = ShiftedSchurCoherentSignedPrep.inputState n t alpha := by
  have hm : inputFrame n t *ᵥ alpha =
      ∑ a : ShiftedSchurCoherentMagnitude.ValidLabel n, alpha a •
        Qatlib.Foundations.PureStateMath.Ket (ShiftedSchurPhaseContext.extendedInput n (2*t+2*n+12)
          (2*t+8) (2*t+8) ((2*t+8)-1) a.val.1 a.val.2.1 a.val.2.2 false false) := by
    funext z
    simp only [inputFrame,Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket,ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero]
  rw [hm]
  unfold ShiftedSchurCoherentSignedPrep.inputState ShiftedSchurCoherentSignedPrep.extendState
    ShiftedSchurCoherentMagnitude.inputState
  rw [source_pad_expansion]
  have hh := context_embed_sum_ket
    (ShiftedSchurPhaseContext.oldPrefix
      (ShiftedSchurPhaseContext.actualSourceWidth n (2*t+2*n+12)
        (2*t+8) (2*t+8) ((2*t+8)-1)) n)
    (fun _ => false) alpha (ShiftedSchurCoherentMagnitude.inputAddress n t)
  simp only [input_address_extension] at hh
  exact hh.symm

/-- The actual matrix column and the actual complete CellFourier word agree
on every complex source vector, without normalization or nonzero assumptions. -/
theorem Vhat_mulVec (n t : ℕ)
    (alpha : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    Vhat n t *ᵥ alpha =
      Run (I := Reg (ShiftedSchurCellColumn.width n t)) 1
        (reflectionCompile (n := ShiftedSchurCellColumn.width n t)
          (ShiftedSchurCellFourier.steps n (2*t+2*n+12)
            (2*t+8) (2*t+8) ((2*t+8)-1)))
        (ShiftedSchurCoherentSignedPrep.inputState n t alpha) := by
  rw [Vhat,← Matrix.mulVec_mulVec,inputFrame_mulVec]
  exact (run_reflectionCompile _ _).symm

/-- Matrix-form clean-code L2 error for the same actual Vhat. The reference
state is the previously defined physical cell/row target, not a new oracle. -/
theorem Vhat_error (n t : ℕ)
    (alpha : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    ‖toEuclidean_fromVec (Vhat n t *ᵥ alpha-ShiftedSchurCellColumn.idealState n t alpha)‖ ≤
      (Real.sqrt 1487/128/(2:ℝ)^t)*‖toEuclidean_fromVec alpha‖ := by
  rw [Vhat_mulVec]
  exact ShiftedSchurCellColumn.coherent_error n t alpha

/-- Exact isometry of the actual clean-code column, independently of its
angle approximation. The norm is Euclidean, not the Pi/sup norm. -/
theorem Vhat_norm (n t : ℕ)
    (alpha : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    ‖toEuclidean_fromVec (Vhat n t *ᵥ alpha)‖=‖toEuclidean_fromVec alpha‖ := by
  rw [Vhat_mulVec,run_reflectionCompile]
  exact (norm_applyGate_of_mem_unitaryGroup
    (reflectionProgramMatrix_unitary _
      (ShiftedSchurCellFourier.resources n (2*t+2*n+12) (2*t+8)
        (2*t+8) ((2*t+8)-1)).1) _).trans
      (ShiftedSchurCoherentSignedPrep.inputState_norm n t alpha)

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurMaterialSandwich
