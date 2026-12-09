import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootMean
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCoherentMagnitude
import Mathlib.Analysis.CStarAlgebra.Matrix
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

/-! consumer of the SAME paid reference-root mean word.
The frame embeds only the original nonzero-transverse labels. It neither
prepares these labels nor supplies a zero-transverse guard. The statement is
a successful corner and a genuine L2 operator error; no failure-work claim
or transport to the energy preparation register is included. Full word
resources are inherited unchanged from ReferenceRootMean.resources. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootAccess
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurReferenceRootMean.program
  ShiftedSchurReferenceRootRun.program ShiftedSchurReferenceRootArguments.program
  q1CosWordProgram booleanSignedExprProgram

abbrev precision (n t : ℕ) := ShiftedSchurReferenceRootSource.precision n (2*t+8)
abbrev program (n t : ℕ) :=
  ShiftedSchurReferenceRootMean.program (2^n) (2^n).size (precision n t) (t+2)
abbrev width (n t : ℕ) := q1ComputedMeanWires (program n t)
noncomputable def steps (n t : ℕ) : List (ReflectionGate (width n t)) :=
  ShiftedSchurReferenceRootMean.steps (2^n) (2^n).size (precision n t) (t+2)

def labelInput (n : ℕ) (a : ValidLabel n) : Reg (q1NodalGreenInputWidth (2^n).size) :=
  q1NodalGreenInput (2^n) a.val.1 a.val.2.1 (0,a.val.2.2)

theorem labelInput_injective (n : ℕ) : Function.Injective (labelInput n) := by
  intro a b h
  apply Subtype.ext
  exact ShiftedSchurCoherentMagnitude.nodal_input_injective (2^n) h

noncomputable def labelFrame (n : ℕ) :
    Matrix (Reg (q1NodalGreenInputWidth (2^n).size)) (ValidLabel n) ℂ :=
  finiteBasisPadding (labelInput n)

theorem labelFrame_isometry (n : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (labelFrame n) :=
  finiteBasisPadding_isometry (labelInput n) (labelInput_injective n)

noncomputable def accessFrame (n t : ℕ) : Matrix (Reg (width n t)) (ValidLabel n) ℂ :=
  q1ComputedMeanFrame (program n t)*labelFrame n

theorem frame_isometry (n t : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (accessFrame n t) := by
  have hm := ShiftedSchurReferenceRootMean.frame_isometry
    (2^n) ((2^n).size) (precision n t) (t+2)
  change (q1ComputedMeanFrame (program n t))ᴴ*q1ComputedMeanFrame (program n t)=1 at hm
  change (q1ComputedMeanFrame (program n t)*labelFrame n)ᴴ*
    (q1ComputedMeanFrame (program n t)*labelFrame n)=1
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (labelFrame n)ᴴ*((q1ComputedMeanFrame (program n t))ᴴ*
        q1ComputedMeanFrame (program n t))*labelFrame n := by simp only [Matrix.mul_assoc]
    _ = (labelFrame n)ᴴ*labelFrame n := by rw [hm,Matrix.mul_one]
    _ = 1 := labelFrame_isometry n

private theorem padding_diagonal {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}
    (e : I → Reg b) (he : Function.Injective e) (d : Reg b → ℂ) :
    (finiteBasisPadding e)ᴴ*Matrix.diagonal d*finiteBasisPadding e =
      Matrix.diagonal (fun i => d (e i)) := by
  ext i j
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,Matrix.diagonal_mul,finiteBasisPadding]
  rw [Finset.sum_eq_single (e i)]
  · simp [Matrix.diagonal_apply,he.eq_iff]
  · intro x _ hx
    simp [hx]
  · simp

noncomputable def actualValue (n t : ℕ) (a : ValidLabel n) : ℝ :=
  ShiftedSchurReferenceRootMean.value (2^n) (2^n).size (precision n t) (t+2) (labelInput n a)

noncomputable def target (n : ℕ) : Matrix (ValidLabel n) (ValidLabel n) ℂ :=
  Matrix.diagonal (fun a =>
    (ShiftedSchurReferenceRootPhysicalError.physicalMean n a.val.1 a.val.2.1 a.val.2.2 : ℂ))

theorem corner (n t : ℕ) :
    (accessFrame n t)ᴴ*reflectionProgramMatrix (steps n t)*accessFrame n t =
      Matrix.diagonal (fun a => (actualValue n t a : ℂ)) := by
  have hc := ShiftedSchurReferenceRootMean.corner (2^n) (2^n).size (precision n t) (t+2)
  dsimp only at hc
  let D : Matrix (Reg (q1NodalGreenInputWidth (2^n).size))
      (Reg (q1NodalGreenInputWidth (2^n).size)) ℂ :=
    Matrix.diagonal (fun x =>
      (ShiftedSchurReferenceRootMean.value (2^n) (2^n).size (precision n t) (t+2) x : ℂ))
  change (q1ComputedMeanFrame (program n t))ᴴ*reflectionProgramMatrix (steps n t)*
    q1ComputedMeanFrame (program n t)=D at hc
  have ht := congrArg (fun A : Matrix (Reg (q1NodalGreenInputWidth (2^n).size))
      (Reg (q1NodalGreenInputWidth (2^n).size)) ℂ => (labelFrame n)ᴴ*A*labelFrame n) hc
  have hp := padding_diagonal (labelInput n) (labelInput_injective n)
    (fun x => (ShiftedSchurReferenceRootMean.value
      (2^n) (2^n).size (precision n t) (t+2) x : ℂ))
  change (labelFrame n)ᴴ*D*labelFrame n =
    Matrix.diagonal (fun a => (actualValue n t a : ℂ)) at hp
  have ha : (accessFrame n t)ᴴ*reflectionProgramMatrix (steps n t)*accessFrame n t =
      (labelFrame n)ᴴ*((q1ComputedMeanFrame (program n t))ᴴ*
        reflectionProgramMatrix (steps n t)*q1ComputedMeanFrame (program n t))*labelFrame n := by
    dsimp only [accessFrame]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  exact ha.trans (ht.trans hp)

/-- Uniform physical mean error on the original labels, including k=0.
The only excluded branch is precisely the transverse alias zero. -/
theorem scalar_error (n t : ℕ) (a : ValidLabel n) :
    |actualValue n t a-
      ShiftedSchurReferenceRootPhysicalError.physicalMean n a.val.1 a.val.2.1 a.val.2.2| ≤
        (37/128:ℝ)/(2:ℝ)^t := by
  have h := ShiftedSchurReferenceRootMean.actual_physical_error n t
    a.val.1 a.val.2.1 a.val.2.2 a.property
  dsimp only at h
  rw [ShiftedSchurReferenceRootMean.comparison_value] at h
  exact h.le

open scoped Matrix.Norms.L2Operator

/-- True Euclidean L2 operator error, with no label-count factor. -/
theorem error (n t : ℕ) :
    ‖(accessFrame n t)ᴴ*reflectionProgramMatrix (steps n t)*accessFrame n t-target n‖ ≤
      (37/128:ℝ)/(2:ℝ)^t := by
  rw [corner,target,Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ)≤(37/128:ℝ)/(2:ℝ)^t)).mpr
  intro a
  simpa only [Pi.sub_apply,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    using scalar_error n t a

/-- This is the existing paid word, including its source, root,
comparison banks and inverse arithmetic. No frame preparation is charged. -/
theorem resources (n t : ℕ) :
    let C := ShiftedSchurReferenceRootRun.nodeBound (2^n) (2^n).size (precision n t) (t+2)
    reflectionLegal (steps n t) ∧
      (steps n t).length≤60*C+16*(t+3)^2+30*(t+3)+1 ∧
      QueryCount (reflectionCompile (steps n t))=0 ∧
      GateCount (reflectionCompile (steps n t))=(steps n t).length := by
  have h := ShiftedSchurReferenceRootMean.resources (2^n) (2^n).size (precision n t) (t+2)
  exact ⟨h.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootAccess
