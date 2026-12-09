import Qatlib.Concepts.LchsSimulation.StaticLchs.StaticLCHSConsumers
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP

/-! Selecting a label preserves the complete coherent data state.
The returned conditional vector has exactly the density consumed by the numerical
LCHS output-error theorem; impossible branches return no conditional vector.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix
open scoped Classical

/-- G30: actual label postselection is isometric embedding of the decoded
conditional state. Every returned data state has positive branch mass and the
same normalized pure density used by the physical LCHS consumer. -/
theorem rational_label_conditional_output
    (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (y : Qatlib.Foundations.PureStateMath.QState (J × I)) (j₀ : J) :
    let S := Finset.univ.filter (fun x : J × I => x.1 = j₀)
    let v := fun i => y (j₀, i)
    ProjectiveConditionalState (Projector S) true y =
      (ConditionalState v).map (TensorState (Qatlib.Foundations.PureStateMath.Ket j₀)) ∧
    (∀ φ : Qatlib.Foundations.PureStateMath.QState I, ConditionalState v = some φ →
      0 < Qatlib.Foundations.PureStateMath.MeasureProb y S ∧ Qatlib.Foundations.PureStateMath.Normalized φ ∧ outerProduct φ = staticLchsOutputDensity v) := by
  dsimp only
  let S := Finset.univ.filter (fun x : J × I => x.1 = j₀)
  let v : Qatlib.Foundations.PureStateMath.QState I := fun i => y (j₀, i)
  let F : Matrix (J × I) I ℂ := prepareLift (Qatlib.Foundations.PureStateMath.Ket j₀)
  have hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F := prepareLift_isIsometry _ (by simp [Qatlib.Foundations.PureStateMath.Ket])
  have hlift (φ : Qatlib.Foundations.PureStateMath.QState I) : F *ᵥ φ = TensorState (Qatlib.Foundations.PureStateMath.Ket j₀) φ := by
    ext x
    simp [F, prepareLift, Matrix.mulVec, dotProduct, TensorState, ite_mul]
  have hcollapse : Collapse y S = F *ᵥ v := by
    rw [hlift]
    ext x
    rcases x with ⟨j, i⟩
    by_cases h : j = j₀
    · subst j
      simp [collapse_apply, S, v, TensorState, Qatlib.Foundations.PureStateMath.Ket]
    · simp [collapse_apply, S, v, TensorState, Qatlib.Foundations.PureStateMath.Ket, h]
  have hmass : Qatlib.Foundations.PureStateMath.MeasureProb y S = Qatlib.Foundations.PureStateMath.MeasureProb v Finset.univ := by
    simp only [S, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp [v]
  constructor
  · change ProjectiveConditionalState (Projector S) true y =
      (ConditionalState v).map (TensorState (Qatlib.Foundations.PureStateMath.Ket j₀))
    rw [ProjectiveConditionalState, projectiveBranch_projector, hcollapse,
      Qatlib.Concepts.BlockEncoding.Postselection.Encoding.IsIsometry.conditionalState_mulVec hF v]
    simp_rw [hlift]
  · intro φ hφ
    change ConditionalState v = some φ at hφ
    have hnormalized : Qatlib.Foundations.PureStateMath.Normalized φ := normalized_of_conditionalState_eq_some hφ
    unfold ConditionalState at hφ
    split_ifs at hφ with hp
    · have hstate : PostMeasure v Finset.univ = φ := Option.some.inj hφ
      refine ⟨hmass.symm ▸ hp, hnormalized, ?_⟩
      rw [← hstate, Qatlib.Concepts.BlockEncoding.Postselection.postMeasure_univ_eq_smul]
      unfold staticLchsOutputDensity
      congr 1

end QuantumAlgorithmResearch.LCHSCommutatorScaling
