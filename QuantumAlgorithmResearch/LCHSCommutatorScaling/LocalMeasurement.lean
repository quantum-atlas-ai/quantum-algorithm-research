import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalMeasurementModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalEmbedding
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalPauliSelect
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! The physical label measurement preserves the complete coherent data state.
Its projector tests only the label, while the actual encoding supplies the clean
workspace. All identities include zero-weight measurement branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix
open scoped Classical BigOperators

theorem localPhysicalCode_injective (n : ℕ) :
    Function.Injective (localPhysicalCode n) := by
  intro x y h
  apply localLabelDataCode_injective n
  apply (localDataJoin n).injective
  exact congrArg Prod.fst ((reflectionSplit (2 + n)).symm.injective h)

private theorem localPhysicalEmbed_sum {J : Type} [Fintype J] (n : ℕ)
    (ψ : J → Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    localPhysicalEmbed n (∑ j, ψ j) = ∑ j, localPhysicalEmbed n (ψ j) := by
  unfold localPhysicalEmbed
  have hj : relabelState (localDataJoin n) (localLabelDataPadding n *ᵥ ∑ j, ψ j) =
      ∑ j, relabelState (localDataJoin n) (localLabelDataPadding n *ᵥ ψ j) := by
    funext z
    simp only [relabelState, Function.comp_apply, Matrix.mulVec_sum, Finset.sum_apply]
  rw [hj, reflectionEmbed_sum]

private theorem localPhysicalEmbed_smul (n : ℕ) (a : ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    localPhysicalEmbed n (a • ψ) = a • localPhysicalEmbed n ψ := by
  change reflectionEmbed (2 + n) (localLabelJoin n (a • ψ)) =
    a • reflectionEmbed (2 + n) (localLabelJoin n ψ)
  rw [localLabelJoin_smul, reflectionEmbed_smul]

theorem localPhysicalEmbed_ket (n : ℕ) (x : Option (Fin 2) × Reg n) :
    localPhysicalEmbed n (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (localPhysicalCode n x) := by
  simpa only [localPhysicalEmbed, localLabelJoin, reflectionEmbed_ket,
    localPhysicalCode, localLabelDataCode] using
    congrArg (reflectionEmbed (2 + n)) (localLabelJoin_ket n x)

/-- The actual join and clean workspace are exactly one explicit basis padding. -/
theorem localPhysicalEmbed_eq_padState (n : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    localPhysicalEmbed n ψ = finiteBasisPadState (localPhysicalCode n) ψ := by
  calc
    localPhysicalEmbed n ψ = localPhysicalEmbed n (∑ x, ψ x • Qatlib.Foundations.PureStateMath.Ket x) :=
      congrArg (localPhysicalEmbed n) (state_ket_expansion ψ)
    _ = ∑ x, ψ x • Qatlib.Foundations.PureStateMath.Ket (localPhysicalCode n x) := by
      rw [localPhysicalEmbed_sum]
      simp only [localPhysicalEmbed_smul, localPhysicalEmbed_ket]
    _ = finiteBasisPadState (localPhysicalCode n) ψ := by
      conv_rhs => rw [state_ket_expansion ψ]
      simp only [finiteBasisPadState_sum, finiteBasisPadState_smul, finiteBasisPadState_ket]

theorem localPhysicalReadData_embed (n : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    localPhysicalReadData n (localPhysicalEmbed n ψ) = fun x => ψ (none, x) := by
  funext x
  unfold localPhysicalReadData
  rw [localPhysicalEmbed_eq_padState]
  exact finiteBasisPadState_apply_image _ (localPhysicalCode_injective n) ψ (none, x)

private theorem localPhysical_projector_intertwine (n : ℕ) :
    Projector (localPhysicalSuccessSet n) * finiteBasisPadding (localPhysicalCode n) =
      finiteBasisPadding (localPhysicalCode n) *
        Projector (Finset.univ.filter
          (fun x : Option (Fin 2) × Reg n => x.1 = none)) := by
  have hi : Function.Injective explicitThreeLabelCode := by decide
  ext z x
  simp only [Projector, Matrix.diagonal_mul, Matrix.mul_diagonal, finiteBasisPadding]
  by_cases hz : z = localPhysicalCode n x
  · subst z
    simp [localPhysicalSuccessSet, localPhysicalCode, hi.eq_iff]
  · simp [hz]

/-- Both outcomes act on the same embedded coherent state. -/
theorem localPhysical_projectiveBranch (n : ℕ) (o : Bool)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    ProjectiveBranch (Projector (localPhysicalSuccessSet n)) o (localPhysicalEmbed n ψ) =
      localPhysicalEmbed n (ProjectiveBranch
        (Projector (Finset.univ.filter
          (fun x : Option (Fin 2) × Reg n => x.1 = none))) o ψ) := by
  simp only [localPhysicalEmbed_eq_padState, finiteBasisPadState]
  cases o
  · change (1 - Projector (localPhysicalSuccessSet n)) *ᵥ
        (finiteBasisPadding (localPhysicalCode n) *ᵥ ψ) =
      finiteBasisPadding (localPhysicalCode n) *ᵥ
        ((1 - Projector (Finset.univ.filter
          (fun x : Option (Fin 2) × Reg n => x.1 = none))) *ᵥ ψ)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, localPhysical_projector_intertwine]
  · change Projector (localPhysicalSuccessSet n) *ᵥ
        (finiteBasisPadding (localPhysicalCode n) *ᵥ ψ) =
      finiteBasisPadding (localPhysicalCode n) *ᵥ
        (Projector (Finset.univ.filter
          (fun x : Option (Fin 2) × Reg n => x.1 = none)) *ᵥ ψ)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, localPhysical_projector_intertwine]

private theorem localPhysical_conditionalState (n : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    ConditionalState (localPhysicalEmbed n ψ) =
      (ConditionalState ψ).map (fun φ => localPhysicalEmbed n φ) := by
  have hE : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (finiteBasisPadding (localPhysicalCode n)) :=
    finiteBasisPadding_isometry _ (localPhysicalCode_injective n)
  simpa only [localPhysicalEmbed_eq_padState, finiteBasisPadState] using
    (Qatlib.Concepts.BlockEncoding.Postselection.Encoding.IsIsometry.conditionalState_mulVec hE) ψ

/-- G42: full physical padding, both label Born masses, and the coherent
successful data state, with no positive-probability premise. -/
theorem local_physical_padding_and_label_output (n : ℕ)
    (y : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    let S := Finset.univ.filter (fun x : Option (Fin 2) × Reg n => x.1 = none)
    let Y := localPhysicalEmbed n y
    let P := Projector (localPhysicalSuccessSet n)
    let v : Qatlib.Foundations.PureStateMath.QState (Reg n) := fun x => y (none, x)
    Function.Injective (localPhysicalCode n) ∧
    Y = finiteBasisPadState (localPhysicalCode n) y ∧
    (Qatlib.Foundations.PureStateMath.Normalized y → Qatlib.Foundations.PureStateMath.Normalized Y) ∧
    (∀ z : LocalPhysicalRegister n,
      (reflectionSplit (2 + n) z).2 ≠ (fun _ => false) → Y z = 0) ∧
    localPhysicalReadData n Y = v ∧
    (∀ o : Bool, ProjectiveBranchMass P o Y = ProjectiveBranchMass (Projector S) o y) ∧
    ProjectiveConditionalState P true Y =
      (ConditionalState v).map (fun φ =>
        localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ)) ∧
    (ProjectiveConditionalState P true Y).map (localPhysicalReadData n) = ConditionalState v := by
  dsimp only
  let S := Finset.univ.filter (fun x : Option (Fin 2) × Reg n => x.1 = none)
  let v : Qatlib.Foundations.PureStateMath.QState (Reg n) := fun x => y (none, x)
  have hE : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (finiteBasisPadding (localPhysicalCode n)) :=
    finiteBasisPadding_isometry _ (localPhysicalCode_injective n)
  have hcond : ProjectiveConditionalState (Projector (localPhysicalSuccessSet n)) true
      (localPhysicalEmbed n y) = (ConditionalState v).map
        (fun φ => localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ)) := by
    change ConditionalState (ProjectiveBranch _ _ _) = _
    rw [localPhysical_projectiveBranch, localPhysical_conditionalState]
    change (ProjectiveConditionalState (Projector S) true y).map
      (fun φ => localPhysicalEmbed n φ) = _
    rw [(rational_label_conditional_output (Reg n) (Option (Fin 2)) y none).1,
      Option.map_map]
    rfl
  refine ⟨localPhysicalCode_injective n, localPhysicalEmbed_eq_padState n y,
    ?_, ?_, localPhysicalReadData_embed n y, ?_, hcond, ?_⟩
  · intro hy
    rw [localPhysicalEmbed_eq_padState]
    exact finiteBasisPadState_normalized _ (localPhysicalCode_injective n) hy
  · intro z hz
    simp only [localPhysicalEmbed, reflectionEmbed, if_neg hz]
  · intro o
    unfold ProjectiveBranchMass
    rw [localPhysical_projectiveBranch, localPhysicalEmbed_eq_padState]
    exact (Qatlib.Concepts.BlockEncoding.Postselection.Encoding.IsIsometry.measureProb_mulVec hE) _
  · rw [hcond]
    cases hφ : ConditionalState v with
    | none => rfl
    | some φ =>
      change some (localPhysicalReadData n
        (localPhysicalEmbed n (TensorState (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2))) φ))) = some φ
      apply congrArg some
      rw [localPhysicalReadData_embed]
      funext x
      simp [TensorState, Qatlib.Foundations.PureStateMath.Ket]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
