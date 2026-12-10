import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalLabelPreparation
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! Algebra of the explicit label padding, register join and clean workspace.
These identities transport local gates without changing their support or count. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Classical Kronecker

theorem localLabelDataPadding_tensor (n : ℕ) :
    localLabelDataPadding n = finiteBasisPadding explicitThreeLabelCode ⊗ₖ
      (1 : Matrix (Reg n) (Reg n) ℂ) := by
  ext ⟨l,x⟩ ⟨j,y⟩
  simp only [localLabelDataPadding, localLabelDataCode, Prod.mk.injEq,
    Matrix.kroneckerMap_apply, finiteBasisPadding, Matrix.one_apply]
  split_ifs <;> simp_all

theorem localPhysicalLift_one (n : ℕ) :
    localPhysicalLift n (1 : Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ) = 1 := by
  simp [localPhysicalLift, reflectionLift, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one, tensorGate_one]

theorem localPhysicalLift_mul (n : ℕ)
    (U V : Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ) :
    localPhysicalLift n (U * V) = localPhysicalLift n U * localPhysicalLift n V := by
  simp only [localPhysicalLift, reflectionLift, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul]
  rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul (reflectionSplit (2 + n)).symm
    (TensorGate (relabelGate (localDataJoin n) U) 1)
    (TensorGate (relabelGate (localDataJoin n) V) 1), tensorGate_mul, Matrix.one_mul]

theorem localPhysicalLift_adjoint (n : ℕ)
    (U : Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ) :
    localPhysicalLift n Uᴴ = (localPhysicalLift n U)ᴴ := by
  simp only [localPhysicalLift, reflectionLift, TensorGate, relabelGate,
    Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

theorem localPhysicalLift_unitary (n : ℕ)
    (U : Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Reg 2 × Reg n) ℂ) :
    localPhysicalLift n U ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    ← localPhysicalLift_adjoint, ← localPhysicalLift_mul]
  have hu : Uᴴ * U = 1 := by simpa only [Matrix.star_eq_conjTranspose]
    using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [hu, localPhysicalLift_one]

theorem localPhysicalLift_apply (n : ℕ)
    (U : Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 2 × Reg n)) :
    ApplyGate (localPhysicalLift n U)
      (reflectionEmbed (2 + n) (relabelState (localDataJoin n) ψ)) =
    reflectionEmbed (2 + n) (relabelState (localDataJoin n) (ApplyGate U ψ)) := by
  rw [localPhysicalLift, reflectionLift_embed, applyGate_relabelGate]

/-- A rectangular label intertwiner remains exact with arbitrary coherent data. -/
theorem localLabelDataPadding_intertwine (n : ℕ)
    (U : Matrix (Reg 2) (Reg 2) ℂ)
    (V : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ)
    (h : U * finiteBasisPadding explicitThreeLabelCode =
      finiteBasisPadding explicitThreeLabelCode * V) :
    TensorGate U (1 : Matrix (Reg n) (Reg n) ℂ) * localLabelDataPadding n =
      localLabelDataPadding n * TensorGate V (1 : Matrix (Reg n) (Reg n) ℂ) := by
  rw [localLabelDataPadding_tensor]
  simp only [TensorGate, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [h]

/-- The inverse of an actual unitary intertwiner preserves the same embedded state. -/
theorem local_adjoint_intertwine {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (E : Qatlib.Foundations.PureStateMath.QState I → Qatlib.Foundations.PureStateMath.QState J)
    (U : Matrix J J ℂ) (V : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup J ℂ) (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (h : ∀ ψ, U *ᵥ E ψ = E (V *ᵥ ψ)) :
    ∀ ψ, Uᴴ *ᵥ E ψ = E (Vᴴ *ᵥ ψ) := by
  intro ψ
  have hu : Uᴴ * U = 1 := by simpa only [Matrix.star_eq_conjTranspose]
    using Matrix.mem_unitaryGroup_iff'.mp hU
  have hv : V * Vᴴ = 1 := by simpa only [Matrix.star_eq_conjTranspose]
    using Matrix.mem_unitaryGroup_iff.mp hV
  have he := congrArg (fun z => Uᴴ *ᵥ z) (h (Vᴴ *ᵥ ψ))
  simpa only [Matrix.mulVec_mulVec, hu, hv, Matrix.one_mulVec] using he.symm

theorem localLabelDataPadding_isometry (n : ℕ) :
    (localLabelDataPadding n)ᴴ * localLabelDataPadding n = 1 := by
  rw [localLabelDataPadding_tensor, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul,
    finiteBasisPadding_isometry explicitThreeLabelCode
      (rational_three_label_prepare_local (fun _ => 0) 0).1]
  exact tensorGate_one

def localLabelJoin (n : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) : Qatlib.Foundations.PureStateMath.QState (Reg (2+n)) :=
  relabelState (localDataJoin n) (localLabelDataPadding n *ᵥ ψ)

theorem localLabelJoin_smul (n : ℕ) (z : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    localLabelJoin n (z • ψ) = z • localLabelJoin n ψ := by
  funext x
  simp [localLabelJoin, Matrix.mulVec_smul, relabelState, Function.comp_def]

theorem localLabelJoin_sub (n : ℕ) (ψ φ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    localLabelJoin n (ψ - φ) = localLabelJoin n ψ - localLabelJoin n φ := by
  funext x
  simp [localLabelJoin, Matrix.mulVec_sub, relabelState, Function.comp_def]

theorem localLabelJoin_inner (n : ℕ) (ψ φ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    Qatlib.Foundations.PureStateMath.Inner (localLabelJoin n ψ) (localLabelJoin n φ) = Qatlib.Foundations.PureStateMath.Inner ψ φ := by
  rw [localLabelJoin, localLabelJoin, inner_relabelState]
  simp only [Qatlib.Foundations.PureStateMath.Inner, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    localLabelDataPadding_isometry, Matrix.vecMul_one]

theorem localLabelJoin_ket (n : ℕ) (x : Option (Fin 2) × Reg n) :
    localLabelJoin n (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (localDataJoin n (localLabelDataCode n x)) := by
  have hp : localLabelDataPadding n *ᵥ Qatlib.Foundations.PureStateMath.Ket x = Qatlib.Foundations.PureStateMath.Ket (localLabelDataCode n x) := by
    funext y
    simp [localLabelDataPadding, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  rw [localLabelJoin, hp]
  funext y
  simp only [relabelState, Function.comp_apply, Qatlib.Foundations.PureStateMath.Ket]
  simp only [show ((localDataJoin n).symm y = localLabelDataCode n x) ↔
    y = localDataJoin n (localLabelDataCode n x) from
      (localDataJoin n).symm_apply_eq]

theorem localLabelJoin_source (n : ℕ) (x : Option (Fin 2) × Reg n)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    ApplyGate (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket (localDataJoin n (localLabelDataCode n x)))))
      (localLabelJoin n ψ) =
    localLabelJoin n (ApplyGate (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket x))) ψ) := by
  rw [← localLabelJoin_ket, applyGate_reflectionAbout, applyGate_reflectionAbout]
  simp only [ApplyGate, outerProduct_mulVec, localLabelJoin_inner]
  rw [localLabelJoin_sub, localLabelJoin_smul, localLabelJoin_smul]

/-- Turn a head-first fixed circuit into matrix-product syntax without changing its action. -/
theorem local_reverse_gates_apply {I : Type} [Fintype I] [DecidableEq I]
    (O : Matrix I I ℂ) (gs : List (Matrix I I ℂ)) (ψ : Qatlib.Foundations.PureStateMath.QState I) :
    evaluate O (gs.reverse.map Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate) *ᵥ ψ =
      Run (1 : Matrix I I ℂ) (gs.map Qatlib.Foundations.QueryWordCore.Circuit.Step.gate) ψ := by
  induction gs generalizing ψ with
  | nil => simp [evaluate]
  | cons g gs ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      evaluate_append, evaluate, instructionMatrix, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, run_gate]
    exact ih (g *ᵥ ψ)

theorem localPhysicalEmbed_intertwine (n : ℕ)
    (U : Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ)
    (V : Matrix (Option (Fin 2) × Reg n) (Option (Fin 2) × Reg n) ℂ)
    (h : U * localLabelDataPadding n = localLabelDataPadding n * V)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    localPhysicalLift n U *ᵥ localPhysicalEmbed n ψ = localPhysicalEmbed n (V *ᵥ ψ) := by
  change ApplyGate (localPhysicalLift n U)
    (reflectionEmbed (2+n) (relabelState (localDataJoin n) (localLabelDataPadding n *ᵥ ψ))) = _
  rw [localPhysicalLift_apply]
  unfold localPhysicalEmbed
  congr 2
  change U *ᵥ (localLabelDataPadding n *ᵥ ψ) = localLabelDataPadding n *ᵥ (V *ᵥ ψ)
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]

theorem localPhysicalPrepareWord_intertwine (n : ℕ) (c h d : ℚ) (b : ℕ)
    (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    evaluate O (localPhysicalPrepareWord n c h d b) *ᵥ localPhysicalEmbed n ψ =
      localPhysicalEmbed n (TensorGate (rationalWeightPrepare (rationalRescaledWeights c h d) b)
        (1 : Matrix (Reg n) (Reg n) ℂ) *ᵥ ψ) := by
  let w := rationalRescaledWeights c h d
  let U := fun j : Fin 2 => gaussianSmallMatrix (rationalThreeLabelGateData w b j)
  have hlabel : (U 1 * U 0) * finiteBasisPadding explicitThreeLabelCode =
      finiteBasisPadding explicitThreeLabelCode * rationalWeightPrepare w b := by
    apply Matrix.ext_iff_mulVec.mpr
    intro φ
    have hh := (rational_three_label_prepare_local w b).2.2.2.2.2.2.1 φ
    simpa only [rationalThreeLabelPrepareCircuit, Run, ApplyGate, finiteBasisPadState,
      Matrix.mulVec_mulVec, Matrix.mul_assoc] using hh
  have hlift := localLabelDataPadding_intertwine n (U 1 * U 0)
    (rationalWeightPrepare w b) hlabel
  have heval : evaluate O (localPhysicalPrepareWord n c h d b) =
      localPhysicalLift n (TensorGate (U 1 * U 0) (1 : Matrix (Reg n) (Reg n) ℂ)) := by
    simp only [localPhysicalPrepareWord, evaluate, instructionMatrix, Matrix.mul_one]
    rw [← localPhysicalLift_mul, tensorGate_mul, Matrix.one_mul]
  rw [heval]
  exact localPhysicalEmbed_intertwine n _ _ hlift ψ

theorem localPhysicalPrepareWord_wellFormed (n : ℕ) (c h d : ℚ) (b : ℕ) :
    WellFormedAdjointCircuit (localPhysicalPrepareWord n c h d b) := by
  have hu := fun j => (rational_three_label_prepare_local
    (rationalRescaledWeights c h d) b).2.2.1 j
  simp only [localPhysicalPrepareWord, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.gate_cons_iff,
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.nil, and_true]
  exact ⟨localPhysicalLift_unitary n _ (tensorGate_unitary (hu 1).2.1 (by simp)),
    localPhysicalLift_unitary n _ (tensorGate_unitary (hu 0).2.1 (by simp))⟩

theorem localPhysicalLift_fixedWord (n : ℕ)
    (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
    (gs : List (Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ)) :
    evaluate O (gs.reverse.map (fun U => Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate (localPhysicalLift n U))) =
      localPhysicalLift n (evaluate 1 (gs.reverse.map Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate)) := by
  induction gs with
  | nil => simp [evaluate, localPhysicalLift_one]
  | cons g gs ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      evaluate_append, evaluate, instructionMatrix, Matrix.mul_one]
    rw [ih, ← localPhysicalLift_mul]

/-- The existing actual numerical word has its exact sandwich value without
requiring any positive coefficient-mass or approximation assumption. -/
theorem rationalLCUWord_evaluate {I : Type} [Fintype I] [DecidableEq I]
    (w : Option (Fin 2) → ℚ) (b : ℕ)
    (O : Matrix (Option (Fin 2) × I) (Option (Fin 2) × I) ℂ) :
    evaluate O (rationalWeightLCUWord I w b) =
      (TensorGate (rationalWeightPrepare w b) (1 : Matrix I I ℂ))ᴴ * O *
        TensorGate (rationalWeightPrepare w b) (1 : Matrix I I ℂ) := by
  have hp : evaluate O (rationalWeightLiftWord I w b) =
      TensorGate (rationalWeightPrepare w b) (1 : Matrix I I ℂ) := by
    have hh := weight_lift_evaluate I (rationalWeightGate w b)
      (List.ofFn (fun j : Fin 2 => j)) O
    simpa only [List.map_ofFn, Function.comp_def, rationalWeightLiftWord,
      rationalWeightPrepare, rationalWeightWord] using hh
  rw [rationalWeightLCUWord, evaluate_append, evaluate_append, evaluate_adjointCircuit, hp]
  simp [evaluate, instructionMatrix, Matrix.mul_assoc]

theorem local_intertwine_mul {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (E : Qatlib.Foundations.PureStateMath.QState I → Qatlib.Foundations.PureStateMath.QState J)
    (U₁ U₂ : Matrix J J ℂ) (V₁ V₂ : Matrix I I ℂ)
    (h₁ : ∀ ψ, U₁ *ᵥ E ψ = E (V₁ *ᵥ ψ))
    (h₂ : ∀ ψ, U₂ *ᵥ E ψ = E (V₂ *ᵥ ψ)) :
    ∀ ψ, (U₁ * U₂) *ᵥ E ψ = E ((V₁ * V₂) *ᵥ ψ) := by
  intro ψ
  rw [← Matrix.mulVec_mulVec, h₂, h₁, Matrix.mulVec_mulVec]

theorem local_intertwine_pow {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (E : Qatlib.Foundations.PureStateMath.QState I → Qatlib.Foundations.PureStateMath.QState J)
    (U : Matrix J J ℂ) (V : Matrix I I ℂ)
    (h : ∀ ψ, U *ᵥ E ψ = E (V *ᵥ ψ)) (r : ℕ) :
    ∀ ψ, U ^ r *ᵥ E ψ = E (V ^ r *ᵥ ψ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simpa only [pow_succ] using local_intertwine_mul E (U^r) U (V^r) V ih h

theorem local_evaluate_replicate {I : Type} [Fintype I] [DecidableEq I]
    (O : Matrix I I ℂ) (word : List (AdjointStep I)) (r : ℕ) :
    evaluate O (List.replicate r word).flatten = (evaluate O word)^r := by
  induction r with
  | zero => simp [evaluate]
  | succ r ih => simp [List.replicate_succ, evaluate_append, ih, pow_succ']

theorem local_evaluatePrepared_replicate {I : Type} [Fintype I] [DecidableEq I]
    (O T : Matrix I I ℂ) (word : List (PreparedStep I)) (r : ℕ) :
    evaluatePrepared O T (List.replicate r word).flatten = (evaluatePrepared O T word)^r := by
  induction r with
  | zero => simp [evaluatePrepared]
  | succ r ih => simp [List.replicate_succ, evaluatePrepared_append, ih, pow_succ']

end QuantumAlgorithmResearch.LCHSCommutatorScaling
