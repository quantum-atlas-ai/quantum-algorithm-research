import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalEmbedding
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalSourceReflection
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! Exact source, mark and input boundaries for the actual local word. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Classical Kronecker

theorem localPhysicalSourceWord_intertwine (n : ℕ) (i₀ : Reg n)
    (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    evaluate O (localPhysicalSourceWord n i₀) *ᵥ localPhysicalEmbed n ψ =
      localPhysicalEmbed n (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket (none, i₀))) *ᵥ ψ) := by
  let gs := localSourceSteps (2 + n) (localDataJoin n (explicitThreeLabelCode none, i₀))
  have he : evaluate O (localPhysicalSourceWord n i₀) *ᵥ localPhysicalEmbed n ψ =
      Run (1 : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
        (reflectionCompile gs) (localPhysicalEmbed n ψ) := by
    simpa only [localPhysicalSourceWord, List.map_reverse, List.map_map,
      Function.comp_def, reflectionCompile] using
      local_reverse_gates_apply O (gs.map reflectionGateMatrix) (localPhysicalEmbed n ψ)
  rw [he]
  change Run 1 (reflectionCompile gs)
    (reflectionEmbed (2 + n) (localLabelJoin n ψ)) = _
  rw [(local_source_reflection_actual (2 + n)
    (localDataJoin n (explicitThreeLabelCode none, i₀))).2.2.2.2.2]
  change reflectionEmbed (2 + n)
    (ApplyGate (ReflectionAbout (outerProduct
      (Qatlib.Foundations.PureStateMath.Ket (localDataJoin n (localLabelDataCode n (none, i₀)))))) (localLabelJoin n ψ)) =
    reflectionEmbed (2 + n) (localLabelJoin n
      (ApplyGate (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket (none, i₀)))) ψ))
  rw [localLabelJoin_source]

theorem localPhysicalInput_intertwine (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    localPhysicalInput n B *ᵥ localPhysicalEmbed n ψ =
      localPhysicalEmbed n
        (TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B *ᵥ ψ) := by
  apply localPhysicalEmbed_intertwine n _ _ ?_ ψ
  rw [localLabelDataPadding_tensor]
  simp only [TensorGate, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem localPhysicalInput_adjoint (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ) :
    (localPhysicalInput n B)ᴴ = localPhysicalInput n Bᴴ := by
  unfold localPhysicalInput
  rw [← localPhysicalLift_adjoint]
  simp only [TensorGate, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem localPhysicalInput_adjoint_intertwine (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    (localPhysicalInput n B)ᴴ *ᵥ localPhysicalEmbed n ψ =
      localPhysicalEmbed n
        ((TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B)ᴴ *ᵥ ψ) := by
  rw [localPhysicalInput_adjoint]
  simpa only [TensorGate, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] using
    localPhysicalInput_intertwine n Bᴴ ψ

theorem localPhysicalInput_unitary (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    localPhysicalInput n B ∈ Matrix.unitaryGroup (LocalPhysicalRegister n) ℂ :=
  localPhysicalLift_unitary n _ (tensorGate_unitary (by simp) hB)

theorem localPhysicalSourceWord_wellFormed (n : ℕ) (i₀ : Reg n) :
    WellFormedAdjointCircuit (localPhysicalSourceWord n i₀) := by
  intro U hU
  obtain ⟨g, hg, he⟩ := List.mem_map.mp hU
  have hmatrix : reflectionGateMatrix g = U := by injection he
  rw [← hmatrix]
  exact reflectionGateMatrix_mem_unitary
    ((local_source_reflection_actual (2 + n)
      (localDataJoin n (explicitThreeLabelCode none, i₀))).1 g (List.mem_reverse.mp hg))

private theorem local_mark_table :
    gaussianSmallMatrix (rationalSelectPhaseTable (-1) 0 0) =
      Matrix.diagonal (fun l : Reg 2 =>
        if l = explicitThreeLabelCode none then (-1 : ℂ) else 1) := by
  ext x y
  by_cases hxy : x = y
  · subst y
    by_cases hx : x = explicitThreeLabelCode none <;>
      simp [gaussianSmallMatrix, rationalSelectPhaseTable, rationalRealSignPhase,
        rationalImagSignPhase, gaussianRatComplex, hx]
  · simp [gaussianSmallMatrix, rationalSelectPhaseTable, gaussianRatComplex,
      hxy]

private theorem local_mark_unitary :
    gaussianSmallMatrix (rationalSelectPhaseTable (-1) 0 0) ∈
      Matrix.unitaryGroup (Reg 2) ℂ := by
  rw [local_mark_table, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext l
  by_cases hl : l = explicitThreeLabelCode none <;> simp [hl]

private theorem local_mark_padding :
    gaussianSmallMatrix (rationalSelectPhaseTable (-1) 0 0) *
        finiteBasisPadding explicitThreeLabelCode =
      finiteBasisPadding explicitThreeLabelCode *
        Matrix.diagonal (fun j : Option (Fin 2) => if j = none then (-1 : ℂ) else 1) := by
  have hinj : Function.Injective explicitThreeLabelCode :=
    (rational_three_label_prepare_local (fun _ => 0) 0).1
  rw [local_mark_table]
  ext l j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, finiteBasisPadding]
  by_cases hl : l = explicitThreeLabelCode j
  · subst l
    simp [hinj.eq_iff]
  · simp [hl]

private theorem local_mark_tensor (n : ℕ) :
    TensorGate
      (Matrix.diagonal (fun j : Option (Fin 2) => if j = none then (-1 : ℂ) else 1))
      (1 : Matrix (Reg n) (Reg n) ℂ) =
    preparedMark (Finset.univ.filter (fun x : Option (Fin 2) × Reg n => x.1 = none)) := by
  ext ⟨j, x⟩ ⟨k, y⟩
  by_cases hjk : j = k <;> by_cases hxy : x = y <;> by_cases hj : j = none <;>
    simp [TensorGate, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
      preparedMark, Projector, Matrix.sub_apply, Matrix.smul_apply, Prod.mk.injEq,
      hjk, hxy, hj]
  all_goals split_ifs <;> norm_num

theorem localPhysicalMarkWord_intertwine (n : ℕ)
    (O : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × Reg n)) :
    evaluate O (localPhysicalMarkWord n) *ᵥ localPhysicalEmbed n ψ =
      localPhysicalEmbed n
        (preparedMark (Finset.univ.filter
          (fun x : Option (Fin 2) × Reg n => x.1 = none)) *ᵥ ψ) := by
  simp only [localPhysicalMarkWord, evaluate, instructionMatrix, Matrix.mul_one]
  have hpad := localLabelDataPadding_intertwine n _ _ local_mark_padding
  rw [local_mark_tensor] at hpad
  exact localPhysicalEmbed_intertwine n _ _ hpad ψ

theorem localPhysicalMarkWord_wellFormed (n : ℕ) :
    WellFormedAdjointCircuit (localPhysicalMarkWord n) := by
  simp only [localPhysicalMarkWord, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.gate_cons_iff,
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.nil, and_true]
  exact localPhysicalLift_unitary n _ (tensorGate_unitary local_mark_unitary (by simp))

end QuantumAlgorithmResearch.LCHSCommutatorScaling
