import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonBlockModel
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
import Qatlib.Foundations.BornMetrics.EventProbability
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Coherent offset geometry with dormant accepted coordinates

The active block carries the reference and phase coordinates. The dormant block
is the identity, and the prepared state has zero dormant amplitudes. These
identities concern actual matrices and states in the original relabeled space.
The algebraic identities and amplitude computation require no phase promise.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Matrix
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}

/-- Extending a gate by the dormant identity preserves multiplication. -/
theorem poisson_block_gate_mul (e : (Fin (n + 1) ⊕ Fin r) ≃ I)
    (A B : Operator (n + 1)) :
    poissonBlockGate e (A * B) = poissonBlockGate e A * poissonBlockGate e B := by
  have hblock :
      Matrix.fromBlocks (A * B) 0 0 (1 : Operator r) =
        Matrix.fromBlocks A 0 0 (1 : Operator r) *
          Matrix.fromBlocks B 0 0 (1 : Operator r) := by
    simp [Matrix.fromBlocks_multiply]
  unfold poissonBlockGate relabelGate
  change (Matrix.fromBlocks (A * B) 0 0 (1 : Operator r)).submatrix e.symm e.symm = _
  rw [hblock]
  exact (Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm).symm

/-- A physical active gate remains physical in the whole original space. -/
theorem poisson_block_gate_unitary (e : (Fin (n + 1) ⊕ Fin r) ≃ I)
    (A : Operator (n + 1))
    (hA : A ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    poissonBlockGate e A ∈ Matrix.unitaryGroup I ℂ := by
  have hAA : A.conjTranspose * A = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hA
  have hadj : (Matrix.fromBlocks A 0 0 (1 : Operator r)).conjTranspose =
      Matrix.fromBlocks A.conjTranspose 0 0 (1 : Operator r) := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  have hblock : (Matrix.fromBlocks A 0 0 (1 : Operator r)).conjTranspose *
      Matrix.fromBlocks A 0 0 (1 : Operator r) = 1 := by
    rw [hadj]
    simp [Matrix.fromBlocks_multiply, hAA]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  change ((Matrix.fromBlocks A 0 0 (1 : Operator r)).submatrix e.symm e.symm).conjTranspose *
    (Matrix.fromBlocks A 0 0 (1 : Operator r)).submatrix e.symm e.symm = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hblock,
    Matrix.submatrix_one_equiv]

/-- Zero extension and relabeling preserve mass even for unnormalized inputs. -/
theorem poisson_block_state_mass (e : (Fin (n + 1) ⊕ Fin r) ≃ I)
    (x : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) :
    branchMass (poissonBlockState e x) = branchMass x := by
  change (∑ i : I, ‖(Sum.elim x (fun _ : Fin r => (0 : ℂ))) (e.symm i)‖ ^ 2) =
    ∑ j : Fin (n + 1), ‖x j‖ ^ 2
  rw [e.symm.sum_comp (fun j : Fin (n+1) ⊕ Fin r =>
    ‖(Sum.elim x (fun _ : Fin r => (0 : ℂ))) j‖^2)]
  simp [Fintype.sum_sum_type]

/-- The actual block gate acts on a zero-extended state by its active block. -/
theorem poisson_block_gate_apply (e : (Fin (n + 1) ⊕ Fin r) ≃ I)
    (A : Operator (n + 1)) (x : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) :
    ApplyGate (poissonBlockGate e A) (poissonBlockState e x) =
      poissonBlockState e (ApplyGate A x) := by
  unfold poissonBlockGate poissonBlockState
  rw [applyGate_relabelGate]
  apply congrArg (relabelState e)
  funext i
  cases i <;>
    simp [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- The known preparation is a full-space unitary preparing the zero-extended
coherent anchor from any supplied normalized complex input. -/
theorem poisson_block_preparation (e : (Fin (n + 1) ⊕ Fin r) ≃ I)
    (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (v : Qatlib.Foundations.PureStateMath.QState I) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    poissonBlockPreparation e m v ∈ Matrix.unitaryGroup I ℂ ∧
      ApplyGate (poissonBlockPreparation e m v) v =
        poissonBlockState e (poissonOffsetAnchor n m) := by
  have hanchor : Qatlib.Foundations.PureStateMath.Normalized (poissonBlockState e (poissonOffsetAnchor n m)) := by
    change branchMass (poissonBlockState e (poissonOffsetAnchor n m)) = 1
    rw [poisson_block_state_mass]
    exact poisson_offset_anchor_normalized n hn m hm0 hm1
  have ha := Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary
    (poissonBlockState e (poissonOffsetAnchor n m)) (e (.inl 0)) hanchor
  have hvU := Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary v (e (.inl 0)) hv
  have hVV : (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v (e (.inl 0))).conjTranspose *
      Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v (e (.inl 0)) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hvU
  have hinv : ApplyGate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v (e (.inl 0))).conjTranspose v =
      Qatlib.Foundations.PureStateMath.Ket (e (.inl 0)) := by
    calc
      _ = ApplyGate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v (e (.inl 0))).conjTranspose
          (ApplyGate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v (e (.inl 0))) (Qatlib.Foundations.PureStateMath.Ket (e (.inl 0)))) :=
        congrArg (ApplyGate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v (e (.inl 0))).conjTranspose)
          (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_mulVec_ket v (e (.inl 0))).symm
      _ = ApplyGate ((Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v (e (.inl 0))).conjTranspose *
          Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v (e (.inl 0))) (Qatlib.Foundations.PureStateMath.Ket (e (.inl 0))) :=
        (applyGate_mul _ _ _).symm
      _ = Qatlib.Foundations.PureStateMath.Ket (e (.inl 0)) := by rw [hVV, applyGate_one]
  constructor
  · exact (Matrix.unitaryGroup I ℂ).mul_mem ha (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hvU)
  · rw [poissonBlockPreparation, applyGate_mul, hinv]
    exact Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_mulVec_ket
      (poissonBlockState e (poissonOffsetAnchor n m)) (e (.inl 0))

/-- The block diagonal is exactly the selected-phase oracle, including its
fixed reference and dormant coordinates. The existing oracle uses `Fin d`. -/
theorem poisson_block_selected_phase {d s : ℕ}
    (e : (Fin (n + 1) ⊕ Fin r) ≃ Fin d) (z : Fin s → ℂ) (w : Fin n → Fin s) :
    poissonBlockGate e (poissonSelectedPhase (poissonOffsetSelector n) z w) =
      poissonSelectedPhase (poissonBlockSelector e) z w := by
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  cases i <;> cases j <;>
    simp [poissonBlockGate, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
      poissonBlockSelector, poissonSelectedPhase, Matrix.diagonal_apply,
      Matrix.one_apply, e.injective.eq_iff]

/-- The higher-rank target has the actual coherent-offset amplitude. Dormant
accepted coordinates contribute zero because the preparation has no mass there.
The phase table can be any complex table; unitarity is not needed for the identity. -/
theorem poisson_block_amplitude (e : (Fin (n + 1) ⊕ Fin r) ≃ I)
    (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (v : Qatlib.Foundations.PureStateMath.QState I) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (z : Fin n → ℂ) :
    poissonBlockAmplitude (poissonBlockGate e (poissonOffsetProjector n m)) v
        (poissonBlockGate e (poissonOffsetDiagonal z) * poissonBlockPreparation e m v) =
      ‖(m : ℂ) + (1 - m : ℂ) * ((∑ j, z j) / (n : ℂ))‖ := by
  unfold poissonBlockAmplitude
  rw [applyGate_mul, (poisson_block_preparation e hn m hm0 hm1 v hv).2,
    poisson_block_gate_apply, poisson_block_gate_apply, poisson_block_state_mass]
  change Real.sqrt (branchMass (outerProduct (poissonOffsetAnchor n m) *ᵥ
    (ApplyGate (poissonOffsetDiagonal z) (poissonOffsetAnchor n m)))) = _
  rw [outerProduct_mulVec, poisson_offset_overlap n m hm0 hm1 z]
  change Real.sqrt (Qatlib.Foundations.PureStateMath.MeasureProb
    (((m : ℂ) + (1 - m : ℂ) * ((∑ j, z j) / (n : ℂ))) •
      poissonOffsetAnchor n m) Finset.univ) = _
  rw [measureProb_smul,
    measureProb_univ (poisson_offset_anchor_normalized n hn m hm0 hm1), mul_one]
  exact Real.sqrt_sq (norm_nonneg _)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
