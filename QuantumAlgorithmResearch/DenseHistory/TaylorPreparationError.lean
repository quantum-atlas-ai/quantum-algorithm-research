import QuantumAlgorithmResearch.DenseHistory.TaylorReferencePreparation
import QuantumAlgorithmResearch.DenseHistory.TaylorCleanSupport
import QuantumAlgorithmResearch.DenseHistory.TaylorLengthWeights
import Qatlib.Concepts.LchsSimulation.StaticLchs.HybridError
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Euclidean preparation error for the actual finite tree word, with a finite
precision selector and a consumer of the actual Taylor length-weight producer.
Parameterized rational rotations remain in the instruction alphabet. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorPreparationError

open Matrix Qatlib TaylorTreeAddresses TaylorPrefixMasses
open TaylorFiniteInstructions TaylorMassTreeWord TaylorReferencePreparation
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable def targetState (weights : List ℕ) : Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth (width weights))) :=
  ∑ j : Fin (2^(width weights)),
    (Real.sqrt ((weights.getD j.val 0 : ℝ)/(weights.sum:ℝ)) : ℂ) •
      Qatlib.Foundations.PureStateMath.Ket (desiredPattern (width weights) (width weights) j.val)

noncomputable def actualState (weights : List ℕ) (b : ℕ) :
    Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth (width weights))) :=
  Run 1 (reflectionCompile ((produceInstructions weights b).map interpret)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))

theorem reference_prepares_target (weights : List ℕ) (hM : 0 < weights.sum) :
    Run 1 (reflectionCompile (referenceWord weights)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) = targetState weights :=
  referenceWord_prepares weights hM

theorem actual_norm (weights : List ℕ) (b : ℕ) :
    ‖toEuclidean_fromVec (actualState weights b)‖ = 1 := by
  rw [actualState, run_reflectionCompile,
    norm_applyGate_of_mem_unitaryGroup (produce_unitary weights b)]
  exact (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket _)

theorem target_norm (weights : List ℕ) (hM : 0 < weights.sum) :
    ‖toEuclidean_fromVec (targetState weights)‖ = 1 := by
  rw [← reference_prepares_target weights hM, run_reflectionCompile,
    norm_applyGate_of_mem_unitaryGroup
      (reflectionProgramMatrix_unitary _ (referenceWord_legal weights))]
  exact (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket _)

theorem preparation_error (weights : List ℕ) (b : ℕ) (hM : 0 < weights.sum) :
    ‖toEuclidean_fromVec (actualState weights b - targetState weights)‖ ≤
      4*((TaylorPrefixMasses.produce weights).length:ℝ)/(2:ℝ)^b := by
  rw [actualState, ← reference_prepares_target weights hM]
  simp only [run_reflectionCompile]
  rw [show ApplyGate (reflectionProgramMatrix ((produceInstructions weights b).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) - ApplyGate (reflectionProgramMatrix (referenceWord weights))
      (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) =
      ApplyGate (reflectionProgramMatrix ((produceInstructions weights b).map interpret) -
        reflectionProgramMatrix (referenceWord weights)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) by
    simp only [ApplyGate, Matrix.sub_mulVec]]
  have h := norm_applyGate_le
    (reflectionProgramMatrix ((produceInstructions weights b).map interpret) -
      reflectionProgramMatrix (referenceWord weights)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))
  rw [(normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket _), mul_one] at h
  exact h.trans (produce_error weights b)

def nodePrecision (weights : List ℕ) (k : ℕ) : ℕ :=
  k + Nat.clog 2 (4*(TaylorPrefixMasses.produce weights).length)

/-- Cache the actual descriptor list before selecting precision and emitting
node instructions. This is finite data, with no matrix interpretation call. -/
def automaticInstructions (weights : List ℕ) (k : ℕ) :
    List (Instruction (physicalWidth (width weights))) :=
  let nodes := TaylorPrefixMasses.produce weights
  let b := k + Nat.clog 2 (4*nodes.length)
  nodes.flatMap (fun v => nodeInstructions (width weights) v b)

theorem automaticInstructions_eq (weights : List ℕ) (k : ℕ) :
    automaticInstructions weights k = produceInstructions weights (nodePrecision weights k) := rfl

theorem selected_bound (weights : List ℕ) (k : ℕ) :
    4*((TaylorPrefixMasses.produce weights).length:ℝ)/(2:ℝ)^(nodePrecision weights k) ≤
      1/(2:ℝ)^k := by
  have hc : 4*((TaylorPrefixMasses.produce weights).length:ℝ) ≤
      (2:ℝ)^(Nat.clog 2 (4*(TaylorPrefixMasses.produce weights).length)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2)
      (4*(TaylorPrefixMasses.produce weights).length)
  rw [nodePrecision, pow_add]
  apply (div_le_iff₀ (mul_pos (by positivity) (by positivity))).mpr
  calc
    _ ≤ (2:ℝ)^(Nat.clog 2 (4*(TaylorPrefixMasses.produce weights).length)) := hc
    _ = (1/(2:ℝ)^k)*((2:ℝ)^k*
        (2:ℝ)^(Nat.clog 2 (4*(TaylorPrefixMasses.produce weights).length))) := by
      field_simp

theorem automatic_error (weights : List ℕ) (k : ℕ) (hM : 0 < weights.sum) :
    ‖toEuclidean_fromVec
      (Run 1 (reflectionCompile ((automaticInstructions weights k).map interpret))
        (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) - targetState weights)‖ ≤ 1/(2:ℝ)^k := by
  rw [automaticInstructions_eq]
  exact (preparation_error weights (nodePrecision weights k) hM).trans (selected_bound weights k)

/-- No supplied output normalization: the original finite Taylor input checks
derive positive total mass of the actual returned list. -/
theorem taylor_mass_pos (p Q K : ℕ) (hQ : 0 < Q) (hp : 2*p ≤ Q) :
    0 < (TaylorLengthWeights.produce p Q K).weights.sum := by
  rw [TaylorLengthWeights.produce_sum_eq_denominator p Q K hQ
    (TaylorLengthWeights.ratio_range p Q hQ hp).2]
  exact TaylorLengthWeights.denominator_pos p Q K hQ

theorem taylor_preparation_error (p Q K k : ℕ) (hQ : 0 < Q) (hp : 2*p ≤ Q) :
    let weights := (TaylorLengthWeights.produce p Q K).weights
    ‖toEuclidean_fromVec
      (Run 1 (reflectionCompile ((automaticInstructions weights k).map interpret))
        (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) - targetState weights)‖ ≤ 1/(2:ℝ)^k :=
  automatic_error _ k (taylor_mass_pos p Q K hQ hp)

end QuantumAlgorithmResearch.DenseHistory.TaylorPreparationError
