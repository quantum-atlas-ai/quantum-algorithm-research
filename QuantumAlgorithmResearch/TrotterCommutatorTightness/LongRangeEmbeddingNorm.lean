import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLocalBudget
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler

/-! The actual arbitrary two-qubit embedding is a relabeled tensor with an
identity spectator. Its L2 norm and full operator error are preserved exactly,
including global phases and the register with exactly two sites. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open TriangleSpectralBound MatchingAugmentedSDP
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Extract the two ordered source wires and retain every spectator coordinate. -/
def splitTwoWires (u v : V) (huv : u ≠ v) :
    (V → Fin 2) ≃ (Fin 2 × Fin 2) × ({w : V // w ≠ u ∧ w ≠ v} → Fin 2) where
  toFun x := ((x u, x v), fun w => x w)
  invFun p w := if hu : w = u then p.1.1 else
    if hv : w = v then p.1.2 else p.2 ⟨w, hu, hv⟩
  left_inv x := by
    funext w
    dsimp
    split_ifs with hu hv
    · exact congrArg x hu.symm
    · exact congrArg x hv.symm
    · rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, rest⟩
    apply Prod.ext
    · apply Prod.ext
      · simp
      · simp [huv.symm]
    · funext w
      simp [w.property.1, w.property.2]

theorem embedTwoQubit_eq_tensor (u v : V) (huv : u ≠ v)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedTwoQubit u v A = relabelGate (splitTwoWires u v huv).symm (TensorGate A 1) := by
  ext x y
  have he :
      (fun w : {w : V // w ≠ u ∧ w ≠ v} => x w) =
        (fun w : {w : V // w ≠ u ∧ w ≠ v} => y w) ↔
      ∀ w : V, w ≠ u → w ≠ v → x w = y w := by
    constructor
    · intro h w hwu hwv
      exact congrFun h ⟨w, hwu, hwv⟩
    · intro h
      funext w
      exact h w w.property.1 w.property.2
  simp only [embedTwoQubit, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, splitTwoWires, Equiv.coe_fn_mk, tensorGate_apply, Matrix.one_apply, he]
  split_ifs <;> simp

/-- Full operator error, without Hermitian, unitary, traceless or product assumptions. -/
theorem embedTwoQubit_norm_error (u v : V) (huv : u ≠ v)
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ‖embedTwoQubit u v A - embedTwoQubit u v B‖ = ‖A - B‖ := by
  rw [embedTwoQubit_eq_tensor u v huv A, embedTwoQubit_eq_tensor u v huv B,
    l2_norm_relabelGate_sub]
  exact (l2_tensor_ancilla_error
    (J := {w : V // w ≠ u ∧ w ≠ v} → Fin 2) A B).1

theorem embedTwoQubit_norm (u v : V) (huv : u ≠ v)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ‖embedTwoQubit u v A‖ = ‖A‖ := by
  have hz : embedTwoQubit u v (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 0 := by
    ext x y
    simp [embedTwoQubit]
  simpa only [hz, sub_zero] using embedTwoQubit_norm_error u v huv A 0

/-- Local input-matrix norms feed the proved global incident-norm consumer. -/
theorem pair_source_commutator_sum_local {ι : Type*} [Fintype ι]
    (src dst : ι → V) (hne : ∀ i, src i ≠ dst i)
    (A : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (localStrength : ℝ)
    (hlocalStrength : ∀ v, (∑ i, if v ∈ ({src i, dst i} : Finset V) then
      ‖A i‖ else 0) ≤ localStrength)
    {S : Finset V} {P : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hP : TensorSupported S P) :
    (∑ i, ‖embedTwoQubit (src i) (dst i) (A i) * P -
      P * embedTwoQubit (src i) (dst i) (A i)‖) ≤ 2*(S.card : ℝ)*localStrength*‖P‖ := by
  apply pair_source_commutator_sum src dst hne A localStrength _ hP
  intro v
  simpa only [embedTwoQubit_norm _ _ (hne _) _] using hlocalStrength v

#print axioms splitTwoWires
#print axioms embedTwoQubit_eq_tensor
#print axioms embedTwoQubit_norm_error
#print axioms embedTwoQubit_norm
#print axioms pair_source_commutator_sum_local
end TrotterLongRangeResearch
