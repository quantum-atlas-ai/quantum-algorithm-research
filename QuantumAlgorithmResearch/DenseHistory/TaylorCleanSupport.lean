import QuantumAlgorithmResearch.DenseHistory.TaylorPrefixBasis
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-! Exact cleanliness of the actual finite tree word on arbitrary coherent
clean-supported input states. Ideal zero-mass branches need not stay empty. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorCleanSupport

open Matrix TaylorTreeAddresses TaylorPrefixMasses TaylorPrefixNode
open TaylorFiniteInstructions TaylorMassTreeWord
open scoped Classical BigOperators

def CleanLabel (q : ℕ) (x : Reg (physicalWidth q)) : Prop :=
  ∀ j : Fin (q-2), x (workWire q j) = false

def CleanSupport (q : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth q))) : Prop :=
  ∀ x, ¬ CleanLabel q x → ψ x = 0

theorem ket_clean (q : ℕ) (x : Reg (physicalWidth q)) (hx : CleanLabel q x) :
    CleanSupport q (Qatlib.Foundations.PureStateMath.Ket x) := by
  intro y hy
  have hne : y ≠ x := by rintro rfl; exact hy hx
  simp only [Qatlib.Foundations.PureStateMath.Ket, if_neg hne]

theorem fiber_clean (q : ℕ) (t : Fin (physicalWidth q)) (ht : t.val < q)
    (x : Reg (physicalWidth q)) (hx : CleanLabel q x) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    CleanSupport q (multiWireState t x φ) := by
  have hb (bit : Bool) : CleanLabel q (Function.update x t bit) := by
    intro j
    have hne : workWire q j ≠ t := by
      intro he
      have hv := congrArg Fin.val he
      change q+j.val = t.val at hv
      omega
    rw [Function.update_of_ne hne]
    exact hx j
  intro y hy
  have hf := ket_clean q (Function.update x t false) (hb false) y hy
  have ht' := ket_clean q (Function.update x t true) (hb true) y hy
  simp only [multiWireState, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf, ht',
    mul_zero, add_zero]

/-- The existing basis expansion supplies linear extension; no decomposition
or state preparation law is supplied by the caller. -/
theorem preserves_of_basis (q : ℕ) (gs : List (ReflectionGate (physicalWidth q)))
    (hgs : ∀ x, CleanLabel q x →
      CleanSupport q (Run 1 (reflectionCompile gs) (Qatlib.Foundations.PureStateMath.Ket x)))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth q))) (hψ : CleanSupport q ψ) :
    CleanSupport q (Run 1 (reflectionCompile gs) ψ) := by
  intro y hy
  rw [state_ket_expansion ψ, run_reflectionCompile_sum]
  simp only [run_reflectionCompile_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : CleanLabel q x
  · rw [hgs x hx y hy, mul_zero]
  · rw [hψ x hx, zero_mul]

theorem node_preserves (weights : List ℕ) (q : ℕ) (v : PrefixDescriptor)
    (hv : v ∈ positiveDescriptors weights q) (b : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth q))) (hψ : CleanSupport q ψ) :
    CleanSupport q (Run 1 (reflectionCompile ((nodeInstructions q v b).map interpret)) ψ) := by
  apply preserves_of_basis q _ ?_ ψ hψ
  intro x hx
  have hd := (positiveDescriptors_spec weights q v hv).1
  simp only [nodeInstructions, dif_pos hd]
  by_cases hz : v.depth = 0
  · simp only [if_pos hz, interpret_finiteRootInstructions]
    have h := rootSteps_action (targetWire q v.depth hd) v.leftMass v.totalMass b x
      (Qatlib.Foundations.PureStateMath.Ket (x (targetWire q v.depth hd)))
    simp only [multiWireState_ket] at h
    rw [h]
    exact fiber_clean q _ (targetWire_lt_outputWidth q v.depth hd) x hx _
  · simp only [if_neg hz, interpret_prefixInstructions]
    have hc : ∀ w ∈ works q, x w = false := by
      intro w hw
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
      exact hx j
    rw [prefixSteps_ket _ _ _ _ (address_frame q v.depth hd)
      (controls_nonempty q v.depth hd (by omega)) v.leftMass v.totalMass b x hc]
    exact fiber_clean q _ (targetWire_lt_outputWidth q v.depth hd) x hx _

private theorem nodes_preserve (weights : List ℕ) (q b : ℕ) (vs : List PrefixDescriptor)
    (hvs : ∀ v ∈ vs, v ∈ positiveDescriptors weights q)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth q))) (hψ : CleanSupport q ψ) :
    CleanSupport q (Run 1 (reflectionCompile
      (vs.flatMap (fun v => (nodeInstructions q v b).map interpret))) ψ) := by
  induction vs generalizing ψ with
  | nil => simpa [List.flatMap_nil, reflectionCompile, run_nil] using hψ
  | cons v vs ih =>
    simp only [List.flatMap_cons, reflectionCompile_append, run_append]
    exact ih (fun w hw => hvs w (by simp [hw])) _
      (node_preserves weights q v (hvs v (by simp)) b ψ hψ)

/-- Exact clean work for the actual interpreted finite word, including coherent
inputs entangled among output prefixes. It has no positive-total premise. -/
theorem produce_preserves (weights : List ℕ) (b : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth (width weights)))) (hψ : CleanSupport (width weights) ψ) :
    CleanSupport (width weights)
      (Run 1 (reflectionCompile ((produceInstructions weights b).map interpret)) ψ) := by
  rw [interpreted_produce]
  exact nodes_preserve weights (width weights) b _ (fun _ hv => hv) ψ hψ

theorem produce_zero_clean (weights : List ℕ) (b : ℕ) :
    CleanSupport (width weights)
      (Run 1 (reflectionCompile ((produceInstructions weights b).map interpret))
        (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))) :=
  produce_preserves weights b _ (ket_clean _ _ (by intro j; rfl))

end QuantumAlgorithmResearch.DenseHistory.TaylorCleanSupport
