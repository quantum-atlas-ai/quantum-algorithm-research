import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeTensorSupport
import Mathlib.Tactic
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection

/-! A genuine tensor-local commutator consumer: incident source norms, rather
than the desired commutator budget, are the input. Every finite source index
is retained, including repeated matrices and zero terms. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open TriangleSpectralBound MatchingAugmentedSDP

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

omit [Fintype ι] in
/-- Pointwise domination charges every touching source to an actual occupied site. -/
theorem commutator_norm_le_touching_sum
    (H : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ) (support : ι → Finset V)
    (hH : ∀ i, TensorSupported (support i) (H i))
    {S : Finset V} {P : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hP : TensorSupported S P) (i : ι) :
    ‖H i * P - P * H i‖ ≤
      2*‖P‖*(∑ v ∈ S, if v ∈ support i then ‖H i‖ else 0) := by
  by_cases hd : Disjoint (support i) S
  · have hc := tensorSupported_commute_of_disjoint hd (hH i) hP
    change H i * P = P * H i at hc
    rw [hc, sub_self, norm_zero]
    positivity
  · have ht : ∃ v ∈ S, v ∈ support i := by
      by_contra h
      apply hd
      apply Finset.disjoint_left.mpr
      intro v hv hvS
      exact h ⟨v, hvS, hv⟩
    obtain ⟨v, hvS, hv⟩ := ht
    have hs : ‖H i‖ ≤ ∑ w ∈ S, if w ∈ support i then ‖H i‖ else 0 := by
      calc
        _ = (if v ∈ support i then ‖H i‖ else 0) := by rw [if_pos hv]
        _ ≤ _ := Finset.single_le_sum (s := S)
          (f := fun w => if w ∈ support i then ‖H i‖ else (0 : ℝ))
          (fun w _ => by split_ifs <;> positivity) hvS
    calc
      _ ≤ ‖H i * P‖ + ‖P * H i‖ := norm_sub_le _ _
      _ ≤ ‖H i‖*‖P‖ + ‖P‖*‖H i‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2*‖P‖*‖H i‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- The actual one-step locality bound with all source positions still charged. -/
theorem tensor_local_commutator_sum
    (H : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ) (support : ι → Finset V)
    (hH : ∀ i, TensorSupported (support i) (H i))
    (localStrength : ℝ) (hlocalStrength : ∀ v, (∑ i, if v ∈ support i then ‖H i‖ else 0) ≤ localStrength)
    {S : Finset V} {P : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hP : TensorSupported S P) :
    (∑ i, ‖H i * P - P * H i‖) ≤ 2*(S.card : ℝ)*localStrength*‖P‖ := by
  calc
    _ ≤ ∑ i, 2*‖P‖*(∑ v ∈ S, if v ∈ support i then ‖H i‖ else 0) :=
      Finset.sum_le_sum (fun i _ => commutator_norm_le_touching_sum H support hH hP i)
    _ = 2*‖P‖*(∑ v ∈ S, ∑ i, if v ∈ support i then ‖H i‖ else 0) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2*‖P‖*(∑ _v ∈ S, localStrength) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun v _ => hlocalStrength v)) (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Arbitrary embedded two-qubit sources consume the bound, not only simple tensors. -/
theorem pair_source_commutator_sum
    (src dst : ι → V) (hne : ∀ i, src i ≠ dst i)
    (A : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (localStrength : ℝ)
    (hlocalStrength : ∀ v, (∑ i, if v ∈ ({src i, dst i} : Finset V) then
      ‖embedTwoQubit (src i) (dst i) (A i)‖ else 0) ≤ localStrength)
    {S : Finset V} {P : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hP : TensorSupported S P) :
    (∑ i, ‖embedTwoQubit (src i) (dst i) (A i) * P -
      P * embedTwoQubit (src i) (dst i) (A i)‖) ≤ 2*(S.card : ℝ)*localStrength*‖P‖ :=
  tensor_local_commutator_sum _ (fun i => {src i, dst i})
    (fun i => tensorSupported_embedTwoQubit _ _ (hne i) _) localStrength hlocalStrength hP

#print axioms commutator_norm_le_touching_sum
#print axioms tensor_local_commutator_sum
#print axioms pair_source_commutator_sum
end TrotterLongRangeResearch
