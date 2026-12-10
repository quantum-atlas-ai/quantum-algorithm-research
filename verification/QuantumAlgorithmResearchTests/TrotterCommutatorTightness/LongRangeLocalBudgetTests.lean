import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLocalBudget
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection

/-! Literal physical consumers: arbitrary pair matrices, one-point observables,
nonzero scalar identity support, distinct remote slots and repeated indices. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeTests
open TrotterLongRangeResearch
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open TriangleSpectralBound MatchingAugmentedSDP
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {V ι : Type*} [Fintype V] [DecidableEq V]

/-- No support or commutator-budget premise is supplied for the actual observable. -/
theorem actual_pair_family_onsite_observable [Fintype ι]
    (src dst : ι → V) (hne : ∀ i, src i ≠ dst i)
    (A : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (localStrength : ℝ)
    (hinc : ∀ v, (∑ i, if v ∈ ({src i, dst i} : Finset V) then
      ‖embedTwoQubit (src i) (dst i) (A i)‖ else 0) ≤ localStrength)
    (w : V) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ i, ‖embedTwoQubit (src i) (dst i) (A i) * embedOneQubit w B -
      embedOneQubit w B * embedTwoQubit (src i) (dst i) (A i)‖) ≤
      2*localStrength*‖embedOneQubit w B‖ := by
  simpa only [Finset.card_singleton, Nat.cast_one, mul_one] using!
    pair_source_commutator_sum src dst hne A localStrength hinc
      (tensorSupported_embedOneQubit (S := {w}) w (by simp) B)

/-- Remote actual pair and onsite matrices commute, including entangled pair matrices. -/
theorem actual_disjoint_pair_onsite_zero (u v w : V) (huv : u ≠ v)
    (hwu : w ≠ u) (hwv : w ≠ v)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedTwoQubit u v A * embedOneQubit w B -
      embedOneQubit w B * embedTwoQubit u v A = 0 := by
  have hd : Disjoint ({u,v} : Finset V) {w} := by
    simp [Finset.disjoint_singleton_right, hwu, hwv]
  have hc := tensorSupported_commute_of_disjoint hd
    (tensorSupported_embedTwoQubit u v huv A)
    (tensorSupported_embedOneQubit (S := {w}) w (by simp) B)
  change embedTwoQubit u v A * embedOneQubit w B =
    embedOneQubit w B * embedTwoQubit u v A at hc
  exact sub_eq_zero.mpr hc

/-- Empty tensor support preserves the whole scalar identity, including phase. -/
theorem scalar_identity_empty_support (c : ℂ) :
    TensorSupported (∅ : Finset V) (c • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)) := by
  change c • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) ∈ localAlgebra ∅
  simpa only [Algebra.algebraMap_eq_smul_one] using! (localAlgebra (∅ : Finset V)).algebraMap_mem c

/-- An empty family consumes the same norm theorem without nonempty-index assumptions. -/
theorem empty_source_family {S : Finset V}
    {P : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hP : TensorSupported S P) :
    (∑ _i : Empty, ‖(0 : Matrix (V → Fin 2) (V → Fin 2) ℂ)*P-P*0‖) ≤ 0 := by
  have hH : ∀ i : Empty, TensorSupported (∅ : Finset V)
      (0 : Matrix (V → Fin 2) (V → Fin 2) ℂ) := fun i => nomatch i
  have hb := tensor_local_commutator_sum (fun _i : Empty =>
    (0 : Matrix (V → Fin 2) (V → Fin 2) ℂ)) (fun _ => (∅ : Finset V)) hH 0
    (by intro v; simp) hP
  exact hb.trans_eq (by ring)

/-- Two distinct source positions stay charged even if the matrices are identical. -/
theorem duplicate_pair_sources (u v w : V) (huv : u ≠ v)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ _i : Bool, ‖embedTwoQubit u v A * embedOneQubit w B -
      embedOneQubit w B * embedTwoQubit u v A‖) ≤
      4*‖embedTwoQubit u v A‖*‖embedOneQubit w B‖ := by
  have hi : ∀ x, (∑ _i : Bool, if x ∈ ({u,v} : Finset V) then
      ‖embedTwoQubit u v A‖ else 0) ≤ 2*‖embedTwoQubit u v A‖ := by
    intro x
    by_cases hx : x ∈ ({u,v} : Finset V)
    · simp [hx]
    · simp [hx]
  have hb := actual_pair_family_onsite_observable (fun _i : Bool => u)
    (fun _ => v) (fun _ => huv) (fun _ => A) (2*‖embedTwoQubit u v A‖) hi w B
  convert hb using 1
  ring

#print axioms actual_pair_family_onsite_observable
#print axioms actual_disjoint_pair_onsite_zero
#print axioms scalar_identity_empty_support
#print axioms empty_source_family
#print axioms duplicate_pair_sources
end TrotterLongRangeTests
