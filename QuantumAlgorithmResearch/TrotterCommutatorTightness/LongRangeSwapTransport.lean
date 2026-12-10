import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeEmbeddingNorm

/-! Exact physical SWAP transport of arbitrary ordered two-qubit matrices.
Route lists are chronological: their matrix product has the last instruction
on the left. No scalar phase is discarded, and spectators are arbitrary. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem perm_inv_apply (π : Equiv.Perm V) (i : V) : π⁻¹ (π i) = i := by
  change (π⁻¹ * π) i = i
  rw [inv_mul_cancel]
  rfl

omit [Fintype V] [DecidableEq V] in
private theorem perm_apply_inv (π : Equiv.Perm V) (i : V) : π (π⁻¹ i) = i := by
  change (π * π⁻¹) i = i
  rw [mul_inv_cancel]
  rfl

private theorem perm_left_apply (π : Equiv.Perm V)
    (M : Matrix (V → Fin 2) (V → Fin 2) ℂ) (x y : V → Fin 2) :
    (qubitPermMatrix π * M) x y = M (x ∘ π) y := by
  simp only [Matrix.mul_apply, qubitPermMatrix, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem perm_inverse_right_apply (π : Equiv.Perm V)
    (M : Matrix (V → Fin 2) (V → Fin 2) ℂ) (x y : V → Fin 2) :
    (M * qubitPermMatrix π⁻¹) x y = M x (y ∘ π) := by
  have he (z : V → Fin 2) : z ∘ (π⁻¹ : Equiv.Perm V) = y ↔ z = y ∘ π := by
    constructor
    · intro h
      funext i
      have hi := congrFun h (π i)
      simpa only [Function.comp_apply, perm_inv_apply] using hi
    · intro h
      subst z
      funext i
      simp only [Function.comp_apply, perm_apply_inv]
  simp only [Matrix.mul_apply, qubitPermMatrix, he, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- With Pπ(x,y)=1 iff x∘π=y, original wire u is transported to πu. -/
theorem qubitPermutation_pair_transport (π : Equiv.Perm V) (u v : V)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    qubitPermMatrix π * embedTwoQubit u v A * qubitPermMatrix π⁻¹ =
      embedTwoQubit (π u) (π v) A := by
  ext x y
  rw [perm_inverse_right_apply, perm_left_apply]
  have he :
      (∀ w : V, w ≠ u → w ≠ v → x (π w) = y (π w)) ↔
      (∀ w : V, w ≠ π u → w ≠ π v → x w = y w) := by
    constructor
    · intro h w hwu hwv
      have hu : π⁻¹ w ≠ u := by
        intro hi
        apply hwu
        simpa only [perm_apply_inv] using congrArg π hi
      have hv : π⁻¹ w ≠ v := by
        intro hi
        apply hwv
        simpa only [perm_apply_inv] using congrArg π hi
      simpa only [perm_apply_inv] using h (π⁻¹ w) hu hv
    · intro h w hwu hwv
      exact h (π w) (fun hi => hwu (π.injective hi)) (fun hi => hwv (π.injective hi))
  simp only [embedTwoQubit, Function.comp_apply, he]

def physicalSwap (u v : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  qubitPermMatrix (Equiv.swap u v)

theorem physicalSwap_eq_embed (u v : V) (huv : u ≠ v) :
    physicalSwap u v = embedTwoQubit u v twoQubitSwap :=
  (embedTwoQubit_twoQubitSwap u v huv).symm

theorem physicalSwap_inverse (u v : V) : physicalSwap u v * physicalSwap u v = 1 :=
  qubitPermMatrix_swap_sq u v

theorem physicalSwap_unitary (u v : V) :
    physicalSwap u v ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  change qubitPermMatrix (Equiv.swap u v) * (qubitPermMatrix (Equiv.swap u v))ᴴ = 1
  rw [(qubitPermMatrix_swap_isHermitian u v).eq]
  exact physicalSwap_inverse u v

/-- The listed transpositions are applied from the head to the tail. -/
def swapRoutePermutation : List (V × V) → Equiv.Perm V
  | [] => 1
  | e :: es => swapRoutePermutation es * Equiv.swap e.1 e.2

def swapRouteMatrix : List (V × V) → Matrix (V → Fin 2) (V → Fin 2) ℂ
  | [] => 1
  | e :: es => swapRouteMatrix es * physicalSwap e.1 e.2

theorem swapRouteMatrix_eq_chronological_word (es : List (V × V)) :
    swapRouteMatrix es = (es.reverse.map (fun e => physicalSwap e.1 e.2)).prod := by
  induction es with
  | nil => simp [swapRouteMatrix]
  | cons e es ih =>
    simp only [swapRouteMatrix, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih]

theorem swapRouteMatrix_eq_permutation (es : List (V × V)) :
    swapRouteMatrix es = qubitPermMatrix (swapRoutePermutation es) := by
  induction es with
  | nil => exact qubitPermMatrix_one.symm
  | cons e es ih =>
    rw [swapRouteMatrix, ih, physicalSwap, qubitPermMatrix_mul]
    rfl

omit [Fintype V] in
private theorem swapRoutePermutation_append (xs ys : List (V × V)) :
    swapRoutePermutation (xs ++ ys) = swapRoutePermutation ys * swapRoutePermutation xs := by
  induction xs with
  | nil => simp [swapRoutePermutation]
  | cons e xs ih =>
    simp only [List.cons_append, swapRoutePermutation, ih, mul_assoc]

omit [Fintype V] in
private theorem swapRoutePermutation_reverse (es : List (V × V)) :
    swapRoutePermutation es.reverse = (swapRoutePermutation es)⁻¹ := by
  induction es with
  | nil => simp [swapRoutePermutation]
  | cons e es ih =>
    rw [List.reverse_cons, swapRoutePermutation_append, ih]
    simp only [swapRoutePermutation, one_mul, _root_.mul_inv_rev, Equiv.swap_inv]

theorem swapRouteMatrix_unitary (es : List (V × V)) :
    swapRouteMatrix es ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  induction es with
  | nil => exact Submonoid.one_mem _
  | cons e es ih => exact mul_mem ih (physicalSwap_unitary e.1 e.2)

theorem swapRoute_roundtrip (es : List (V × V)) :
    swapRouteMatrix es.reverse * swapRouteMatrix es = 1 ∧
      swapRouteMatrix es * swapRouteMatrix es.reverse = 1 := by
  simp only [swapRouteMatrix_eq_permutation, swapRoutePermutation_reverse,
    qubitPermMatrix_mul, inv_mul_cancel, mul_inv_cancel, qubitPermMatrix_one, and_self]

/-- Execute the physical swaps, apply the ordered moved gate, and undo the
same swaps in reverse chronology. The result is the original full matrix. -/
theorem swapRoute_pair_gate (es : List (V × V)) (u v : V)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    swapRouteMatrix es.reverse *
      embedTwoQubit (swapRoutePermutation es u) (swapRoutePermutation es v) A *
      swapRouteMatrix es = embedTwoQubit u v A := by
  rw [swapRouteMatrix_eq_permutation, swapRouteMatrix_eq_permutation,
    swapRoutePermutation_reverse]
  have h := qubitPermutation_pair_transport (swapRoutePermutation es)⁻¹
    (swapRoutePermutation es u) (swapRoutePermutation es v) A
  simpa only [inv_inv, perm_inv_apply] using h

/-- Approximate local matrices retain exactly their full operator error after
the physical route and restoration, with no phase quotient. -/
theorem swapRoute_pair_gate_error (es : List (V × V)) (u v : V) (huv : u ≠ v)
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ‖swapRouteMatrix es.reverse *
      embedTwoQubit (swapRoutePermutation es u) (swapRoutePermutation es v) A *
      swapRouteMatrix es - embedTwoQubit u v B‖ = ‖A-B‖ := by
  rw [swapRoute_pair_gate]
  exact embedTwoQubit_norm_error u v huv A B

#print axioms qubitPermutation_pair_transport
#print axioms physicalSwap
#print axioms physicalSwap_eq_embed
#print axioms physicalSwap_inverse
#print axioms physicalSwap_unitary
#print axioms swapRoutePermutation
#print axioms swapRouteMatrix
#print axioms swapRouteMatrix_eq_chronological_word
#print axioms swapRouteMatrix_eq_permutation
#print axioms swapRouteMatrix_unitary
#print axioms swapRoute_roundtrip
#print axioms swapRoute_pair_gate
#print axioms swapRoute_pair_gate_error
end TrotterLongRangeResearch
