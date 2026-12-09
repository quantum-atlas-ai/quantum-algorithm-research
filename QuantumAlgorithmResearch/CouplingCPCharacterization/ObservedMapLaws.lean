import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSourceCore
import QuantumAlgorithmResearch.CouplingCPCharacterization.PrefixApproximation
import Qatlib.Concepts.ReferenceError.DensityToRaw.FiniteReferenceDensityError
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Algebraic map laws of the actual observed leaves

These local bridges retain all measurement fibers and every raw complex input.
No source-equivalence or final error certificate is an argument.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators


/-- The map determined by all syntax-enumerated leaves of a finite observed tree. -/
noncomputable def leafMap {D : ℕ} (p : ObservedCircuit (Fin D)) :
    Operator D →ₗ[ℂ] Operator D :=
  krausMap (fun i : Fin (observedLeafCount p) => (observedLeaf 1 p i).operator)

/-- Syntax-fixed indices and the actual leaf list have the same full map. -/
theorem leafMap_eq_list {D : ℕ} (p : ObservedCircuit (Fin D)) (A : Operator D) :
    leafMap p A = ((observedKrausLeaves 1 p).map
      (fun leaf => leaf.operator * A * leaf.operator.conjTranspose)).sum := by
  simp only [leafMap, krausMap, LinearMap.sum_apply, conjBranch_apply]
  rw [← List.sum_ofFn]
  change (List.ofFn (fun i => (fun leaf : ObservedKrausLeaf D =>
    leaf.operator * A * leaf.operator.conjTranspose) (observedLeaf 1 p i))).sum = _
  rw [List.ofFn_comp' (observedLeaf 1 p)
    (fun leaf : ObservedKrausLeaf D => leaf.operator * A * leaf.operator.conjTranspose),
    observedLeaf_ofFn]

/-- A generated gate composes its true conjugation before the unchanged subtree. -/
theorem leafMap_gate {D : ℕ} (U : Operator D) (p : ObservedCircuit (Fin D))
    (A : Operator D) :
    leafMap (.step (.gate U) p) A = leafMap p (U * A * U.conjTranspose) := by
  rw [leafMap_eq_list, leafMap_eq_list]
  simp only [observedKrausLeaves, List.map_map, Function.comp_def,
    Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The measured fiber is a single projector, not fine measurement followed by coarsening. -/
theorem leafMap_measure {D n : ℕ} (label : Fin D → Fin n)
    (next : Fin n → ObservedCircuit (Fin D)) (A : Operator D) :
    leafMap (.measure n label next) A = ∑ o : Fin n,
      let P := Projector (Finset.univ.filter (fun i => label i = o))
      leafMap (next o) (P * A * P.conjTranspose) := by
  rw [leafMap_eq_list]
  simp only [observedKrausLeaves, List.map_flatten, List.sum_flatten,
    List.map_ofFn, List.map_map, Function.comp_def, List.sum_ofFn,
    Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro o _
  simpa only [Matrix.mul_assoc] using (leafMap_eq_list (next o)
    (Projector (Finset.univ.filter (fun i => label i = o)) * A *
      (Projector (Finset.univ.filter (fun i => label i = o))).conjTranspose)).symm

/-- Well-formed actual programs supply CPTP, rather than taking a channel as a field. -/
noncomputable def leafChannel {D : ℕ} (p : ObservedCircuit (Fin D))
    (hp : observedWellFormed p) : QuantumChannel D D :=
  (observedInstrument 1 (by simp) p hp).forget

@[simp] theorem leafChannel_map {D : ℕ} (p : ObservedCircuit (Fin D))
    (hp : observedWellFormed p) : (leafChannel p hp).map = leafMap p := rfl

/-- A conservative bound for arbitrary complex inputs, from the genuine density theorem. -/
theorem channel_reference_raw_le_two {D E : ℕ} (T : QuantumChannel D E)
    (r : ℕ) (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    Matrix.traceNorm (tensorLeft T.map X) ≤ 2 * Matrix.traceNorm X := by
  have h := finite_reference_density_error_to_raw D E T.map 1 (by norm_num) ?_ r X
  · simpa using h
  · intro s ρ hρ htr
    have hp := tensorLeft_posSemidef T.completelyPositive hρ
    have ht := tensorLeft_trace_map T.map T.tracePreserving ρ
    have he : (Matrix.traceNorm (tensorLeft T.map ρ) : ℂ) = 1 :=
      hp.traceNorm_eq_trace.trans (ht.trans htr)
    have hn : Matrix.traceNorm (tensorLeft T.map ρ) = 1 := by exact_mod_cast he
    simp [hn]

@[simp] theorem leafMap_halt {D : ℕ} (b : Bool) (A : Operator D) :
    leafMap (.halt b) A = A := by
  rw [leafMap_eq_list]
  simp [observedKrausLeaves]

open FixedWord

/-- The physical program map is exactly the relabelled leaf map. -/
theorem programMap_eq_leafMap (p : ObservedCircuit (Reg 11)) :
    programMap p = leafMap (relabelObserved (bitVecEquiv 11) p) := rfl

/-- True conjugation of an actual physical gate before its continuation. -/
theorem programMap_gate (U : Matrix (Reg 11) (Reg 11) ℂ)
    (p : ObservedCircuit (Reg 11)) (A : Operator 2048) :
    programMap (.step (.gate U) p) A = programMap p
      (relabelGate (bitVecEquiv 11) U * A *
        (relabelGate (bitVecEquiv 11) U).conjTranspose) :=
  leafMap_gate _ _ _

/-- Physical coarse measurement retains configuration coherence within each fiber. -/
theorem programMap_measure (n : ℕ) (label : Reg 11 → Fin n)
    (next : Fin n → ObservedCircuit (Reg 11)) (A : Operator 2048) :
    programMap (.measure n label next) A = ∑ o : Fin n,
      let P := Projector (Finset.univ.filter
        (fun i : Fin 2048 => label ((bitVecEquiv 11).symm i) = o))
      programMap (next o) (P * A * P.conjTranspose) :=
  leafMap_measure _ _ _

/-- An actual emitted word contributes its full product, not one assumed macro gate. -/
theorem programMap_prependWord (word : List FiniteGateCode)
    (p : ObservedCircuit (Reg 11)) (A : Operator 2048) :
    programMap (prependWord word p) A = programMap p
      (relabelGate (bitVecEquiv 11) (finiteCodeWordMatrix 11 word) * A *
        (relabelGate (bitVecEquiv 11) (finiteCodeWordMatrix 11 word)).conjTranspose) := by
  induction word generalizing A with
  | nil =>
    simp [prependWord,finiteCodeWordMatrix,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]
  | cons g word ih =>
    change programMap (.step (.gate (finiteCodeMatrix 11 g)) (prependWord word p)) A = _
    rw [programMap_gate,ih,finite_phase_word_cons,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Removing a unitary prefix cannot invalidate the unchanged observed suffix. -/
theorem prependWord_wellFormed_tail (word : List FiniteGateCode)
    (p : ObservedCircuit (Reg 11))
    (h : observedWellFormed (prependWord word p)) : observedWellFormed p := by
  induction word with
  | nil => exact h
  | cons g word ih => exact ih h.2

/-- The actual two environment measurements and conditional X resets are well formed. -/
theorem eraseEnvironment_wellFormed : observedWellFormed eraseEnvironment := by
  have h := contextual_program_wellFormed (0 : Fin 2)
  exact prependWord_wellFormed_tail _ _ h

/-- The source file's blockwise reference notation is the existing linear-map amplification. -/
theorem withReference_eq_tensorLeft {D E : ℕ} (T : Operator D →ₗ[ℂ] Operator E)
    (r : ℕ) (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    withReference T r X = tensorLeft T X := rfl

end QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource
