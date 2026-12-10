import QuantumAlgorithmResearch.DenseHistory.PaidKnownHadamard
import QuantumAlgorithmResearch.MultivarQsp.EncodingCore.PairedPrepareConsumers
import Qatlib.Concepts.SpectralReadout.PhaseReadout.BornPerturbation
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit
open QuantumAlgorithmResearch.MultivarQsp.EncodingCore
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Physical computational readout of the same paid Hadamard word. The event is
the value of physical wire zero in the actual N+2-wire output. Its transport
through the actual cleanFrame and readEquiv is proved below, including the
sum over the appended AND scratch and every old register coordinate.

The paid old preparation word P acts on an explicitly given computational
seed beta. The special seed ZeroStr needs no preparation from a different
basis state. For general beta, this module does not construct beta from an
all-zero input or price that conversion. P's production is also not free.
No old-work restoration, arbitrary density-state preparation, additional
environment tensor extension, fixed-alphabet compilation, or AE is claimed.

Write delta = 4*rotationCount(C)/2^b. Frozen's normalized Born perturbation
bound gives probability error at most 2*delta. Applying it to both outcomes
gives signed mean error at most 4*delta. We do not claim the sharper signed
observable constant without its corresponding proof. The executed word and
its literal inverse retain the paid LP+31*LC+2 gate upper bound and zero
remaining oracle queries.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidKnownReadout

open Matrix Qatlib TaylorFiniteInstructions
open FiniteKnownControlWord
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The actual physical outer-wire event, with all other bits unmeasured. -/
noncomputable def outerEvent (N : ℕ) (c : Bool) : Finset (Reg (N+2)) :=
  Finset.univ.filter (fun z => z (outer N)=c)

noncomputable def prefixEvent (N : ℕ) (c : Bool) : Finset (Reg (N+1)) :=
  Finset.univ.filter (fun z => z 0=c)

noncomputable def pairEvent (N : ℕ) (c : Bool) : Finset (Bool × Reg N) :=
  Finset.univ.filter (fun z => z.1=c)

/-- The selector is pulled back through the actual appended-scratch reader. -/
private theorem outerEvent_eq_map (N : ℕ) (c : Bool) :
    ((prefixEvent N c) ×ˢ (Finset.univ : Finset (Reg 1))).map
        (regAppendEquiv (N+1) 1).symm.toEmbedding = outerEvent N c := by
  ext z
  simp only [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_product,
    prefixEvent, outerEvent, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
  rfl

private theorem prefixEvent_eq_map (N : ℕ) (c : Bool) :
    (pairEvent N c).map (FinitePauliControlPrefix.readEquiv N).symm.toEmbedding =
      prefixEvent N c := by
  ext z
  simp only [Finset.mem_map_equiv, Equiv.symm_symm, pairEvent, prefixEvent,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Appending the one actual clean AND scratch preserves the outer measurement;
the entire old prefix is retained. This is not a supplied readout law. -/
theorem cleanFrame_probability (N : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (N+1))) (c : Bool) :
    Qatlib.Foundations.PureStateMath.MeasureProb (cleanFrame N *ᵥ ψ) (outerEvent N c) =
      Qatlib.Foundations.PureStateMath.MeasureProb ψ (prefixEvent N c) := by
  change Qatlib.Foundations.PureStateMath.MeasureProb (TaylorQueryPrefixLift.cleanFrame (N+1) 1 *ᵥ ψ)
    (outerEvent N c) = _
  rw [TaylorQueryPrefixLift.cleanFrame_mulVec]
  change Qatlib.Foundations.PureStateMath.MeasureProb
      (relabelState (regAppendEquiv (N+1) 1).symm
        (TensorState ψ (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 1)))) (outerEvent N c) = _
  rw [← outerEvent_eq_map, measureProb_relabelState,
    measureProb_tensorState_left (normalized_ket (ZeroStr 1))]

/-- Physical wire-zero measurement is exactly the Frozen pair selector after
the same actual J and reader used by PaidKnownHadamard. No factor of dimension
or normalization premise on ψ occurs in this transport. -/
theorem readerFrame_probability (N : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Reg N)) (c : Bool) :
    Qatlib.Foundations.PureStateMath.MeasureProb
      (cleanFrame N *ᵥ relabelState (FinitePauliControlPrefix.readEquiv N).symm ψ)
      (outerEvent N c) = Qatlib.Foundations.PureStateMath.MeasureProb ψ (pairEvent N c) := by
  rw [cleanFrame_probability, ← prefixEvent_eq_map, measureProb_relabelState]

private theorem readerFrame_normalized (N : ℕ) {ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Reg N)}
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    Qatlib.Foundations.PureStateMath.Normalized
      (cleanFrame N *ᵥ relabelState (FinitePauliControlPrefix.readEquiv N).symm ψ) := by
  apply (normalized_iff_norm_toEuclidean_fromVec _).mpr
  rw [isometry_mulVec_norm (cleanFrame_isometry N)]
  exact (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_relabelState _ hψ)

/-- This is the actual Run of the unchanged paid finite word. -/
noncomputable def output {N : ℕ} (P C : List (Instruction N)) (β : Reg N) (b : ℕ) :
    Qatlib.Foundations.PureStateMath.QState (Reg (N+2)) :=
  Run 1 (reflectionCompile ((PaidKnownHadamard.instructions P C b).map interpret))
    (PaidKnownHadamard.input β)

noncomputable def probability {N : ℕ} (P C : List (Instruction N)) (β : Reg N)
    (b : ℕ) (c : Bool) : ℝ :=
  Qatlib.Foundations.PureStateMath.MeasureProb (output P C β b) (outerEvent N c)

noncomputable def mean {N : ℕ} (P C : List (Instruction N)) (β : Reg N) (b : ℕ) : ℝ :=
  probability P C β b false - probability P C β b true

noncomputable def idealProbability {N : ℕ} (P C : List (Instruction N))
    (β : Reg N) (c : Bool) : ℝ :=
  Qatlib.Foundations.PureStateMath.MeasureProb (PaidKnownHadamard.idealOutput P C β) (outerEvent N c)

noncomputable def targetMean {N : ℕ} (P C : List (Instruction N)) (β : Reg N) : ℝ :=
  (Qatlib.Foundations.PureStateMath.Inner (PaidKnownHadamard.preparedState P β) (matrix C *ᵥ PaidKnownHadamard.preparedState P β)).re

noncomputable def controllerError {N : ℕ} (C : List (Instruction N)) (b : ℕ) : ℝ :=
  4*(FiniteKnownControlWhole.rotationCount C : ℝ)/(2:ℝ)^b

theorem input_normalized {N : ℕ} (β : Reg N) : Qatlib.Foundations.PureStateMath.Normalized (PaidKnownHadamard.input β) := by
  exact readerFrame_normalized N (normalized_tensorState (normalized_ket false)
    (normalized_ket β))

/-- Both the paid P input and actual executed finite program certify normalization. -/
theorem output_normalized {N : ℕ} (P C : List (Instruction N)) (β : Reg N) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) : Qatlib.Foundations.PureStateMath.Normalized (output P C β b) := by
  rw [output, run_reflectionCompile]
  exact normalized_applyGate (PaidKnownHadamard.unitary P C b hP) (input_normalized β)

theorem idealOutput_normalized {N : ℕ} (P C : List (Instruction N)) (β : Reg N)
    (hP : reflectionLegal (P.map interpret)) (hC : reflectionLegal (C.map interpret)) :
    Qatlib.Foundations.PureStateMath.Normalized (PaidKnownHadamard.idealOutput P C β) := by
  have hpaired := paired_gram_actual_complex_readout (matrix C) (PaidKnownHadamard.preparedState P β)
    (reflectionProgramMatrix_unitary _ hC) (PaidKnownHadamard.preparedState_normalized P β hP)
  apply readerFrame_normalized N
  exact ((hpaired.1 false).1).normalized_run (Submonoid.one_mem _)
    (normalized_tensorState (normalized_ket false) (PaidKnownHadamard.preparedState_normalized P β hP))

/-- The ideal comparison uses the state actually produced by the paid P. -/
theorem ideal_real_mean {N : ℕ} (P C : List (Instruction N)) (β : Reg N)
    (hP : reflectionLegal (P.map interpret)) (hC : reflectionLegal (C.map interpret)) :
    idealProbability P C β false - idealProbability P C β true = targetMean P C β := by
  have h := (paired_gram_actual_complex_readout (matrix C) (PaidKnownHadamard.preparedState P β)
    (reflectionProgramMatrix_unitary _ hC) (PaidKnownHadamard.preparedState_normalized P β hP)).2 false
  unfold idealProbability PaidKnownHadamard.idealOutput
  rw [readerFrame_probability, readerFrame_probability]
  simpa only [pairEvent, targetMean, Bool.false_eq_true, if_false] using h

private theorem binary_probability_sum {I : Type*} [Fintype I] [DecidableEq I]
    (ψ : Qatlib.Foundations.PureStateMath.QState I) (f : I → Bool) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    Qatlib.Foundations.PureStateMath.MeasureProb ψ (Finset.univ.filter (fun z => f z=false)) +
      Qatlib.Foundations.PureStateMath.MeasureProb ψ (Finset.univ.filter (fun z => f z=true)) = 1 := by
  calc
    _ = ∑ z, BornProb ψ z := by
      simp only [Qatlib.Foundations.PureStateMath.MeasureProb, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      cases hf : f z <;> simp
    _ = 1 := bornProb_sum_eq_one hψ

theorem probability_sum {N : ℕ} (P C : List (Instruction N)) (β : Reg N) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) :
    probability P C β b false + probability P C β b true = 1 := by
  simpa only [probability, outerEvent] using
    binary_probability_sum (output P C β b) (fun z : Reg (N+2) => z (outer N))
      (output_normalized P C β b hP)

/-- The affine identity holds for the physical probabilities themselves. -/
theorem pfalse_eq {N : ℕ} (P C : List (Instruction N)) (β : Reg N) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) :
    probability P C β b false = (1+mean P C β b)/2 := by
  have h := probability_sum P C β b hP
  unfold mean
  linarith

theorem ideal_pfalse_eq {N : ℕ} (P C : List (Instruction N)) (β : Reg N)
    (hP : reflectionLegal (P.map interpret)) (hC : reflectionLegal (C.map interpret)) :
    idealProbability P C β false = (1+targetMean P C β)/2 := by
  have hs : idealProbability P C β false + idealProbability P C β true = 1 :=
    by simpa only [idealProbability, outerEvent] using
      binary_probability_sum (PaidKnownHadamard.idealOutput P C β)
        (fun z : Reg (N+2) => z (outer N)) (idealOutput_normalized P C β hP hC)
  have hm := ideal_real_mean P C β hP hC
  linarith

/-- Every actual physical binary-event probability differs by at most 2δ. -/
theorem probability_error {N : ℕ} (P C : List (Instruction N)) (β : Reg N) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) (hC : reflectionLegal (C.map interpret))
    (c : Bool) :
    |probability P C β b c - idealProbability P C β c| ≤ 2*controllerError C b := by
  have he : ‖toEuclidean_fromVec (output P C β b-PaidKnownHadamard.idealOutput P C β)‖ ≤
      controllerError C b := PaidKnownHadamard.paid_output_error P C β b hP hC
  exact (measureProb_sub_le_two_mul_l2 _ _ (outerEvent N c)
    (output_normalized P C β b hP) (idealOutput_normalized P C β hP hC)).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))

/-- Honest two-event signed readout bound, with no small-error assumption. -/
theorem mean_error {N : ℕ} (P C : List (Instruction N)) (β : Reg N) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) (hC : reflectionLegal (C.map interpret)) :
    |mean P C β b-targetMean P C β| ≤ 4*controllerError C b := by
  have h0 := probability_error P C β b hP hC false
  have h1 := probability_error P C β b hP hC true
  obtain ⟨h0l,h0u⟩ := abs_le.mp h0
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  have hm := ideal_real_mean P C β hP hC
  unfold mean
  apply abs_le.mpr
  constructor <;> linarith

/-- Actual physical pfalse is compared directly with the desired affine Gram value. -/
theorem pfalse_error {N : ℕ} (P C : List (Instruction N)) (β : Reg N) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) (hC : reflectionLegal (C.map interpret)) :
    |probability P C β b false-(1+targetMean P C β)/2| ≤ 2*controllerError C b := by
  rw [← ideal_pfalse_eq P C β hP hC]
  exact probability_error P C β b hP hC false

theorem real_readout_error {N : ℕ} (P C : List (Instruction N)) (β : Reg N) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) (hC : reflectionLegal (C.map interpret)) :
    |mean P C β b-targetMean P C β| ≤
      16*(FiniteKnownControlWhole.rotationCount C : ℝ)/(2:ℝ)^b := by
  calc
    _ ≤ 4*controllerError C b := mean_error P C β b hP hC
    _ = _ := by unfold controllerError; ring

theorem real_probability_error {N : ℕ} (P C : List (Instruction N)) (β : Reg N) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) (hC : reflectionLegal (C.map interpret)) :
    |probability P C β b false-(1+targetMean P C β)/2| ≤
      8*(FiniteKnownControlWhole.rotationCount C : ℝ)/(2:ℝ)^b := by
  calc
    _ ≤ 2*controllerError C b := pfalse_error P C β b hP hC
    _ = _ := by unfold controllerError; ring

/-- No new word is introduced by readout; these are the paid actual resources. -/
theorem resources {N : ℕ} (P C : List (Instruction N)) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) :
    reflectionLegal ((PaidKnownHadamard.instructions P C b).map interpret) ∧
      QueryCount (reflectionCompile ((PaidKnownHadamard.instructions P C b).map interpret))=0 ∧
      GateCount (reflectionCompile ((PaidKnownHadamard.instructions P C b).map interpret)) ≤
        P.length+31*C.length+2 := PaidKnownHadamard.resources P C b hP

theorem inverse_resources {N : ℕ} (P C : List (Instruction N)) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) :
    reflectionLegal ((wordAdjoint (PaidKnownHadamard.instructions P C b)).map interpret) ∧
      (wordAdjoint (PaidKnownHadamard.instructions P C b)).length=(PaidKnownHadamard.instructions P C b).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (PaidKnownHadamard.instructions P C b)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (PaidKnownHadamard.instructions P C b)).map interpret)) ≤
        P.length+31*C.length+2 := PaidKnownHadamard.inverse_resources P C b hP

end QuantumAlgorithmResearch.DenseHistory.PaidKnownReadout
