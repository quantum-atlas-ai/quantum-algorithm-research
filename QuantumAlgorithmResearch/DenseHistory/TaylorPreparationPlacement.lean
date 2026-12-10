import QuantumAlgorithmResearch.DenseHistory.TaylorPreparationError
import QuantumAlgorithmResearch.DenseHistory.TaylorInstructionEmbedding
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Batteries.Data.Nat.Lemmas
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Place the actual automatic-precision PREPARE word into the routed SELECT layout.

The original tree has q+(q-2) wires. Its q length wires stay at indices 0..q-1;
its q-2 work wires move after the comparison capacity 20*q+10 and flag. Bank
and data wires follow all of those regions. Every old work wire is retained.

The layout expressions agree with TaylorSelectStage; this module does not
import its query-word producer. Context execution is
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
proved for arbitrary outside backgrounds. Clean-prefix initialization is a
separate concrete background choice and preserves arbitrary bank/data bits.
The Euclidean error bridge uses the proved Frozen inner-product preservation,
not the default Pi norm or a supplied isometry hypothesis.

Only the finite word is produced. Reference states/steps and wire contexts
are mathematical comparisons and are not called by the finite constructor.
-/

set_option autoImplicit false

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

namespace QuantumAlgorithmResearch.DenseHistory.TaylorPreparationPlacement

open Matrix TaylorTreeAddresses TaylorPrefixMasses TaylorFiniteInstructions
open scoped Classical BigOperators

def compareWidth (q : ℕ) : ℕ := q + (20 * q + 10) + 1
def bankOffset (q : ℕ) : ℕ := compareWidth q + (q - 2)
def wireCount (q K a n : ℕ) : ℕ := bankOffset q + K * a + n

/-- Actual finite address injection: length stays fixed; all old work moves together. -/
def placementFun (q K a n : ℕ) (i : Fin (physicalWidth q)) : Fin (wireCount q K a n) :=
  if hi : i.val < q then ⟨i.val, by
      dsimp only [wireCount, bankOffset, compareWidth]
      omega⟩
    else ⟨compareWidth q + (i.val - q), by
      have h := i.isLt
      dsimp only [physicalWidth] at h
      dsimp only [wireCount, bankOffset]
      omega⟩

def placement (q K a n : ℕ) : Fin (physicalWidth q) ↪ Fin (wireCount q K a n) where
  toFun := placementFun q K a n
  inj' := by
    intro i j hij
    have hv := congrArg Fin.val hij
    by_cases hi : i.val < q <;> by_cases hj : j.val < q
    · simp only [placementFun, dif_pos hi, dif_pos hj] at hv
      exact Fin.ext hv
    · simp only [placementFun, dif_pos hi, dif_neg hj] at hv
      dsimp only [compareWidth] at hv
      omega
    · simp only [placementFun, dif_neg hi, dif_pos hj] at hv
      dsimp only [compareWidth] at hv
      omega
    · simp only [placementFun, dif_neg hi, dif_neg hj] at hv
      apply Fin.ext
      omega

theorem placement_length (q K a n : ℕ) (i : Fin q) :
    (placement q K a n (outputWire q i)).val = i.val := by
  change (if h : i.val < q then
    (⟨i.val, by dsimp only [wireCount, bankOffset, compareWidth]; omega⟩ : Fin (wireCount q K a n))
    else ⟨compareWidth q + (i.val - q), by
      have hi := i.isLt
      dsimp only [wireCount, bankOffset, compareWidth]
      omega⟩).val = i.val
  rw [dif_pos i.isLt]

def lengthWire (q K a n : ℕ) (i : Fin q) : Fin (wireCount q K a n) :=
  placement q K a n (outputWire q i)

def prepareWorkWire (q K a n : ℕ) (i : Fin (q - 2)) : Fin (wireCount q K a n) :=
  placement q K a n (workWire q i)

theorem prepareWorkWire_val (q K a n : ℕ) (i : Fin (q - 2)) :
    (prepareWorkWire q K a n i).val = compareWidth q + i.val := by
  change (if h : q + i.val < q then
    (⟨q + i.val, by
      have hi := i.isLt
      dsimp only [wireCount, bankOffset, compareWidth]
      omega⟩ : Fin (wireCount q K a n))
    else ⟨compareWidth q + (q + i.val - q), by
      have hi := i.isLt
      dsimp only [wireCount, bankOffset]
      omega⟩).val = compareWidth q + i.val
  rw [dif_neg (by omega)]
  dsimp only
  omega

theorem placement_ranges (q K a n : ℕ) (i : Fin (physicalWidth q)) :
    (placement q K a n i).val < q ∨
      (compareWidth q ≤ (placement q K a n i).val ∧
        (placement q K a n i).val < bankOffset q) := by
  have hi := i.isLt
  dsimp only [physicalWidth] at hi
  by_cases h : i.val < q
  · left
    change (placementFun q K a n i).val < q
    simp [placementFun, h]
  · right
    change compareWidth q ≤ (placementFun q K a n i).val ∧
      (placementFun q K a n i).val < bankOffset q
    simp [placementFun, dif_neg h, bankOffset, compareWidth]
    omega

theorem placement_before_bank (q K a n : ℕ) (i : Fin (physicalWidth q)) :
    (placement q K a n i).val < bankOffset q := by
  have h := placement_ranges q K a n i
  dsimp only [bankOffset, compareWidth] at h ⊢
  omega

theorem comparison_outside (q K a n : ℕ) (w : Fin (wireCount q K a n))
    (hlo : q ≤ w.val) (hhi : w.val < compareWidth q) :
    ¬ ∃ i, placement q K a n i = w := by
  rintro ⟨i, hi⟩
  have h := placement_ranges q K a n i
  rw [hi] at h
  omega

theorem bankData_outside (q K a n : ℕ) (w : Fin (wireCount q K a n))
    (hw : bankOffset q ≤ w.val) : ¬ ∃ i, placement q K a n i = w := by
  rintro ⟨i, hi⟩
  have h := placement_before_bank q K a n i
  rw [hi] at h
  omega

def instructions (weights : List ℕ) (k K a n : ℕ) :
    List (Instruction (wireCount (width weights) K a n)) :=
  let original := TaylorPreparationError.automaticInstructions weights k
  TaylorInstructionEmbedding.renameWord (placement (width weights) K a n) original

private theorem automatic_legal (weights : List ℕ) (k : ℕ) :
    reflectionLegal ((TaylorPreparationError.automaticInstructions weights k).map interpret) := by
  rw [TaylorPreparationError.automaticInstructions_eq]
  exact TaylorMassTreeWord.produce_legal weights (TaylorPreparationError.nodePrecision weights k)

theorem interpreted_instructions (weights : List ℕ) (k K a n : ℕ) :
    (instructions weights k K a n).map interpret =
      ((TaylorPreparationError.automaticInstructions weights k).map interpret).map
        (knownWireGateMap (placement (width weights) K a n)) :=
  TaylorInstructionEmbedding.interpret_renameWord _ _

theorem instructions_length (weights : List ℕ) (k K a n : ℕ) :
    (instructions weights k K a n).length =
      (TaylorPreparationError.automaticInstructions weights k).length :=
  TaylorInstructionEmbedding.renameWord_length _ _

theorem resources (weights : List ℕ) (k K a n : ℕ) :
    reflectionLegal ((instructions weights k K a n).map interpret) ∧
      (instructions weights k K a n).length ≤
        (32 * width weights + 4) * (TaylorPrefixMasses.produce weights).length ∧
      QueryCount (reflectionCompile ((instructions weights k K a n).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((instructions weights k K a n).map interpret)) =
        (instructions weights k K a n).length := by
  refine ⟨TaylorInstructionEmbedding.renameWord_legal _ _ (automatic_legal weights k),
    ?_, queryCount_reflectionCompile _, ?_⟩
  · rw [instructions_length, TaylorPreparationError.automaticInstructions_eq]
    exact TaylorMassTreeWord.produce_length weights (TaylorPreparationError.nodePrecision weights k)
  · rw [gateCount_reflectionCompile, List.length_map]

/-- Actual execution in every outside background, with no spectator-zero premise. -/
theorem run_context (weights : List ℕ) (k K a n : ℕ)
    (s : Reg (wireCount (width weights) K a n))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth (width weights)))) :
    Run 1 (reflectionCompile ((instructions weights k K a n).map interpret))
      (wireContextEmbed (placement (width weights) K a n) s ψ) =
      wireContextEmbed (placement (width weights) K a n) s
        (Run 1 (reflectionCompile
          ((TaylorPreparationError.automaticInstructions weights k).map interpret)) ψ) :=
  TaylorInstructionEmbedding.context_program _ _ _ (automatic_legal weights k) ψ

/-- Every finite coherent family of outside backgrounds uses the same emitted word. -/
theorem run_context_family (weights : List ℕ) (k K a n : ℕ)
    (S : Type) [Fintype S] (s : S → Reg (wireCount (width weights) K a n))
    (ψ : S → Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth (width weights)))) :
    Run 1 (reflectionCompile ((instructions weights k K a n).map interpret))
      (∑ t, wireContextEmbed (placement (width weights) K a n) (s t) (ψ t)) =
      ∑ t, wireContextEmbed (placement (width weights) K a n) (s t)
        (Run 1 (reflectionCompile
          ((TaylorPreparationError.automaticInstructions weights k).map interpret)) (ψ t)) :=
  TaylorInstructionEmbedding.context_program_family _ _ (automatic_legal weights k) S s ψ

/-- Initialize only the pre-bank regions; every bank/data background bit is retained. -/
def cleanBackground (q K a n : ℕ) (s : Reg (wireCount q K a n)) : Reg (wireCount q K a n) :=
  fun w => if w.val < bankOffset q then false else s w

theorem initial_context (q K a n : ℕ) (s : Reg (wireCount q K a n)) :
    wireContextExtend (placement q K a n) (cleanBackground q K a n s) (fun _ => false) =
      cleanBackground q K a n s := by
  funext w
  by_cases hw : ∃ i, placement q K a n i = w
  · obtain ⟨i, rfl⟩ := hw
    rw [(wire_context_extend _ _ (placement q K a n) (cleanBackground q K a n s)).1]
    simp only [cleanBackground, if_pos (placement_before_bank q K a n i)]
  · exact (wire_context_extend _ _ (placement q K a n) (cleanBackground q K a n s)).2.1 _ w hw

theorem automatic_run_background (weights : List ℕ) (k K a n : ℕ)
    (s : Reg (wireCount (width weights) K a n)) :
    Run 1 (reflectionCompile ((instructions weights k K a n).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (cleanBackground (width weights) K a n s)) =
      wireContextEmbed (placement (width weights) K a n) (cleanBackground (width weights) K a n s)
        (Run 1 (reflectionCompile
          ((TaylorPreparationError.automaticInstructions weights k).map interpret)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))) := by
  have h := run_context weights k K a n (cleanBackground (width weights) K a n s) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))
  rw [wire_context_ket, initial_context] at h
  exact h

noncomputable def referenceSteps (weights : List ℕ) (K a n : ℕ) :
    List (ReflectionGate (wireCount (width weights) K a n)) :=
  (TaylorMassTreeWord.referenceWord weights).map (knownWireGateMap (placement (width weights) K a n))

theorem reference_run_background (weights : List ℕ) (K a n : ℕ)
    (s : Reg (wireCount (width weights) K a n)) (hM : 0 < weights.sum) :
    Run 1 (reflectionCompile (referenceSteps weights K a n))
      (Qatlib.Foundations.PureStateMath.Ket (cleanBackground (width weights) K a n s)) =
      wireContextEmbed (placement (width weights) K a n) (cleanBackground (width weights) K a n s)
        (TaylorPreparationError.targetState weights) := by
  have h := wire_context_program _ _ (placement (width weights) K a n)
    (cleanBackground (width weights) K a n s) (TaylorMassTreeWord.referenceWord weights)
    (TaylorMassTreeWord.referenceWord_legal weights) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))
  rw [wire_context_ket, initial_context, TaylorPreparationError.reference_prepares_target weights hM] at h
  exact h

/-- Genuine Hilbert norm preservation, obtained from Frozen inner-product preservation. -/
theorem context_norm {r N : ℕ} (e : Fin r ↪ Fin N) (s : Reg N) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg r)) :
    ‖toEuclidean_fromVec (wireContextEmbed e s ψ)‖ = ‖toEuclidean_fromVec ψ‖ := by
  have hsq : ‖toEuclidean_fromVec (wireContextEmbed e s ψ)‖ ^ 2 = ‖toEuclidean_fromVec ψ‖ ^ 2 := by
    rw [norm_toEuclidean_sq_eq_re_inner, norm_toEuclidean_sq_eq_re_inner, wire_context_inner]
  calc
    _ = Real.sqrt (‖toEuclidean_fromVec (wireContextEmbed e s ψ)‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (‖toEuclidean_fromVec ψ‖ ^ 2) := by rw [hsq]
    _ = _ := Real.sqrt_sq (norm_nonneg _)

private theorem context_sub {r N : ℕ} (e : Fin r ↪ Fin N) (s : Reg N)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg r)) :
    wireContextEmbed e s (ψ - φ) = wireContextEmbed e s ψ - wireContextEmbed e s φ := by
  simp only [wireContextEmbed, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- The actual relocated automatic word attains the same Euclidean accuracy. -/
theorem automatic_error (weights : List ℕ) (k K a n : ℕ)
    (s : Reg (wireCount (width weights) K a n)) (hM : 0 < weights.sum) :
    ‖toEuclidean_fromVec
      (Run 1 (reflectionCompile ((instructions weights k K a n).map interpret))
          (Qatlib.Foundations.PureStateMath.Ket (cleanBackground (width weights) K a n s)) -
        wireContextEmbed (placement (width weights) K a n) (cleanBackground (width weights) K a n s)
          (TaylorPreparationError.targetState weights))‖ ≤ 1 / (2 : ℝ) ^ k := by
  rw [automatic_run_background, ← context_sub, context_norm]
  exact TaylorPreparationError.automatic_error weights k hM

/-! Literal length-register encoding: the Frozen encode definition is not testBit by rfl. -/

private theorem ofBits_sum (q : ℕ) (x : Reg q) :
    Nat.ofBits x = ∑ i : Fin q, (if x i then 1 else 0) * (2 : ℕ) ^ i.val := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.ofBits_succ, Fin.sum_univ_succ, ih]
    simp only [Function.comp_apply, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    rw [Finset.mul_sum]
    cases hx : x 0 <;> simp [Nat.add_comm, Nat.mul_comm]

private theorem lsbValue_ofBits (q : ℕ) (x : Reg q) : booleanWordLSBValue q x = Nat.ofBits x := by
  rw [boolean_word_lsb_value]
  exact (ofBits_sum q x).symm

theorem booleanWordEncode_bit (q label : ℕ) (i : Fin q) :
    booleanWordEncode q label i = label.testBit i.val := by
  have hv : Nat.ofBits (booleanWordEncode q label) = label % 2 ^ q :=
    (lsbValue_ofBits q (booleanWordEncode q label)).symm.trans (boolean_word_encode_value q label)
  have hb := Nat.testBit_ofBits_lt (booleanWordEncode q label) i.val i.isLt
  rw [hv] at hb
  simpa [Nat.testBit_mod_two_pow, i.isLt] using hb.symm

noncomputable def leaf (q K a n : ℕ) (s : Reg (wireCount q K a n)) (label : ℕ) :
    Reg (wireCount q K a n) :=
  wireContextExtend (placement q K a n) (cleanBackground q K a n s) (desiredPattern q q label)

def readLength (q K a n : ℕ) (x : Reg (wireCount q K a n)) : Reg q :=
  fun i => x (lengthWire q K a n i)

/-- Every low-q bit agrees, even before the no-wrap bound on label is imposed. -/
theorem leaf_length_bits (q K a n : ℕ) (s : Reg (wireCount q K a n)) (label : ℕ) :
    readLength q K a n (leaf q K a n s label) = booleanWordEncode q label := by
  funext i
  change wireContextExtend (placement q K a n) (cleanBackground q K a n s)
      (desiredPattern q q label) (placement q K a n (outputWire q i)) = booleanWordEncode q label i
  rw [(wire_context_extend _ _ (placement q K a n) (cleanBackground q K a n s)).1,
    booleanWordEncode_bit]
  simp [desiredPattern, outputWire, i.isLt]

theorem leaf_length_value (q K a n : ℕ) (s : Reg (wireCount q K a n))
    (label : ℕ) (hlabel : label < 2 ^ q) :
    booleanWordLSBValue q (readLength q K a n (leaf q K a n s label)) = label := by
  rw [leaf_length_bits, boolean_word_encode_value, Nat.mod_eq_of_lt hlabel]

theorem leaf_comparison_zero (q K a n : ℕ) (s : Reg (wireCount q K a n)) (label : ℕ)
    (w : Fin (wireCount q K a n)) (hlo : q ≤ w.val) (hhi : w.val < compareWidth q) :
    leaf q K a n s label w = false := by
  rw [leaf, (wire_context_extend _ _ (placement q K a n) (cleanBackground q K a n s)).2.1
    _ w (comparison_outside q K a n w hlo hhi)]
  have hb : w.val < bankOffset q := by dsimp only [bankOffset]; omega
  simp only [cleanBackground, if_pos hb]

theorem leaf_prepare_work_zero (q K a n : ℕ) (s : Reg (wireCount q K a n)) (label : ℕ)
    (i : Fin (q - 2)) : leaf q K a n s label (prepareWorkWire q K a n i) = false := by
  change wireContextExtend (placement q K a n) (cleanBackground q K a n s)
      (desiredPattern q q label) (placement q K a n (workWire q i)) = false
  rw [(wire_context_extend _ _ (placement q K a n) (cleanBackground q K a n s)).1,
    desiredPattern_work]

/-- Bank and data bits need no zero hypothesis. -/
theorem leaf_bankData_retained (q K a n : ℕ) (s : Reg (wireCount q K a n)) (label : ℕ)
    (w : Fin (wireCount q K a n)) (hw : bankOffset q ≤ w.val) :
    leaf q K a n s label w = s w := by
  rw [leaf, (wire_context_extend _ _ (placement q K a n) (cleanBackground q K a n s)).2.1
    _ w (bankData_outside q K a n w hw)]
  simp only [cleanBackground, if_neg (Nat.not_lt_of_ge hw)]

private theorem context_smul {r N : ℕ} (e : Fin r ↪ Fin N) (s : Reg N)
    (z : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg r)) : wireContextEmbed e s (z • ψ) = z • wireContextEmbed e s ψ := by
  simp [wireContextEmbed, Finset.smul_sum, smul_smul]

private theorem context_sum {r N : ℕ} {J : Type} [Fintype J]
    (e : Fin r ↪ Fin N) (s : Reg N) (ψ : J → Qatlib.Foundations.PureStateMath.QState (Reg r)) :
    wireContextEmbed e s (∑ j, ψ j) = ∑ j, wireContextEmbed e s (ψ j) := by
  simp only [wireContextEmbed, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem placed_target_sum (weights : List ℕ) (K a n : ℕ)
    (s : Reg (wireCount (width weights) K a n)) :
    wireContextEmbed (placement (width weights) K a n) (cleanBackground (width weights) K a n s)
        (TaylorPreparationError.targetState weights) =
      ∑ label : Fin (2 ^ width weights),
        (Real.sqrt ((weights.getD label.val 0 : ℝ) / (weights.sum : ℝ)) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (leaf (width weights) K a n s label.val) := by
  rw [TaylorPreparationError.targetState, context_sum]
  apply Finset.sum_congr rfl
  intro label _
  rw [context_smul, wire_context_ket]
  rfl

/-- Exact physical cleanliness and spectator values, expressed on basis support. -/
def PlacedClean (q K a n : ℕ) (s z : Reg (wireCount q K a n)) : Prop :=
  (∀ w : Fin (wireCount q K a n), q ≤ w.val → w.val < compareWidth q → z w = false) ∧
    (∀ i : Fin (q - 2), z (prepareWorkWire q K a n i) = false) ∧
    (∀ w : Fin (wireCount q K a n), bankOffset q ≤ w.val → z w = s w)

private theorem context_clean_label (q K a n : ℕ) (s : Reg (wireCount q K a n))
    (x : Reg (physicalWidth q)) (hx : TaylorCleanSupport.CleanLabel q x) :
    PlacedClean q K a n s
      (wireContextExtend (placement q K a n) (cleanBackground q K a n s) x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hlo hhi
    rw [(wire_context_extend _ _ (placement q K a n) (cleanBackground q K a n s)).2.1
      _ w (comparison_outside q K a n w hlo hhi)]
    have hb : w.val < bankOffset q := by dsimp only [bankOffset]; omega
    simp only [cleanBackground, if_pos hb]
  · intro i
    change wireContextExtend (placement q K a n) (cleanBackground q K a n s) x
      (placement q K a n (workWire q i)) = false
    rw [(wire_context_extend _ _ (placement q K a n) (cleanBackground q K a n s)).1]
    exact hx i
  · intro w hw
    rw [(wire_context_extend _ _ (placement q K a n) (cleanBackground q K a n s)).2.1
      _ w (bankData_outside q K a n w hw)]
    simp only [cleanBackground, if_neg (Nat.not_lt_of_ge hw)]

/-- Actual, possibly approximate amplitudes have exact clean work and unchanged bank/data. -/
theorem actual_clean_support (weights : List ℕ) (k K a n : ℕ)
    (s : Reg (wireCount (width weights) K a n)) :
    ∀ z, ¬ PlacedClean (width weights) K a n s z →
      Run 1 (reflectionCompile ((instructions weights k K a n).map interpret))
        (Qatlib.Foundations.PureStateMath.Ket (cleanBackground (width weights) K a n s)) z = 0 := by
  have hclean : TaylorCleanSupport.CleanSupport (width weights)
      (Run 1 (reflectionCompile ((TaylorPreparationError.automaticInstructions weights k).map interpret))
        (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))) := by
    rw [TaylorPreparationError.automaticInstructions_eq]
    exact TaylorCleanSupport.produce_zero_clean weights (TaylorPreparationError.nodePrecision weights k)
  intro z hz
  rw [automatic_run_background]
  simp only [wireContextEmbed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : TaylorCleanSupport.CleanLabel (width weights) x
  · have hne : z ≠ wireContextExtend (placement (width weights) K a n)
        (cleanBackground (width weights) K a n s) x := by
      intro he
      apply hz
      rw [he]
      exact context_clean_label (width weights) K a n s x hx
    simp only [Qatlib.Foundations.PureStateMath.Ket, if_neg hne, mul_zero]
  · rw [hclean x hx, zero_mul]

/-- The zero-width source has no fabricated target and its finite injection has empty domain. -/
theorem placement_zero_domain : ¬ Nonempty (Fin (physicalWidth 0)) :=
  zero_has_no_target

end QuantumAlgorithmResearch.DenseHistory.TaylorPreparationPlacement
