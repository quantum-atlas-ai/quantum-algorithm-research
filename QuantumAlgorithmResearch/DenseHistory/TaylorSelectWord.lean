import QuantumAlgorithmResearch.DenseHistory.TaylorSelectStage
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CoherentSim.CoherentOAA

/-!
Complete chronological finite SELECT syntax and its actual resource ledger.
Every real bank slot has one actual stage and one paid forward token. The
negative padding equality phase is appended even at K=0; the empty bank is
never given a fictitious port. No oracle matrix occurs in a constructor.

Only syntax, gatewise legality, counts and literal-adjoint resources are
proved here. The full routed-stage semantics, same supplied controlled-UH
source, coherent clean-work SELECT product and its block corner remain
separate consumers. A list of K query tokens is not a proof of its oracle
access contract or its desired matrix. No classical machine-time claim is
made about flatMap, append, graph generation or wire-index encoding.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorSelectWord

open Matrix

abbrev LocalInstruction (N : ℕ) := TaylorFiniteInstructions.Instruction N
abbrev QueryInstruction (N : ℕ) := TaylorQueryInstructions.Instruction N

/-- Each callback constructs and returns its single stage word once. -/
def stages (q K a n : ℕ) (tau : ℚ) :
    List (QueryInstruction (TaylorSelectStage.wireCount q K a n)) :=
  if hK : 0 < K then
    let p : Fin K := ⟨0, hK⟩
    (List.finRange K).flatMap fun j =>
      let stage := TaylorSelectStage.instructions q K a n p j tau
      stage
  else []

/-- The actual equality phase at K+2 is placed in the same fixed comparison
capacity, then in the entire physical register. It has no query token. -/
def paddingInstructions (q K a n : ℕ) :
    List (LocalInstruction (TaylorSelectStage.wireCount q K a n)) :=
  let nodeWord := TaylorFlagPhases.equalityPaddingInstructions q (K+2)
  let inCapacity := TaylorInstructionEmbedding.renameWord
    (TaylorLengthFlags.equalityEmbedding q (K+2)) nodeWord
  TaylorInstructionEmbedding.renameWord
    (TaylorSelectStage.compareEmbedding q K a n) inCapacity

/-- All K routed stages, followed by the real negative padding phase. -/
def instructions (q K a n : ℕ) (tau : ℚ) :
    List (QueryInstruction (TaylorSelectStage.wireCount q K a n)) :=
  let active := stages q K a n tau
  let padding := paddingInstructions q K a n
  active ++ TaylorSelectStage.knownWord padding

private theorem legal_append {N : ℕ} (left right : List (QueryInstruction N))
    (hl : TaylorQueryInstructions.Legal left) (hr : TaylorQueryInstructions.Legal right) :
    TaylorQueryInstructions.Legal (left ++ right) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hl g) (hr g)

private theorem knownWord_counts {N : ℕ} (word : List (LocalInstruction N)) :
    TaylorQueryInstructions.forwardCount (TaylorSelectStage.knownWord word) = 0 ∧
      TaylorQueryInstructions.backwardCount (TaylorSelectStage.knownWord word) = 0 ∧
      TaylorQueryInstructions.gateCount (TaylorSelectStage.knownWord word) = word.length := by
  induction word with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons tag word ih =>
    exact ⟨ih.1, ih.2.1, congrArg (fun r : ℕ => r+1) ih.2.2⟩

private theorem flatMap_counts {N : ℕ} {J : Type*} (js : List J)
    (f : J → List (QueryInstruction N)) (B : ℕ)
    (hf : ∀ j, TaylorQueryInstructions.forwardCount (f j) = 1 ∧
      TaylorQueryInstructions.backwardCount (f j) = 0 ∧
      TaylorQueryInstructions.gateCount (f j) ≤ B) :
    TaylorQueryInstructions.forwardCount (js.flatMap f) = js.length ∧
      TaylorQueryInstructions.backwardCount (js.flatMap f) = 0 ∧
      TaylorQueryInstructions.gateCount (js.flatMap f) ≤ js.length*B := by
  induction js with
  | nil => exact ⟨rfl, rfl, Nat.zero_le _⟩
  | cons j js ih =>
    simp only [List.flatMap_cons, TaylorQueryInstructions.forwardCount_append,
      TaylorQueryInstructions.backwardCount_append, TaylorQueryInstructions.gateCount_append,
      (hf j).1, (hf j).2.1, ih.1, ih.2.1, List.length_cons]
    refine ⟨by omega, by trivial, ?_⟩
    have hg := (hf j).2.2
    have ht := ih.2.2
    rw [Nat.succ_mul]
    omega

theorem paddingInstructions_legal (q K a n : ℕ) :
    reflectionLegal ((paddingInstructions q K a n).map TaylorFiniteInstructions.interpret) := by
  exact TaylorInstructionEmbedding.renameWord_legal (TaylorSelectStage.compareEmbedding q K a n)
    _ (TaylorInstructionEmbedding.renameWord_legal
      (TaylorLengthFlags.equalityEmbedding q (K+2)) _
      (TaylorFlagPhases.equality_padding_resources q (K+2)).1)

theorem paddingInstructions_length (q K a n : ℕ) :
    (paddingInstructions q K a n).length ≤ 1200*q+606 := by
  let word := TaylorFlagPhases.equalityPaddingInstructions q (K+2)
  let inner := TaylorLengthFlags.equalityEmbedding q (K+2)
  let outer := TaylorSelectStage.compareEmbedding q K a n
  have hi : (TaylorInstructionEmbedding.renameWord inner word).length = word.length :=
    @List.length_map _ _ word (TaylorInstructionEmbedding.rename inner)
  have ho : (paddingInstructions q K a n).length =
      (TaylorInstructionEmbedding.renameWord inner word).length :=
    @List.length_map _ _ (TaylorInstructionEmbedding.renameWord inner word)
      (TaylorInstructionEmbedding.rename outer)
  calc
    _ = (TaylorInstructionEmbedding.renameWord inner word).length := ho
    _ = word.length := hi
    _ ≤ _ := (TaylorFlagPhases.equality_padding_resources q (K+2)).2.1

theorem stages_legal (q K a n : ℕ) (tau : ℚ) :
    TaylorQueryInstructions.Legal (stages q K a n tau) := by
  by_cases hK : 0 < K
  · rw [stages, dif_pos hK]
    intro g hg
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hg
    exact TaylorSelectStage.instructions_legal q K a n ⟨0, hK⟩ j tau g hj
  · rw [stages, dif_neg hK]
    intro g hg
    cases hg

/-- K=0 has no port; K>0 uses the same genuine port zero for every stage. -/
theorem stages_counts (q K a n : ℕ) (tau : ℚ) :
    TaylorQueryInstructions.forwardCount (stages q K a n tau) = K ∧
      TaylorQueryInstructions.backwardCount (stages q K a n tau) = 0 ∧
      TaylorQueryInstructions.gateCount (stages q K a n tau) ≤
        K*(1200*q+604+6*a) := by
  by_cases hK : 0 < K
  · rw [stages, dif_pos hK]
    simpa only [List.length_finRange] using
      flatMap_counts (List.finRange K)
        (fun j => TaylorSelectStage.instructions q K a n ⟨0, hK⟩ j tau)
        (1200*q+604+6*a) (fun j =>
          ⟨(TaylorSelectStage.direction_counts q K a n ⟨0, hK⟩ j tau).1,
            (TaylorSelectStage.direction_counts q K a n ⟨0, hK⟩ j tau).2,
            TaylorSelectStage.gateCount_le q K a n ⟨0, hK⟩ j tau⟩)
  · have hzero : K = 0 := by omega
    subst K
    simp [stages, TaylorQueryInstructions.forwardCount,
      TaylorQueryInstructions.backwardCount, TaylorQueryInstructions.gateCount]

theorem instructions_legal (q K a n : ℕ) (tau : ℚ) :
    TaylorQueryInstructions.Legal (instructions q K a n tau) :=
  legal_append _ _ (stages_legal q K a n tau)
    (TaylorQueryInstructions.legal_known _ (paddingInstructions_legal q K a n))

theorem direction_counts (q K a n : ℕ) (tau : ℚ) :
    TaylorQueryInstructions.forwardCount (instructions q K a n tau) = K ∧
      TaylorQueryInstructions.backwardCount (instructions q K a n tau) = 0 := by
  have hs := stages_counts q K a n tau
  have hp := knownWord_counts (paddingInstructions q K a n)
  constructor
  · simp only [instructions, TaylorQueryInstructions.forwardCount_append, hs.1, hp.1,
      Nat.add_zero]
  · simp only [instructions, TaylorQueryInstructions.backwardCount_append, hs.2.1, hp.2.1,
      Nat.add_zero]

/-- Both compare directions, both routes, every flag phase and the full
negative-padding comparison/inverse are included in this local-tag ledger. -/
theorem gateCount_le (q K a n : ℕ) (tau : ℚ) :
    TaylorQueryInstructions.gateCount (instructions q K a n tau) ≤
      K*(1200*q+604+6*a)+1200*q+606 := by
  rw [instructions, TaylorQueryInstructions.gateCount_append,
    (knownWord_counts (paddingInstructions q K a n)).2.2]
  have hs := (stages_counts q K a n tau).2.2
  have hp := paddingInstructions_length q K a n
  omega

theorem compiled_resources (q K a n : ℕ) (tau : ℚ) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount
      (TaylorQueryInstructions.compile (instructions q K a n tau)) = K ∧
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount
      (TaylorQueryInstructions.compile (instructions q K a n tau)) ≤
        K*(1200*q+604+6*a)+1200*q+606 := by
  constructor
  · rw [TaylorQueryInstructions.compiled_queryCount, (direction_counts q K a n tau).1,
      (direction_counts q K a n tau).2]
    omega
  · rw [TaylorQueryInstructions.compiled_gateCount]
    exact gateCount_le q K a n tau

private theorem legal_adjoint {N : ℕ} (word : List (QueryInstruction N))
    (hw : TaylorQueryInstructions.Legal word) :
    TaylorQueryInstructions.Legal (TaylorQueryInstructions.wordAdjoint word) := by
  intro g hg
  obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp hg
  have ht := hw tag (List.mem_reverse.mp htag)
  cases tag with
  | known tagData =>
    change reflectionGateLegal
      (TaylorFiniteInstructions.interpret (TaylorFiniteInstructions.instructionAdjoint tagData))
    rw [TaylorFiniteInstructions.interpret_adjoint]
    exact reflectionGateAdjoint_legal _ ht
  | forward => trivial
  | backward => trivial

theorem adjoint_legal (q K a n : ℕ) (tau : ℚ) :
    TaylorQueryInstructions.Legal
      (TaylorQueryInstructions.wordAdjoint (instructions q K a n tau)) :=
  legal_adjoint _ (instructions_legal q K a n tau)

theorem adjoint_direction_counts (q K a n : ℕ) (tau : ℚ) :
    TaylorQueryInstructions.forwardCount
      (TaylorQueryInstructions.wordAdjoint (instructions q K a n tau)) = 0 ∧
      TaylorQueryInstructions.backwardCount
      (TaylorQueryInstructions.wordAdjoint (instructions q K a n tau)) = K := by
  rw [TaylorQueryInstructions.forwardCount_wordAdjoint,
    TaylorQueryInstructions.backwardCount_wordAdjoint]
  exact ⟨(direction_counts q K a n tau).2, (direction_counts q K a n tau).1⟩

theorem adjoint_compiled_resources (q K a n : ℕ) (tau : ℚ) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount
      (TaylorQueryInstructions.compile
        (TaylorQueryInstructions.wordAdjoint (instructions q K a n tau))) = K ∧
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount
      (TaylorQueryInstructions.compile
        (TaylorQueryInstructions.wordAdjoint (instructions q K a n tau))) ≤
        K*(1200*q+604+6*a)+1200*q+606 := by
  constructor
  · rw [TaylorQueryInstructions.compiled_queryCount,
      (adjoint_direction_counts q K a n tau).1, (adjoint_direction_counts q K a n tau).2]
    omega
  · rw [TaylorQueryInstructions.compiled_gateCount, TaylorQueryInstructions.gateCount_wordAdjoint]
    exact gateCount_le q K a n tau

/-- Zero degree removes only the empty stage bank, never the real negative padding. -/
theorem zero_degree (q a n : ℕ) (tau : ℚ) :
    instructions q 0 a n tau = TaylorSelectStage.knownWord (paddingInstructions q 0 a n) := by
  simp [instructions, stages]

end QuantumAlgorithmResearch.DenseHistory.TaylorSelectWord
