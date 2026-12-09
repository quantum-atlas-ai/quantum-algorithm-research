import QuantumAlgorithmResearch.DenseHistory.TaylorLengthFlags
import QuantumAlgorithmResearch.DenseHistory.TaylorInstructionEmbedding
import QuantumAlgorithmResearch.DenseHistory.TaylorQueryInstructions
import QuantumAlgorithmResearch.DenseHistory.TaylorFlagPhases
import QuantumAlgorithmResearch.DenseHistory.TaylorPhysicalBankSwap
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CoherentSim.CoherentOAA

/-!
Actual finite instruction producer for one routed Taylor SELECT stage.

Layout, in increasing physical wire order:
* q length bits;
* comparison capacity 20*q+10 and its one common output flag;
* all q-2 PREPARE work bits (natural subtraction at small q);
* K contiguous a-bit bank slots;
* n data bits.

The chronological word computes the actual predicate j+1 <= length <= K,
routes the genuine finite slot j to the genuine finite fixed port p, emits
one forward paid token, unroutes with the literal adjoint, applies the two
actual T/T-adjoint flag tags for the rational time sign, and adjoints the
same cached comparison word. No oracle matrix occurs in a known tag.

Only finite syntax, wire geometry, counts and known-tag legality are proved
here. The paid token's physical flag-controlled oracle interpretation, its
full stage matrix semantics, and clean-work consumer are separate obligations.
Uncontrolled U_H does not automatically supply that controlled interface.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorSelectStage

open Matrix

abbrev LocalInstruction (N : ℕ) := TaylorFiniteInstructions.Instruction N
abbrev QueryInstruction (N : ℕ) := TaylorQueryInstructions.Instruction N

def compareWidth (q : ℕ) : ℕ := q + (20 * q + 10) + 1

/-- PREPARE work is retained between the fixed comparison region and the bank. -/
def bankOffset (q : ℕ) : ℕ := compareWidth q + (q - 2)

def wireCount (q K a n : ℕ) : ℕ :=
  TaylorPhysicalBankSwap.wireCount (bankOffset q) K a n

def compareEmbedding (q K a n : ℕ) : Fin (compareWidth q) ↪ Fin (wireCount q K a n) where
  toFun := Fin.castLE (by dsimp only [wireCount, bankOffset, TaylorPhysicalBankSwap.wireCount]; omega)
  inj' := by
    intro i j hij
    exact Fin.ext (congrArg (fun x : Fin (wireCount q K a n) => x.val) hij)

def flagWire (q K a n : ℕ) : Fin (wireCount q K a n) :=
  compareEmbedding q K a n (Fin.last (q + (20 * q + 10)))

def prepareWorkWire (q K a n : ℕ) (i : Fin (q - 2)) : Fin (wireCount q K a n) :=
  ⟨compareWidth q + i.val, by
    have hi := i.isLt
    dsimp only [wireCount, bankOffset, TaylorPhysicalBankSwap.wireCount]
    omega⟩

theorem compareEmbedding_val (q K a n : ℕ) (i : Fin (compareWidth q)) :
    (compareEmbedding q K a n i).val = i.val := rfl

theorem flagWire_val (q K a n : ℕ) :
    (flagWire q K a n).val = q + (20 * q + 10) := rfl

theorem flagWire_before_bank (q K a n : ℕ) :
    (flagWire q K a n).val < bankOffset q := by
  rw [flagWire_val]
  dsimp only [bankOffset, compareWidth]
  omega

theorem prepareWorkWire_bounds (q K a n : ℕ) (i : Fin (q - 2)) :
    compareWidth q ≤ (prepareWorkWire q K a n i).val ∧
      (prepareWorkWire q K a n i).val < bankOffset q := by
  have hi := i.isLt
  dsimp only [prepareWorkWire, bankOffset]
  omega

/-- This is the already proved active comparison, not the complete phase sandwich. -/
def compareInstructions (q K a n : ℕ) (j : Fin K) : List (LocalInstruction (wireCount q K a n)) :=
  let kernel := TaylorLengthFlags.fixedActiveInstructions q K (j.val + 1)
  let e := compareEmbedding q K a n
  TaylorInstructionEmbedding.renameWord e kernel

def routeInstructions (q K a n : ℕ) (p j : Fin K) : List (LocalInstruction (wireCount q K a n)) :=
  TaylorPhysicalBankSwap.bankSwapInstructions (bankOffset q) K a n p j

def phaseInstructions (q K a n : ℕ) (tau : ℚ) : List (LocalInstruction (wireCount q K a n)) :=
  TaylorFlagPhases.tauInstructions (flagWire q K a n) (TaylorFlagPhases.negativeTime tau)

def knownWord {N : ℕ} (word : List (LocalInstruction N)) : List (QueryInstruction N) :=
  word.map TaylorQueryInstructions.Instruction.known

/-- Physical chronological order; compile reverses it for Frozen evaluate. -/
def instructions (q K a n : ℕ) (p j : Fin K) (tau : ℚ) :
    List (QueryInstruction (wireCount q K a n)) :=
  let compute := compareInstructions q K a n j
  let route := routeInstructions q K a n p j
  let phase := phaseInstructions q K a n tau
  (((((knownWord compute ++ knownWord route) ++ [.forward]) ++
      knownWord (TaylorFiniteInstructions.wordAdjoint route)) ++ knownWord phase) ++
      knownWord (TaylorFiniteInstructions.wordAdjoint compute))

theorem compareInstructions_legal (q K a n : ℕ) (j : Fin K) :
    reflectionLegal ((compareInstructions q K a n j).map TaylorFiniteInstructions.interpret) :=
  TaylorInstructionEmbedding.renameWord_legal (compareEmbedding q K a n)
    (TaylorLengthFlags.fixedActiveInstructions q K (j.val + 1))
    (TaylorLengthFlags.fixed_active_resources q K (j.val + 1)).1

theorem compareInstructions_length (q K a n : ℕ) (j : Fin K) :
    (compareInstructions q K a n j).length ≤ 600 * q + 301 := by
  simpa only [compareInstructions, TaylorInstructionEmbedding.renameWord_length] using
    (TaylorLengthFlags.fixed_active_resources q K (j.val + 1)).2.1

theorem routeInstructions_legal (q K a n : ℕ) (p j : Fin K) :
    reflectionLegal ((routeInstructions q K a n p j).map TaylorFiniteInstructions.interpret) :=
  TaylorPhysicalBankSwap.bankSwapInstructions_legal (bankOffset q) K a n p j

theorem routeInstructions_length (q K a n : ℕ) (p j : Fin K) :
    (routeInstructions q K a n p j).length ≤ 3 * a :=
  TaylorPhysicalBankSwap.bankSwapInstructions_length (bankOffset q) K a n p j

theorem phaseInstructions_legal (q K a n : ℕ) (tau : ℚ) :
    reflectionLegal ((phaseInstructions q K a n tau).map TaylorFiniteInstructions.interpret) :=
  TaylorFlagPhases.tauInstructions_legal _ _

theorem phaseInstructions_length (q K a n : ℕ) (tau : ℚ) :
    (phaseInstructions q K a n tau).length = 2 :=
  TaylorFlagPhases.tauInstructions_length _ _

private theorem knownWord_counts {N : ℕ} (word : List (LocalInstruction N)) :
    TaylorQueryInstructions.forwardCount (knownWord word) = 0 ∧
      TaylorQueryInstructions.backwardCount (knownWord word) = 0 ∧
      TaylorQueryInstructions.gateCount (knownWord word) = word.length := by
  induction word with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons tag word ih =>
    exact ⟨ih.1, ih.2.1, congrArg (fun r : ℕ => r + 1) ih.2.2⟩

private theorem forwardCount_knownWord {N : ℕ} (word : List (LocalInstruction N)) :
    TaylorQueryInstructions.forwardCount (knownWord word) = 0 := (knownWord_counts word).1

private theorem backwardCount_knownWord {N : ℕ} (word : List (LocalInstruction N)) :
    TaylorQueryInstructions.backwardCount (knownWord word) = 0 := (knownWord_counts word).2.1

private theorem gateCount_knownWord {N : ℕ} (word : List (LocalInstruction N)) :
    TaylorQueryInstructions.gateCount (knownWord word) = word.length := (knownWord_counts word).2.2

/-- Neither known blocks nor their literal adjoints conceal a query token. -/
theorem direction_counts (q K a n : ℕ) (p j : Fin K) (tau : ℚ) :
    TaylorQueryInstructions.forwardCount (instructions q K a n p j tau) = 1 ∧
      TaylorQueryInstructions.backwardCount (instructions q K a n p j tau) = 0 := by
  constructor <;> simp only [instructions, TaylorQueryInstructions.forwardCount_append,
    TaylorQueryInstructions.backwardCount_append, forwardCount_knownWord, backwardCount_knownWord,
    TaylorQueryInstructions.forwardCount, TaylorQueryInstructions.backwardCount,
    Nat.zero_add, Nat.add_zero]

theorem gateCount_eq (q K a n : ℕ) (p j : Fin K) (tau : ℚ) :
    TaylorQueryInstructions.gateCount (instructions q K a n p j tau) =
      2 * (compareInstructions q K a n j).length +
        2 * (routeInstructions q K a n p j).length + 2 := by
  simp only [instructions, TaylorQueryInstructions.gateCount_append, gateCount_knownWord,
    TaylorQueryInstructions.gateCount, TaylorFiniteInstructions.wordAdjoint_length,
    phaseInstructions_length]
  omega

theorem gateCount_le (q K a n : ℕ) (p j : Fin K) (tau : ℚ) :
    TaylorQueryInstructions.gateCount (instructions q K a n p j tau) ≤
      1200 * q + 604 + 6 * a := by
  rw [gateCount_eq]
  have hc := compareInstructions_length q K a n j
  have hr := routeInstructions_length q K a n p j
  omega

theorem compiled_queryCount (q K a n : ℕ) (p j : Fin K) (tau : ℚ) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount
      (TaylorQueryInstructions.compile (instructions q K a n p j tau)) = 1 := by
  rw [TaylorQueryInstructions.compiled_queryCount, (direction_counts q K a n p j tau).1,
    (direction_counts q K a n p j tau).2]

theorem compiled_gateCount (q K a n : ℕ) (p j : Fin K) (tau : ℚ) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount
      (TaylorQueryInstructions.compile (instructions q K a n p j tau)) ≤
        1200 * q + 604 + 6 * a := by
  rw [TaylorQueryInstructions.compiled_gateCount]
  exact gateCount_le q K a n p j tau

private theorem legal_append {N : ℕ} (left right : List (QueryInstruction N))
    (hl : TaylorQueryInstructions.Legal left) (hr : TaylorQueryInstructions.Legal right) :
    TaylorQueryInstructions.Legal (left ++ right) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hl g) (hr g)

private theorem local_adjoint_legal {N : ℕ} (word : List (LocalInstruction N))
    (hw : reflectionLegal (word.map TaylorFiniteInstructions.interpret)) :
    reflectionLegal ((TaylorFiniteInstructions.wordAdjoint word).map TaylorFiniteInstructions.interpret) := by
  rw [TaylorFiniteInstructions.interpret_wordAdjoint]
  exact reflectionAdjoint_legal _ hw

/-- Gatewise validity follows from the actual comparison, swaps, phase and inverse words. -/
theorem instructions_legal (q K a n : ℕ) (p j : Fin K) (tau : ℚ) :
    TaylorQueryInstructions.Legal (instructions q K a n p j tau) := by
  have hc := TaylorQueryInstructions.legal_known _ (compareInstructions_legal q K a n j)
  have hr := TaylorQueryInstructions.legal_known _ (routeInstructions_legal q K a n p j)
  have hri := TaylorQueryInstructions.legal_known _
    (local_adjoint_legal _ (routeInstructions_legal q K a n p j))
  have hp := TaylorQueryInstructions.legal_known _ (phaseInstructions_legal q K a n tau)
  have hci := TaylorQueryInstructions.legal_known _
    (local_adjoint_legal _ (compareInstructions_legal q K a n j))
  have hcall : TaylorQueryInstructions.Legal
      ([.forward] : List (QueryInstruction (wireCount q K a n))) := by
    intro g hg
    have he : g = .forward := by simpa using hg
    subst g
    trivial
  exact legal_append _ _
    (legal_append _ _ (legal_append _ _ (legal_append _ _ (legal_append _ _ hc hr) hcall) hri) hp) hci

/-- Reversal exchanges the one forward call for one backward call, preserving known cost. -/
theorem adjoint_direction_counts (q K a n : ℕ) (p j : Fin K) (tau : ℚ) :
    TaylorQueryInstructions.forwardCount
      (TaylorQueryInstructions.wordAdjoint (instructions q K a n p j tau)) = 0 ∧
    TaylorQueryInstructions.backwardCount
      (TaylorQueryInstructions.wordAdjoint (instructions q K a n p j tau)) = 1 := by
  rw [TaylorQueryInstructions.forwardCount_wordAdjoint, TaylorQueryInstructions.backwardCount_wordAdjoint]
  exact ⟨(direction_counts q K a n p j tau).2, (direction_counts q K a n p j tau).1⟩

theorem adjoint_compiled_resources (q K a n : ℕ) (p j : Fin K) (tau : ℚ) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount
      (TaylorQueryInstructions.compile
        (TaylorQueryInstructions.wordAdjoint (instructions q K a n p j tau))) = 1 ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount
      (TaylorQueryInstructions.compile
        (TaylorQueryInstructions.wordAdjoint (instructions q K a n p j tau))) ≤
          1200 * q + 604 + 6 * a := by
  constructor
  · rw [TaylorQueryInstructions.compiled_queryCount, (adjoint_direction_counts q K a n p j tau).1,
      (adjoint_direction_counts q K a n p j tau).2]
  · rw [TaylorQueryInstructions.compiled_gateCount, TaylorQueryInstructions.gateCount_wordAdjoint]
    exact gateCount_le q K a n p j tau

end QuantumAlgorithmResearch.DenseHistory.TaylorSelectStage
