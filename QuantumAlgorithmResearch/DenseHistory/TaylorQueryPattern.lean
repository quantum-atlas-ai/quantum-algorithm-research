import QuantumAlgorithmResearch.DenseHistory.TaylorFiniteEvolution
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
The exact chronological query-direction list of the actual finite Taylor
constructors, including their literal inverse, OAA and physical repetition.
Known tags alone are erased. Equal forward/backward counts of two arbitrary
words would not imply these list equalities. Here the one-direction LCU word
is first identified completely, then the actual adjoint/amplify/repeat syntax
determines the full mixed-direction order.

This module neither emits a branch zipper nor changes source access. It does
not identify unequal physical layouts or assert Hamiltonian simulation on
invalid finite input. The syntax equalities themselves are total, including
empty weights, K=0, r=0 and zero/signed rational time.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorQueryPattern


/-- The raw finite syntax is chronological: true=forward, false=backward. -/
def pattern {N : ℕ} : List (TaylorQueryInstructions.Instruction N) → List Bool
  | [] => []
  | .known _ :: word => pattern word
  | .forward :: word => true :: pattern word
  | .backward :: word => false :: pattern word

theorem pattern_append {N : ℕ} (word tail : List (TaylorQueryInstructions.Instruction N)) :
    pattern (word ++ tail) = pattern word ++ pattern tail := by
  induction word with
  | nil => rfl
  | cons g word ih => cases g <;> simp [pattern, ih]

theorem pattern_known {N : ℕ} (word : List (TaylorFiniteInstructions.Instruction N)) :
    pattern (word.map TaylorQueryInstructions.Instruction.known) = [] := by
  induction word with
  | nil => rfl
  | cons g word ih => simpa only [List.map_cons, pattern] using ih

/-- Actual syntactic reversal and exchanged paid directions, not just counts. -/
theorem pattern_wordAdjoint {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N)) :
    pattern (TaylorQueryInstructions.wordAdjoint word) =
      (pattern word).reverse.map Bool.not := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    rw [TaylorQueryInstructions.wordAdjoint_cons, pattern_append, ih]
    cases g <;>
      simp [pattern, TaylorQueryInstructions.instructionAdjoint,
        List.reverse_cons, List.map_append]

/-- Appending actual spectator wires does not change a query's direction. -/
theorem pattern_prefixWord {N : ℕ} (w : ℕ)
    (word : List (TaylorQueryInstructions.Instruction N)) :
    pattern (TaylorQueryPrefixLift.prefixWord w word) = pattern word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    cases g <;>
      simp [TaylorQueryPrefixLift.prefixWord_cons, TaylorQueryPrefixLift.instruction, pattern, ih]

/-- In a genuinely one-direction word, absence of backward tokens fixes the
whole list. No analogous inference is made from two nonzero direction counts. -/
theorem pattern_of_no_backward {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N))
    (hb : TaylorQueryInstructions.backwardCount word = 0) :
    pattern word = List.replicate (TaylorQueryInstructions.forwardCount word) true := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    cases g with
    | known tag =>
      simpa only [pattern, TaylorQueryInstructions.forwardCount] using ih hb
    | forward =>
      simpa only [pattern, TaylorQueryInstructions.forwardCount, List.replicate_succ] using
        congrArg (List.cons true) (ih hb)
    | backward =>
      simp only [TaylorQueryInstructions.backwardCount] at hb
      omega

/-- PREPARE and its literal inverse contain no queries; actual SELECT supplies
exactly these K forward calls, including the empty-bank boundary K=0. -/
theorem actualLCU_pattern (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) :
    pattern (TaylorActualLCU.instructions weights k K a n τ) = List.replicate K true := by
  have hc := TaylorActualLCU.direction_counts weights k K a n τ
  simpa only [hc.1] using pattern_of_no_backward
    (TaylorActualLCU.instructions weights k K a n τ) hc.2

theorem amplify_pattern (q K a n : ℕ) (seed : Reg a)
    (body : List (TaylorQueryInstructions.Instruction (TaylorFrameReflection.oldWidth q K a n))) :
    pattern (TaylorCoherentOAA.amplify q K a n seed body) =
      pattern body ++ (pattern body).reverse.map Bool.not ++ pattern body := by
  simp only [TaylorCoherentOAA.amplify, pattern_append, pattern_wordAdjoint,
    pattern_prefixWord, TaylorCoherentOAA.reflectionWord, TaylorCoherentOAA.minusWord,
    pattern_known, List.nil_append, List.append_nil]

def roundPattern (K : ℕ) : List Bool :=
  List.replicate K true ++ List.replicate K false ++ List.replicate K true

/-- The mixed pattern is derived from the actual chronological OAA list. -/
theorem coherentOAA_pattern (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) (seed : Reg a) :
    pattern (TaylorCoherentOAA.instructions weights k K a n τ seed) = roundPattern K := by
  rw [TaylorCoherentOAA.instructions, amplify_pattern]
  simp only [actualLCU_pattern, List.reverse_replicate, List.map_replicate,
    Bool.not_true, roundPattern]

theorem repeatWord_pattern {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N)) (r : ℕ) :
    pattern (TaylorCoherentRepeat.repeatWord word r) =
      (List.replicate r (pattern word)).flatten := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [TaylorCoherentRepeat.repeatWord, pattern_append, ih]
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil]

theorem coherentRepeat_pattern (weights : List ℕ) (k K a n r : ℕ) (τ : ℚ) (seed : Reg a) :
    pattern (TaylorCoherentRepeat.instructions weights k K a n r τ seed) =
      (List.replicate r (roundPattern K)).flatten := by
  rw [TaylorCoherentRepeat.instructions, repeatWord_pattern, coherentOAA_pattern]

/-- Actual parameterized finite evolution, with no matrix, oracle-success or
table-normalization premise. Common s/r fixes K and this complete pattern. -/
theorem finiteEvolution_pattern (L U T : ℚ) (s r a n : ℕ) (seed : Reg a) :
    pattern (TaylorFiniteEvolution.instructions L U T s r a n seed) =
      (List.replicate r
        (roundPattern (TaylorFinitePrecision.truncation (TaylorFiniteEvolution.jointPrecision s r)))).flatten := by
  exact coherentRepeat_pattern _ _ _ a n r _ seed

/-- Changing the actual rational time and coefficient endpoints leaves the
query list unchanged at common s/r; known runs may still differ in length. -/
theorem finiteEvolution_time_independent (L₀ U₀ T₀ L₁ U₁ T₁ : ℚ)
    (s r a n : ℕ) (seed₀ seed₁ : Reg a) :
    pattern (TaylorFiniteEvolution.instructions L₀ U₀ T₀ s r a n seed₀) =
      pattern (TaylorFiniteEvolution.instructions L₁ U₁ T₁ s r a n seed₁) :=
  (finiteEvolution_pattern L₀ U₀ T₀ s r a n seed₀).trans
    (finiteEvolution_pattern L₁ U₁ T₁ s r a n seed₁).symm

end QuantumAlgorithmResearch.DenseHistory.TaylorQueryPattern
