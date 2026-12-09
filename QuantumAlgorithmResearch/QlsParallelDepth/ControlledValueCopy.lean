module

public import Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-!

The conditional XOR of a value reply into its answer register uses
one exact fifteen-gate Toffoli synthesis per value bit.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.ControlledValueCopy

/-- The first wire holds the condition bit. -/
def flag (w : ℕ) : Fin (2 * w + 1) := ⟨0, by omega⟩

/-- The next block holds the value bits read from the original point oracle. -/
def valueWire {w : ℕ} (i : Fin w) : Fin (2 * w + 1) := ⟨1 + i.val, by omega⟩

/-- The final block is the caller's answer register. -/
def answerWire {w : ℕ} (i : Fin w) : Fin (2 * w + 1) := ⟨1 + w + i.val, by omega⟩

private theorem flag_ne_value {w : ℕ} (i : Fin w) : flag w ≠ valueWire i := by
  intro h
  have e := congrArg Fin.val h
  change 0 = 1 + i.val at e
  omega

private theorem flag_ne_answer {w : ℕ} (i : Fin w) : flag w ≠ answerWire i := by
  intro h
  have e := congrArg Fin.val h
  change 0 = 1 + w + i.val at e
  omega

private theorem value_ne_answer {w : ℕ} (i j : Fin w) : valueWire i ≠ answerWire j := by
  intro h
  have e := congrArg Fin.val h
  change 1 + i.val = 1 + w + j.val at e
  omega

private theorem answer_injective {w : ℕ} : Function.Injective (@answerWire w) := by
  intro i j h
  have e := congrArg Fin.val h
  change 1 + w + i.val = 1 + w + j.val at e
  exact Fin.ext (by omega)

/-- The per-bit operation changes only the caller's corresponding answer bit. -/
def basisCopy {w : ℕ} (i : Fin w) (x : Reg (2 * w + 1)) : Reg (2 * w + 1) :=
  Function.update x (answerWire i) (x (answerWire i) ^^ (x (flag w) && x (valueWire i)))

/-- Compile one Toffoli for each listed bit, using the same flag wire. -/
noncomputable def word {w : ℕ} (indices : List (Fin w)) : List (ReflectionGate (2 * w + 1)) :=
  indices.flatMap (fun i => toffoliLocalSteps (flag w) (valueWire i) (answerWire i))

/-- The basis action and gate list visit exactly the same ordered bit positions. -/
def runBits {w : ℕ} (indices : List (Fin w)) (x : Reg (2 * w + 1)) : Reg (2 * w + 1) :=
  indices.foldl (fun current i => basisCopy i current) x

/-- The actual compiled local gates execute the bitwise flag-controlled XOR. -/
theorem run_word_ket {w : ℕ} (indices : List (Fin w)) (x : Reg (2 * w + 1)) :
    Run (1 : Matrix (Reg (2 * w + 1)) (Reg (2 * w + 1)) ℂ)
        (reflectionCompile (word indices)) (Ket x) =
      Ket (runBits indices x) := by
  induction indices generalizing x with
  | nil => simp [word, runBits, reflectionCompile]
  | cons i js ih =>
    change Run (1 : Matrix _ _ ℂ)
      (reflectionCompile (toffoliLocalSteps (flag w) (valueWire i) (answerWire i) ++ word js))
        (Ket x) = Ket (runBits js (basisCopy i x))
    rw [reflectionCompile_append, run_append,
      (local_toffoli_fifteen_exact _ _ _ _ (flag_ne_value i) (flag_ne_answer i) (value_ne_answer i i)).2.2,
      ih]
    rfl

/-- Every list entry costs one legal Toffoli word and accesses no oracle.
Its list length is also the depth of its serial schedule. -/
theorem word_resources {w : ℕ} (indices : List (Fin w)) :
    reflectionLegal (word indices) ∧
      GateCount (reflectionCompile (word indices)) = 15 * indices.length ∧
      QueryCount (reflectionCompile (word indices)) = 0 := by
  have hlength : (word indices).length = 15 * indices.length := by
    induction indices with
    | nil => rfl
    | cons i js ih =>
      simp only [word, List.flatMap_cons, List.length_append, toffoliLocalSteps_length, List.length_cons]
      rw [show (List.flatMap (fun i : Fin w => toffoliLocalSteps (flag w) (valueWire i) (answerWire i)) js).length
        = 15 * js.length from ih]
      omega
  refine ⟨?_, (gateCount_reflectionCompile _).trans hlength, queryCount_reflectionCompile _⟩
  clear hlength
  induction indices with
  | nil => simp [word, reflectionLegal]
  | cons i js ih =>
    change reflectionLegal (toffoliLocalSteps (flag w) (valueWire i) (answerWire i) ++ word js)
    exact (reflectionLegal_append _ _).2 ⟨toffoliLocalSteps_legal _ _ _ (flag_ne_value i)
      (flag_ne_answer i) (value_ne_answer i i), ih⟩

private theorem runBits_untouched {w : ℕ} (indices : List (Fin w)) (x : Reg (2 * w + 1))
    (k : Fin (2 * w + 1)) (h : ∀ i ∈ indices, k ≠ answerWire i) :
    runBits indices x k = x k := by
  induction indices generalizing x with
  | nil => rfl
  | cons i rest ih =>
    change runBits rest (basisCopy i x) k = x k
    rw [ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    exact Function.update_of_ne (h i List.mem_cons_self) _ _

private theorem runBits_answer {w : ℕ} (indices : List (Fin w)) (hn : indices.Nodup)
    (x : Reg (2 * w + 1)) (k : Fin w) :
    runBits indices x (answerWire k) =
      if k ∈ indices then x (answerWire k) ^^ (x (flag w) && x (valueWire k)) else x (answerWire k) := by
  induction indices generalizing x with
  | nil => simp [runBits]
  | cons i rest ih =>
    rw [List.nodup_cons] at hn
    change runBits rest (basisCopy i x) (answerWire k) = _
    rw [ih hn.2]
    have hF : basisCopy i x (flag w) = x (flag w) := Function.update_of_ne (flag_ne_answer i) _ _
    have hV : basisCopy i x (valueWire k) = x (valueWire k) := Function.update_of_ne (value_ne_answer k i) _ _
    rw [hF, hV]
    by_cases h : k = i
    · subst k
      simp [hn.1, basisCopy]
    · have hA : basisCopy i x (answerWire k) = x (answerWire k) :=
        Function.update_of_ne (fun e => h (answer_injective e)) _ _
      simp [hA, h]

/-- The full word preserves the flag and every scratch bit, toggles each
answer bit exactly when the condition and scratch bit are both true, and
charges exactly fifteen gates for each returned bit. -/
theorem all_bits {w : ℕ} (x : Reg (2 * w + 1)) :
    let indices := List.ofFn (id : Fin w → Fin w)
    let y := runBits indices x
    y (flag w) = x (flag w) ∧
      (∀ i, y (valueWire i) = x (valueWire i)) ∧
      (∀ i, y (answerWire i) = if x (flag w) then x (answerWire i) ^^ x (valueWire i) else x (answerWire i)) ∧
      GateCount (reflectionCompile (word indices)) = 15 * w :=
  ⟨runBits_untouched _ _ _ (fun i _ => flag_ne_answer i),
    fun k => runBits_untouched _ _ _ (fun i _ => value_ne_answer k i),
    fun i => by
      rw [runBits_answer _ (List.nodup_ofFn.mpr Function.injective_id)]
      simp only [List.mem_ofFn, id_eq, exists_eq, ite_true]
      cases x (flag w) <;> simp,
    by rw [(word_resources _).2.1, List.length_ofFn]⟩

end QuantumAlgorithmResearch.QlsParallelDepth.ControlledValueCopy
