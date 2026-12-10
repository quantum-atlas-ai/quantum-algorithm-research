module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintExecutionWord
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-! # Known computational-basis masks before an ordinary input call -/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

open Matrix
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-- Every selected wire contributes a paid X gate before the input oracle. -/
def sourceMaskWord {q : ℕ} (mask : List (Fin q)) : Word q :=
  mask.map (.x .body)

/-- A single-wire mask uses the literal X matrix with no phase on either basis state. -/
private theorem sourceMask_X {q : ℕ} (B : Matrix (Reg q) (Reg q) ℂ)
    (w : Fin q) (z : Reg q) :
    executeWord B [.x .body w] (Ket z) = Ket (Function.update z w (!z w)) := by
  simp only [executeWord, realizedCircuit, List.map_cons, List.map_nil, run_gate, run_nil,
    opcodeMatrix, finiteCodeMatrix, dite_eq_left w.isLt]
  rw [applyGate_wireGate_ket]
  cases z w <;> simp [PauliX, permMatrix]

/-- The classical basis update performed by the chronological X-mask word. -/
def sourceMaskBits {q : ℕ} (mask : List (Fin q)) (z : Reg q) : Reg q :=
  mask.foldl (fun bits w => Function.update bits w (!bits w)) z

/-- An addressed mask flips its selected bits before querying any completion. -/
theorem sourceMask_execute {q : ℕ} (B : Matrix (Reg q) (Reg q) ℂ)
    (mask : List (Fin q)) (z : Reg q) :
    executeWord B (sourceMaskWord mask) (Ket z) = Ket (sourceMaskBits mask z) := by
  induction mask generalizing z with
  | nil => rfl
  | cons w mask ih =>
    change executeWord B ([.x .body w] ++ sourceMaskWord mask) (Ket z) =
      Ket (sourceMaskBits mask (Function.update z w (!z w)))
    rw [executeWord_append, sourceMask_X, ih]

/-- For distinct addresses the mask toggles precisely the listed bits. -/
theorem sourceMaskBits_apply {q : ℕ} (mask : List (Fin q)) (h : mask.Nodup)
    (z : Reg q) (w : Fin q) :
    sourceMaskBits mask z w = if w ∈ mask then !z w else z w := by
  induction mask generalizing z with
  | nil => simp [sourceMaskBits]
  | cons v tail ih =>
    obtain ⟨hv, ht⟩ := List.nodup_cons.mp h
    change sourceMaskBits tail (Function.update z v (!z v)) w = _
    rw [ih ht]
    by_cases e : w = v
    · subst w
      simp [hv]
    · simp [List.mem_cons, e]

/-- The zero-start trial calls the ordinary oracle on the masked basis ket, then runs the
same suffix. In particular, the mask repeats after every zero-reset retry. -/
theorem maskedPreparation_execute {q : ℕ} (B : Matrix (Reg q) (Reg q) ℂ)
    (mask : List (Fin q)) (body : Word q) :
    executeWord B (sourceMaskWord mask ++ .inputF :: body) (Ket (ZeroStr q)) =
      executeWord B body (B *ᵥ Ket (sourceMaskBits mask (ZeroStr q))) := by
  rw [executeWord_append, sourceMask_execute]
  rfl

/-- A measured rejection first restores the zero seed, then performs the same paid mask
and starts the next trial by querying the requested column. -/
theorem maskedPreparation_afterRecovery {q : ℕ} (B : Matrix (Reg q) (Reg q) ℂ)
    (mask : List (Fin q)) (body : Word q) (z : Reg q) :
    executeWord B (recoveryWord (List.finRange q) z ++
      (sourceMaskWord mask ++ .inputF :: body)) (Ket z) =
      executeWord B body (B *ᵥ Ket (sourceMaskBits mask (ZeroStr q))) := by
  rw [executeWord_append, recoveryWord_zero, maskedPreparation_execute]

/-- The source mask pays exactly its native X instructions with no oracle slot. -/
theorem sourceMask_charge {q : ℕ} (mask : List (Fin q)) :
    quantumCharge .forward (sourceMaskWord mask) = 0 ∧
      quantumCharge .adjoint (sourceMaskWord mask) = 0 ∧
      quantumCharge .native (sourceMaskWord mask) = mask.length := by
  induction mask with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons w ws ih =>
    rcases ih with ⟨hf, hb, hn⟩
    change quantumCharge .forward ([.x .body w] ++ sourceMaskWord ws) = 0 ∧
      quantumCharge .adjoint ([.x .body w] ++ sourceMaskWord ws) = 0 ∧
      quantumCharge .native ([.x .body w] ++ sourceMaskWord ws) = ws.length + 1
    rw [quantumCharge_append, quantumCharge_append, quantumCharge_append, hf, hb, hn]
    exact ⟨rfl, rfl, Nat.add_comm _ _⟩

/-- Every known-source mask wire already has a legal bounded physical address. -/
theorem sourceMask_legal {q : ℕ} (mask : List (Fin q)) :
    ∀ op ∈ sourceMaskWord mask, opcodeLegal op := by
  intro op ho
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp ho
  trivial

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution
