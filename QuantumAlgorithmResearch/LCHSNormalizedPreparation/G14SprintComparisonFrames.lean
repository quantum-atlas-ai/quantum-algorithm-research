module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintReflections
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintExecutionTrace
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! # Canonical frames for nonzero-round LCU

The stored frame contains the entire expanded word, including both directions of the ordinary
oracle and the addressed source and success reflections. The cache installs and scans these
bytes, and the measured interpreter runs the decoded word.
-/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm

open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

variable {q : ℕ}

private abbrev InstructionRecord := ℕ × ℕ × ℕ × ℕ

private def roleTag : Role → ℕ
  | .body => 0
  | .sourceReflection => 1
  | .successReflection => 2
  | .reset => 3

private def parseRole : ℕ → Option Role
  | 0 => some .body
  | 1 => some .sourceReflection
  | 2 => some .successReflection
  | 3 => some .reset
  | _ => none

private def instructionRecord : Opcode q → InstructionRecord
  | .gate role (.h w) => (0, roleTag role, w.val, 0)
  | .x role w => (1, roleTag role, w.val, 0)
  | .gate role (.t w) => (2, roleTag role, w.val, 0)
  | .gate role (.tdg w) => (3, roleTag role, w.val, 0)
  | .gate role (.cx a b) => (4, roleTag role, a.val, b.val)
  | .inputF => (5, 0, 0, 0)
  | .inputB => (6, 0, 0, 0)

private def decodeInstruction (q : ℕ) : InstructionRecord → Option (Opcode q)
  | (0, r, w, 0) => if h : w < q then (parseRole r).map (fun role => .gate role (.h ⟨w, h⟩)) else none
  | (1, r, w, 0) => if h : w < q then (parseRole r).map (fun role => .x role ⟨w, h⟩) else none
  | (2, r, w, 0) => if h : w < q then (parseRole r).map (fun role => .gate role (.t ⟨w, h⟩)) else none
  | (3, r, w, 0) => if h : w < q then (parseRole r).map (fun role => .gate role (.tdg ⟨w, h⟩)) else none
  | (4, r, a, b) => if h : a < q ∧ b < q ∧ a ≠ b then
      (parseRole r).map (fun role => .gate role (.cx ⟨a, h.1⟩ ⟨b, h.2.1⟩)) else none
  | (5, 0, 0, 0) => some .inputF
  | (6, 0, 0, 0) => some .inputB
  | _ => none

private def instructionCodec : PrefixCodec InstructionRecord :=
  natCodec.prod (natCodec.prod (natCodec.prod natCodec))

private def instructionsCodec : PrefixCodec (List InstructionRecord) :=
  instructionCodec.list

/-- Encode every expanded instruction as a canonical record, with its execution role. -/
def amplifiedFrameBits (word : Word q) : Bits :=
  PrefixCodec.encode instructionsCodec (word.map instructionRecord)

/-- Recover the complete expanded word, rejecting malformed or illegally addressed frames. -/
def decodeAmplifiedFrame (q : ℕ) (frame : Bits) : Option (Word q) := do
  let (records, rest) ← PrefixCodec.parse instructionsCodec frame
  if rest.isEmpty then records.mapM (decodeInstruction q) else none

/-- A legal encoded instruction restores both its addressed gate and its cost classification. -/
private theorem instruction_roundtrip (op : Opcode q) (h : opcodeLegal op) :
    decodeInstruction q (instructionRecord op) = some op := by
  cases op with
  | inputF => rfl
  | inputB => rfl
  | x role w => cases role <;> simp [instructionRecord, decodeInstruction, roleTag, parseRole, w.isLt]
  | gate role g =>
    cases g with
    | h w => cases role <;> simp [instructionRecord, decodeInstruction, roleTag, parseRole, w.isLt]
    | t w => cases role <;> simp [instructionRecord, decodeInstruction, roleTag, parseRole, w.isLt]
    | tdg w => cases role <;> simp [instructionRecord, decodeInstruction, roleTag, parseRole, w.isLt]
    | cx a b =>
      have hab : a.val ≠ b.val := fun he => h (Fin.ext he)
      cases role <;> simp [instructionRecord, decodeInstruction, roleTag, parseRole, a.isLt, b.isLt, hab]

/-- List decoding preserves the chronological order of all legal slots. -/
private theorem instructions_roundtrip (word : Word q) (h : ∀ op ∈ word, opcodeLegal op) :
    (word.map instructionRecord).mapM (decodeInstruction q) = some word := by
  induction word with
  | nil => rfl
  | cons op tail ih =>
    have hop := instruction_roundtrip op (h op List.mem_cons_self)
    have ht := ih fun op' he => h op' (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, List.mapM_cons, hop, ht, Option.bind_eq_bind, Option.bind_some, pure]

/-- The same frame installed into the controller returns the exact compiled opcode list. -/
theorem decodeAmplifiedFrame_roundtrip (word : Word q) (h : ∀ op ∈ word, opcodeLegal op) :
    decodeAmplifiedFrame q (amplifiedFrameBits word) = some word := by
  have hp := PrefixCodec.complete instructionsCodec (word.map instructionRecord) []
  rw [List.append_nil] at hp
  simpa [decodeAmplifiedFrame, amplifiedFrameBits, hp] using instructions_roundtrip word h

/-- All serialized tags and wire addresses fit a common binary field-width bound. -/
private theorem instructionRecord_bounded (op : Opcode q) :
    let r := instructionRecord op
    r.1 ≤ q + 6 ∧ r.2.1 ≤ q + 6 ∧ r.2.2.1 ≤ q + 6 ∧ r.2.2.2 ≤ q + 6 := by
  have address (w : Fin q) : w.val ≤ q + 6 := (Nat.le_of_lt w.isLt).trans (Nat.le_add_right _ _)
  cases op with
  | inputF => simp [instructionRecord]
  | inputB => simp [instructionRecord]
  | x role w => cases role <;> simp [instructionRecord, roleTag, address]
  | gate role g => cases g <;> cases role <;> simp [instructionRecord, roleTag, address]

/-- Each expanded instruction pays four canonical natural-number fields in the emitted frame. -/
private theorem instructionBits_bound (op : Opcode q) :
    (instructionCodec.encode (instructionRecord op)).length ≤ 4 * (2 * (q + 6).size + 1) := by
  let r := instructionRecord op
  obtain ⟨hk, hr, ha, hb⟩ := instructionRecord_bounded op
  have bits {n : ℕ} (h : n ≤ q + 6) : (natBits n).length ≤ 2 * (q + 6).size + 1 := by
    rw [natBits_length, Nat.size_eq_bits_len]
    have hs := Nat.size_le_size h
    omega
  change ((natBits r.1 ++ (natBits r.2.1 ++ (natBits r.2.2.1 ++ natBits r.2.2.2))).length) ≤ _
  simp only [List.length_append]
  have h₁ : (natBits r.1).length ≤ 2 * (q + 6).size + 1 := bits hk
  have h₂ : (natBits r.2.1).length ≤ 2 * (q + 6).size + 1 := bits hr
  have h₃ : (natBits r.2.2.1).length ≤ 2 * (q + 6).size + 1 := bits ha
  have h₄ : (natBits r.2.2.2).length ≤ 2 * (q + 6).size + 1 := bits hb
  omega

/-- The compiled frame pays a length prefix plus logarithmic-width opcode and address fields
for every actual instruction. This bounds the size of the data that the loader sees. -/
theorem amplifiedFrameBits_bound (word : Word q) :
    (amplifiedFrameBits word).length ≤
      2 * word.length.size + 1 + (4 * (2 * (q + 6).size + 1)) * word.length := by
  have hBody : ((word.map instructionRecord).flatMap instructionCodec.encode).length ≤
      (4 * (2 * (q + 6).size + 1)) * word.length := by
    induction word with
    | nil => simp
    | cons op rest ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      exact (Nat.add_le_add (instructionBits_bound op) ih).trans_eq (Nat.add_comm _ _)
  change ((natBits (word.map instructionRecord).length) ++
      (word.map instructionRecord).flatMap instructionCodec.encode).length ≤ _
  simp only [List.length_append, List.length_map, natBits_length, Nat.size_eq_bits_len]
  exact Nat.add_le_add_left hBody _

/-- The expansion length and each directional query count refer to the exact stored opcode list. -/
theorem singlePreparation_amplified_charges (prepare source mark : Word q)
    (hF : quantumCharge .forward prepare = 1) (hB : quantumCharge .adjoint prepare = 0)
    (hsF : quantumCharge .forward source = 0) (hsB : quantumCharge .adjoint source = 0)
    (hmF : quantumCharge .forward mark = 0) (hmB : quantumCharge .adjoint mark = 0)
    (r : ℕ) :
    let word := amplifiedPhysicalWord prepare source mark r
    quantumCharge .forward word = r + 1 ∧ quantumCharge .adjoint word = r ∧
      quantumCharge .native word =
        (2 * r + 1) * quantumCharge .native prepare +
          r * (quantumCharge .native source + quantumCharge .native mark) := by
  simp only [amplifiedPhysicalWord_charge, adjointCounter, hsF, hsB, hmF, hmB, hF, hB]
  refine ⟨by omega, by simp, ?_⟩
  ring

/-- Use the shared measured interpreter to restore a chosen nonzero round count. -/
theorem amplifiedFrame_dispatch (prepare source mark : Word q)
    (hp : ∀ op ∈ prepare, opcodeLegal op)
    (hs : ∀ op ∈ source, opcodeLegal op)
    (hm : ∀ op ∈ mark, opcodeLegal op) (r : ℕ) :
    let word := amplifiedPhysicalWord prepare source mark r
    decodeAmplifiedFrame q (amplifiedFrameBits word) = some word :=
  decodeAmplifiedFrame_roundtrip _ (amplifiedPhysicalWord_legal prepare source mark hp hs hm r)

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm
