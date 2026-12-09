import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-!
# Prefix records for the five actual finite gate constructors

These are H/X/T/T-adjoint/CX records, not encodings into another opcode
language. The executable parser consumes canonical natural fields and
preserves an arbitrary suffix. No raw-machine execution or clock is asserted.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGateRecord
set_option autoImplicit false


def tag : FiniteGateCode → ℕ
  | .h _ => 0
  | .x _ => 1
  | .t _ => 2
  | .tdg _ => 3
  | .cx _ _ => 4

def first : FiniteGateCode → ℕ
  | .h a | .x a | .t a | .tdg a | .cx a _ => a

def second : FiniteGateCode → Option ℕ
  | .cx _ b => some b
  | _ => none

/-- All operands are retained, including the second address of CX. -/
def bits (g : FiniteGateCode) : Bits :=
  natBits (tag g) ++ natBits (first g) ++ (second g).toList.flatMap natBits

/-- The same canonical natural parser as the pinned bit-word implementation.
Unknown tags are rejected; source-address legality is a separate condition. -/
def read (input : Bits) : Option (FiniteGateCode × Bits) := do
  let (t,rest) ← readNat input
  let (a,tail) ← readNat rest
  if t = 0 then some (.h a,tail)
  else if t = 1 then some (.x a,tail)
  else if t = 2 then some (.t a,tail)
  else if t = 3 then some (.tdg a,tail)
  else if t = 4 then do
    let (b,last) ← readNat tail
    some (.cx a b,last)
  else none

theorem tag_lt_five (g : FiniteGateCode) : tag g < 5 := by
  cases g <;> simp [tag]

/-- Complete parsing for every physical gate field and arbitrary suffix. -/
theorem read_complete (g : FiniteGateCode) (tail : Bits) :
    read (bits g ++ tail) = some (g,tail) := by
  cases g <;> simp [read,bits,tag,first,second,List.append_assoc,readNat_complete]

/-- Successful parsing certifies the exact consumed prefix, not merely its
decoded value or its length. -/
theorem read_sound (input : Bits) (g : FiniteGateCode) (last : Bits)
    (h : read input = some (g,last)) : input = bits g ++ last := by
  unfold read at h
  cases ht : readNat input with
  | none => simp [ht] at h
  | some pair =>
    rcases pair with ⟨t,rest⟩
    cases ha : readNat rest with
    | none => simp [ht,ha] at h
    | some pair =>
      rcases pair with ⟨a,tail⟩
      simp only [ht,ha,Option.bind_eq_bind,Option.bind_some] at h
      have ht' := readNat_sound input t rest ht
      have ha' := readNat_sound rest a tail ha
      split_ifs at h with h0 h1 h2 h3 h4
      · simp only [Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        rw [ht',ha',h0]
        simp [bits,tag,first,second]
      · simp only [Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        rw [ht',ha',h1]
        simp [bits,tag,first,second]
      · simp only [Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        rw [ht',ha',h2]
        simp [bits,tag,first,second]
      · simp only [Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        rw [ht',ha',h3]
        simp [bits,tag,first,second]
      · cases hb : readNat tail with
        | none => simp [hb] at h
        | some pair =>
          rcases pair with ⟨b,rest'⟩
          simp only [hb,Option.bind_some,Option.some.injEq,
            Prod.mk.injEq] at h
          rcases h with ⟨rfl,rfl⟩
          rw [ht',ha',readNat_sound tail b rest' hb,h4]
          simp [bits,tag,first,second,List.append_assoc]

theorem read_eq_some_iff (input : Bits) (g : FiniteGateCode) (tail : Bits) :
    read input = some (g,tail) ↔ input = bits g ++ tail := by
  constructor
  · exact read_sound input g tail
  · rintro rfl
    exact read_complete g tail

/-- A gate record is prefix-free, even when the two suffixes differ. -/
theorem prefix_unique (g h : FiniteGateCode) (s t : Bits)
    (he : bits g ++ s = bits h ++ t) : g = h ∧ s = t := by
  have hp := congrArg read he
  rw [read_complete,read_complete] at hp
  exact Prod.mk.inj (Option.some.inj hp)

theorem bits_injective : Function.Injective bits := by
  intro g h he
  exact (prefix_unique g h [] [] (by simpa only [List.append_nil] using he)).1

/-- Length of the exact serialized fields, before any machine-time claim. -/
theorem bits_length (g : FiniteGateCode) :
    (bits g).length = (2*(tag g).bits.length+1)+(2*(first g).bits.length+1)+
      match second g with
      | none => 0
      | some b => 2*b.bits.length+1 := by
  cases g <;> simp [bits,tag,first,second,natBits_length,Nat.add_assoc]

theorem read_unknown_tag (input : Bits) (t : ℕ) (rest : Bits)
    (h : readNat input = some (t,rest)) (ht : 5 ≤ t) : read input = none := by
  have h0 : t ≠ 0 := by omega
  have h1 : t ≠ 1 := by omega
  have h2 : t ≠ 2 := by omega
  have h3 : t ≠ 3 := by omega
  have h4 : t ≠ 4 := by omega
  unfold read
  rw [h]
  cases ha : readNat rest with
  | none => simp [ha]
  | some pair => rcases pair with ⟨a,tail⟩; simp [ha,h0,h1,h2,h3,h4]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGateRecord
