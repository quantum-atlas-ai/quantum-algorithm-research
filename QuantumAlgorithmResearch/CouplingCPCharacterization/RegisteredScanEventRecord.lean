import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanControlBits
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Classical records at an external quantum-action boundary. Gate records
retain their existing tags 0–4 and bytes. Tag 5 denotes measurement here and
6 denotes finish; these are not additional quantum gate constructors. The
word terminator's use of 5 belongs to a different parsing position. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanEventRecord
set_option autoImplicit false


inductive Code where
  | gate (g : FiniteGateCode)
  | measure (wire : ℕ)
  | finish
  deriving DecidableEq

def bits : Code → Bits
  | .gate g => RegisteredScanGateRecord.bits g
  | .measure wire => natBits 5 ++ natBits wire
  | .finish => natBits 6

/-- Silent controller steps have no external action record. -/
def ofEvent {N : ℕ} : RegisteredScanController.Event N → Option Code
  | .silent => none
  | .gate g => some (.gate g)
  | .measure w => some (.measure w.val)
  | .finish => some .finish

/-- A canonical prefix parser. Address legality and physical action are
separate obligations; the parsed wire here is a natural-number datum. -/
def read (input : Bits) : Option (Code × Bits) := do
  let (t,rest) ← readNat input
  if t < 5 then do
    let (g,tail) ← RegisteredScanGateRecord.read input
    some (.gate g,tail)
  else if t=5 then do
    let (wire,tail) ← readNat rest
    some (.measure wire,tail)
  else if t=6 then some (.finish,rest)
  else none

theorem read_complete (code : Code) (tail : Bits) :
    read (bits code++tail)=some (code,tail) := by
  cases code with
  | gate g =>
    cases g <;> simp [read,bits,RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,List.append_assoc,
      readNat_complete,RegisteredScanGateRecord.read]
  | measure wire => simp [read,bits,List.append_assoc,readNat_complete]
  | finish => simp [read,bits,readNat_complete]

/-- Successful parsing certifies the literal complete consumed prefix. -/
theorem read_sound (input : Bits) (code : Code) (tail : Bits)
    (h : read input=some (code,tail)) : input=bits code++tail := by
  unfold read at h
  cases ht : readNat input with
  | none => simp [ht] at h
  | some pair =>
    rcases pair with ⟨t,rest⟩
    simp only [ht,Option.bind_eq_bind,Option.bind_some] at h
    split_ifs at h with hlt h5 h6
    · cases hg : RegisteredScanGateRecord.read input with
      | none => simp [hg] at h
      | some pair =>
        rcases pair with ⟨g,last⟩
        simp only [hg,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact RegisteredScanGateRecord.read_sound input g last hg
    · cases hw : readNat rest with
      | none => simp [hw] at h
      | some pair =>
        rcases pair with ⟨wire,last⟩
        simp only [hw,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        rw [readNat_sound input t rest ht,readNat_sound rest wire last hw,h5]
        rfl
    · simp only [Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      rw [readNat_sound input t rest ht,h6]
      rfl

theorem read_eq_some_iff (input : Bits) (code : Code) (tail : Bits) :
    read input=some (code,tail) ↔ input=bits code++tail := by
  constructor
  · exact read_sound input code tail
  · rintro rfl
    exact read_complete code tail

theorem prefix_unique (a b : Code) (s t : Bits)
    (h : bits a++s=bits b++t) : a=b ∧ s=t := by
  have hp := congrArg read h
  rw [read_complete,read_complete] at hp
  exact Prod.mk.inj (Option.some.inj hp)

theorem bits_injective : Function.Injective bits := by
  intro a b h
  exact (prefix_unique a b [] [] (by simpa only [List.append_nil] using h)).1

theorem read_unknown_tag (input : Bits) (t : ℕ) (rest : Bits)
    (h : readNat input=some (t,rest)) (ht : 7≤t) : read input=none := by
  have h5 : ¬t<5 := by omega
  have h5' : t≠5 := by omega
  have h6 : t≠6 := by omega
  simp [read,h,h5,h5',h6]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanEventRecord
