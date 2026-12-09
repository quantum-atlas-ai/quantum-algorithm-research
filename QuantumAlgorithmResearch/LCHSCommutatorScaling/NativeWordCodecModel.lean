import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordSyntaxModel
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! A literal per-gate native codec. The parser never expands a compressed
instruction into multiple quantum gates. Header and terminator are explicit;
noncanonical naturals, unknown tags and trailing bytes are rejected. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

def readFields : ℕ → Bits → Option (List ℕ × Bits)
  | 0, input => some ([],input)
  | count+1, input => do
    let (value,rest) ← Qatlib.Concepts.BitWordCompiler.CanonicalCodec.readNat input
    let (values,tail) ← readFields count rest
    pure (value::values,tail)

def arity : ℕ → Option ℕ
  | 1 | 2 | 3 | 4 | 5 => some 1
  | 6 => some 2
  | 7 => some 5
  | 8 => some 3
  | 9 => some 4
  | 10 | 11 | 12 => some 0
  | _ => none

def fieldsOpcode : ℕ → List ℕ → Option Opcode
  | 1,[w] => some (.h w)
  | 2,[w] => some (.x w)
  | 3,[w] => some (.t w)
  | 4,[w] => some (.tdg w)
  | 5,[w] => some (.rzPi w)
  | 6,[c,target] => some (.cx c target)
  | 7,[j,c,s,d,a] =>
    if hj : j<2 then
      if a≤1 then some (.rotation ⟨j,hj⟩ c s d (a==1)) else none
    else none
  | 8,[j,w,a] =>
    if hj : j<2 then
      if ha : a<4 then some (.pauli ⟨j,hj⟩ w ⟨a,ha⟩) else none
    else none
  | 9,[a,b,c,inv] =>
    if ha : a<4 then
      if hb : b<4 then
        if hc : c<4 then
          if inv≤1 then some (.phase ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ (inv==1)) else none
        else none
      else none
    else none
  | 10,[] => some .mark
  | 11,[] => some .forward
  | 12,[] => some .backward
  | _,_ => none

/-- Fuel is the original available byte count plus one; every nonterminal
record consumes at least one bit. This is only a parser termination bound. -/
def parseOps : ℕ → Bits → Option (List Opcode)
  | 0,_ => none
  | fuel+1,input => do
    let (tag,rest) ← Qatlib.Concepts.BitWordCompiler.CanonicalCodec.readNat input
    if tag=0 then
      if rest=[] then some [] else none
    else do
      let count ← arity tag
      let (fields,tail) ← readFields count rest
      let op ← fieldsOpcode tag fields
      let ops ← parseOps fuel tail
      pure (op::ops)

def decode (input : Bits) : Option (ℕ × List Opcode) := do
  let (n,rest) ← Qatlib.Concepts.BitWordCompiler.CanonicalCodec.readNat input
  let ops ← parseOps (rest.length+1) rest
  pure (n,ops)

/-- Original unreduced numerical tapes, not rationally normalized replacements. -/
noncomputable def numericTapes (A Ω T E Z : BinaryRationalInput) : Fin 191 → Bits :=
  (RawSchedulePreparedWord.final A Ω T E Z).tapes

def payload (numeric : Fin 191 → Bits) (port : Fin 191) : ℕ :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (numeric port)

def phaseCode (numeric : Fin 191 → Bits) (port : Fin 191) : Fin 4 :=
  ⟨payload numeric port % 4,Nat.mod_lt _ (by decide)⟩

def rotationFrom (numeric : Fin 191 → Bits) (j : Fin 2) (inv : Bool) : Opcode :=
  .rotation j (payload numeric (if j=0 then 89 else 100))
    (payload numeric (if j=0 then 90 else 101))
    (payload numeric (if j=0 then 91 else 102)) inv

def phaseFrom (numeric : Fin 191 → Bits) (inv : Bool) : Opcode :=
  .phase (phaseCode numeric 123) (phaseCode numeric 124) (phaseCode numeric 125) inv

def expectedW {n : ℕ} (numeric : Fin 191 → Bits) (p q : Fin n → Fin 4) :
    List Opcode :=
  [rotationFrom numeric 0 true,rotationFrom numeric 1 true,phaseFrom numeric false] ++
    ((List.ofFn (fun i : Fin n => Opcode.pauli 1 (2+i.val) (q i))).reverse) ++
    ((List.ofFn (fun i : Fin n => Opcode.pauli 0 (2+i.val) (p i))).reverse) ++
    [rotationFrom numeric 1 false,rotationFrom numeric 0 false]

noncomputable def expectedOps (A Ω T E Z : BinaryRationalInput) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (rounds : ℕ) : List Opcode :=
  physicalAA (expectedW (numericTapes A Ω T E Z) p q) (source i₀) rounds

noncomputable def expectedOutput (A Ω T E Z : BinaryRationalInput) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (rounds : ℕ) : Bits :=
  encode n (expectedOps A Ω T E Z n p q i₀ rounds)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
