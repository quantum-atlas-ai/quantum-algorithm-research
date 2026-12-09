import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordCodecModel
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Prefix parsing of the actual flat native format. Each decoded record is
one opcode; parsing performs no quantum-gate expansion. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

 theorem readFields_complete (values : List ℕ) (tail : Bits) :
    readFields values.length (values.flatMap Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits ++ tail)=
      some (values,tail) := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    simp [readFields,List.append_assoc,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.readNat_complete,ih]

 theorem encodeOpcode_length_pos (op : Opcode) : 0<(encodeOpcode op).length := by
  cases op <;> simp [encodeOpcode,Opcode.fields,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits]

 theorem encodeBlock_length (ops : List Opcode) : ops.length≤(encodeBlock ops).length := by
  induction ops with
  | nil => simp [encodeBlock]
  | cons op ops ih =>
    have hp := encodeOpcode_length_pos op
    simp only [encodeBlock,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

private theorem fin_two_le (j : Fin 2) : j.val≤1 := by omega
private theorem flag_le (b : Bool) : (if b then 1 else 0 : ℕ)≤1 := by
  cases b <;> decide
private theorem flag_roundtrip (b : Bool) : ((if b then 1 else 0 : ℕ)==1)=b := by
  cases b <;> rfl
private theorem readNat_natBits (n : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.readNat (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits n)=some (n,[]) := by
  simpa using Qatlib.Concepts.BitWordCompiler.CanonicalCodec.readNat_complete n []

 theorem parseOps_cons (op : Opcode) (fuel : ℕ) (tail : Bits) :
    parseOps (fuel+1) (encodeOpcode op ++ tail)=
      (parseOps fuel tail).map (fun ops => op::ops) := by
  cases op <;>
    simp [encodeOpcode,Opcode.fields,List.append_assoc,parseOps,readFields,
      arity,fieldsOpcode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.readNat_complete,fin_two_le,
      flag_le,flag_roundtrip,Option.map_eq_bind]

 theorem parseOps_complete (ops : List Opcode) (fuel : ℕ)
    (hfuel : ops.length+1≤fuel) :
    parseOps fuel (encodeBlock ops ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0)=some ops := by
  induction ops generalizing fuel with
  | nil =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel => simp [encodeBlock,parseOps,readNat_natBits]
  | cons op ops ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hf : ops.length+1≤fuel := by simp only [List.length_cons] at hfuel; omega
      rw [show encodeBlock (op::ops)=encodeOpcode op ++ encodeBlock ops from rfl,
        List.append_assoc,parseOps_cons,ih fuel hf]
      rfl

 theorem decode_encode (n : ℕ) (ops : List Opcode) :
    decode (encode n ops)=some (n,ops) := by
  have hlen := encodeBlock_length ops
  have hp := parseOps_complete ops
    ((encodeBlock ops).length+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0).length+1) (by omega)
  simp [decode,encode,header,List.append_assoc,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.readNat_complete,hp]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
