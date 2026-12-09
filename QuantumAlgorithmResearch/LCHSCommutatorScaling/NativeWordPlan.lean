import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordSyntaxModel
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! The one fixed emitter Plan concatenates the actual generated buffers into
the literal flat native word. No semantic opcode expansion occurs here. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

 theorem encodeBlock_append (first second : List Opcode) :
    encodeBlock (first++second)=encodeBlock first++encodeBlock second := by
  simp [encodeBlock]

 theorem encodeBlock_replicate_flatten (rounds : ℕ) (ops : List Opcode) :
    encodeBlock (List.replicate rounds ops).flatten=
      (List.replicate rounds (encodeBlock ops)).flatten := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
    simp only [List.replicate_succ,List.flatten_cons,encodeBlock_append,ih]

private theorem range_flatMap_const (rounds : ℕ) (bits : Bits) :
    (List.range rounds).flatMap (fun _ => bits)=(List.replicate rounds bits).flatten := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
    simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.replicate_succ',List.flatten_append,List.flatten_cons,
      List.flatten_nil,ih]

 theorem emit_appendCopies (params : List Bits) (k : ℕ) (counters : List ℕ)
    (indices : List ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit params k counters (appendCopies indices)=
      indices.flatMap (fun i => params.getD i []) := by
  induction indices with
  | nil => rfl
  | cons i indices ih => simp [appendCopies,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit,ih]

 theorem fixedPlan_emit (n : ℕ) (W src : List Opcode) (rounds k : ℕ)
    (counters : List ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit (planParameters n W src rounds) k counters fixedPlan=
      encode n (physicalAA W src rounds) := by
  simp only [encode,physicalAA,encodeBlock_append,encodeBlock_replicate_flatten]
  simp [fixedPlan,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.emit,emit_appendCopies,planParameters,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.value,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits,range_flatMap_const,List.append_assoc,encodeBlock]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
