import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordSyntaxModel
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Pure byte-builder source order. These list identities make no assumption
about a machine trace and preserve every one of the fifteen Toffoli positions. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

def reverseFlips {n : ℕ} (i₀ : Reg n) : List Opcode := (sourceFlips i₀).reverse

def descendingX (m : ℕ) : List Opcode := (List.range m).reverse.map Opcode.x

def upStages (m : ℕ) : List Opcode :=
  (List.range (m-1)).flatMap (fun j => (andStage m j).map Opcode.adjoint)

def downStages (m : ℕ) : List Opcode :=
  (List.range (m-1)).reverse.flatMap (fun j => (andStage m j).reverse)

/-- The emitted product-order source stream, including both data-flip
directions and the exact three-gate sign correction. -/
theorem source_expanded (n : ℕ) (i₀ : Reg n) :
    let m := 2+n
    source i₀=reverseFlips i₀ ++ [.x m,.rzPi m,.x m] ++
      descendingX m ++ upStages m ++ [.rzPi (2*m-2)] ++ downStages m ++
      descendingX m ++ reverseFlips i₀ := by
  have h0 : 2+n≠0 := by omega
  have h1 : 2+n≠1 := by omega
  simp only [source,zeroReflectionSteps,if_neg h0,if_neg h1,
    List.reverse_append,List.reverse_cons,List.nil_append,
    adjoint,List.map_reverse,List.reverse_reverse,
    andSteps,List.map_flatMap,List.reverse_flatMap,Function.comp_def,
    reverseFlips,descendingX,upStages,downStages,List.append_assoc,List.cons_append]

/-- Upward loop: increasing stage order, adjoint each of its fifteen gates. -/
theorem up_toffoli (a b target : ℕ) :
    (toffoli a b target).map Opcode.adjoint=
      [.h target,.cx b target,.t target,.cx a target,.tdg target,
       .cx b target,.t target,.cx a target,.tdg b,.tdg target,.h target,
       .cx a b,.tdg a,.t b,.cx a b] := rfl

/-- Downward loop: descending stage order, reverse its fifteen positions. -/
theorem down_toffoli (a b target : ℕ) :
    (toffoli a b target).reverse=
      [.cx a b,.tdg b,.t a,.cx a b,.h target,.t target,.t b,
       .cx a target,.tdg target,.cx b target,.t target,.cx a target,
       .tdg target,.cx b target,.h target] := rfl

/-- Reversing an axis field reverses the pair order as well as the wire order. -/
theorem pauliBits_reverse {n : ℕ} (p : Fin n → Fin 4) :
    (pauliBits p).reverse=(List.ofFn p).reverse.flatMap
      (fun a => [a.val.testBit 1,a.val.testBit 0]) := by
  simp only [pauliBits,List.reverse_flatMap,Function.comp_def,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
