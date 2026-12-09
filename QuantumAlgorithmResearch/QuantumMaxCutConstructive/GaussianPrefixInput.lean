import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! The existing eight-field controller parses its original Gaussian prefix
and leaves an arbitrary suffix forward on the actual reader. Every read,
re-emission, binary-value drain and local reset is charged on the whole input.
No new controller, codec slice, or prefilled suffix bank is introduced. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPrefixInput
abbrev Slot := PaidGaussianInput.Slot
abbrev Label := PaidGaussianInput.Label
abbrev Local := PaidGaussianInput.Local
abbrev Config := PaidGaussianInput.Config
abbrev program := PaidGaussianInput.program
abbrev rawSlot : Slot := PaidGaussianInput.rawSlot
abbrev readerSlot : Slot := .reader
abbrev realSlot : Slot := PaidGaussianInput.realSlot
abbrev imagSlot : Slot := PaidGaussianInput.imagSlot
open PaidGaussianInput (state quad start_call field_call)

def fieldsInput (a b c d e f g h : ℕ) (tail : Bits) : Bits :=
 natBits a++(natBits b++(natBits c++(natBits d++(natBits e++(natBits f++(natBits g++(natBits h++tail)))))))
def input (z : RedundantCayley.Gaussian) (tail : Bits) := GaussianCodec.encode z++tail
def initial (z : RedundantCayley.Gaussian) (tail : Bits) : Config := TM2.init rawSlot (input z tail).reverse
def finalState (z : RedundantCayley.Gaussian) (tail : Bits) : Slot→Bits :=
 state [] tail [] (RedundantGridTable.encode z.1).reverse (RedundantGridTable.encode z.2).reverse
def budget (z : RedundantCayley.Gaussian) (tail : Bits) := 10000*(1+(input z tail).length)^2

theorem source_exec_fields (a b c d e f g h : ℕ) (tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot (fieldsInput a b c d e f g h tail).reverse)
      ⟨none, default, state [] tail [] (quad a b c d).reverse (quad e f g h).reverse⟩
      (10000 * (1 + (fieldsInput a b c d e f g h tail).length) ^ 2) := by
  let W := (fieldsInput a b c d e f g h tail).length
  let P := (1 + W) ^ 2
  let T8 : Bits := tail
  let T7 := natBits h ++ T8
  let T6 := natBits g ++ T7
  let T5 := natBits f ++ T6
  let T4 := natBits e ++ T5
  let T3 := natBits d ++ T4
  let T2 := natBits c ++ T3
  let T1 := natBits b ++ T2
  let R1 := (natBits a).reverse
  let R2 := (natBits b).reverse ++ R1
  let R3 := (natBits c).reverse ++ R2
  let R4 := (natBits d).reverse ++ R3
  let I1 := (natBits e).reverse
  let I2 := (natBits f).reverse ++ I1
  let I3 := (natBits g).reverse ++ I2
  let I4 := (natBits h).reverse ++ I3
  have e0 := start_call (fieldsInput a b c d e f g h tail)
  have e1 := field_call 0 a T1 [] [] W
    (by simp [W, fieldsInput, T1, T2, T3, T4, T5, T6, T7, T8])
    (by simp only [W, fieldsInput, List.length_append, natBits_length]; omega)
  have e2 := field_call 1 b T2 R1 [] W
    (by simp [W, fieldsInput, T2, T3, T4, T5, T6, T7, T8, R1] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length]; omega)
  have e3 := field_call 2 c T3 R2 [] W
    (by simp [W, fieldsInput, T3, T4, T5, T6, T7, T8, R2, R1] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length]; omega)
  have e4 := field_call 3 d T4 R3 [] W
    (by simp [W, fieldsInput, T4, T5, T6, T7, T8, R3, R2, R1] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length]; omega)
  have e5 := field_call 4 e T5 R4 [] W
    (by simp [W, fieldsInput, T5, T6, T7, T8] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length]; omega)
  have e6 := field_call 5 f T6 R4 I1 W
    (by simp [W, fieldsInput, T6, T7, T8, I1] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length]; omega)
  have e7 := field_call 6 g T7 R4 I2 W
    (by simp [W, fieldsInput, T7, T8, I2, I1] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length]; omega)
  have e8 := field_call 7 h T8 R4 I3 W
    (by simp [W, fieldsInput, T8, I3, I2, I1] ; omega)
    (by simp only [W, fieldsInput, List.length_append, natBits_length]; omega)
  have e9 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, state [] tail [] R4 I4⟩
      ⟨none, default, state [] tail [] R4 I4⟩ 1 := ⟨1, rfl, le_rfl⟩
  have e01 := e0.trans (by
    simpa [fieldsInput, T1, T2, T3, T4, T5, T6, T7, T8, PaidGaussianInput.afterField] using e1)
  have e02 := e01.trans (by
    simpa [T1, T2, T3, T4, T5, T6, T7, T8, R1, PaidGaussianInput.afterField] using e2)
  have e03 := e02.trans (by
    simpa [T2, T3, T4, T5, T6, T7, T8, R2, R1, PaidGaussianInput.afterField] using e3)
  have e04 := e03.trans (by
    simpa [T3, T4, T5, T6, T7, T8, R3, R2, R1, PaidGaussianInput.afterField] using e4)
  have e05 := e04.trans (by
    simpa [T4, T5, T6, T7, T8, R4, R3, R2, R1, PaidGaussianInput.afterField] using e5)
  have e06 := e05.trans (by
    simpa [T5, T6, T7, T8, R4, R3, R2, R1, I1, PaidGaussianInput.afterField] using e6)
  have e07 := e06.trans (by
    simpa [T6, T7, T8, R4, R3, R2, R1, I2, I1, PaidGaussianInput.afterField] using e7)
  have e08 := e07.trans (by
    simpa [T7, T8, R4, R3, R2, R1, I3, I2, I1, PaidGaussianInput.afterField] using e8)
  have ee := e08.trans (by
    simpa [T8, R4, R3, R2, R1, I4, I3, I2, I1, PaidGaussianInput.afterField] using e9)
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _
    ⟨none, default, state [] tail [] R4 I4⟩ _ at ee
  have hf : state [] tail [] R4 I4 = state [] tail [] (quad a b c d).reverse (quad e f g h).reverse := by
    simp only [R4, R3, R2, R1, I4, I3, I2, I1, quad, List.reverse_append, List.append_assoc]
  rw [hf] at ee
  apply ee.mono
  change 20 * P + 600 * P + 600 * P + 600 * P + 600 * P + 600 * P + 600 * P + 600 * P + 600 * P + 1 ≤ 10000 * P
  have hP : 1 ≤ P := Nat.one_le_pow 2 _ (by omega)
  omega

theorem source_exec (z : RedundantCayley.Gaussian) (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial z tail) ⟨none,default,finalState z tail⟩ (budget z tail) := by
 simpa only [initial,input,finalState,budget,GaussianCodec.encode,RedundantGridTable.encode,
  fieldsInput,quad,List.append_assoc] using source_exec_fields
  z.1.num.1 z.1.num.2 z.1.den.1 z.1.den.2 z.2.num.1 z.2.num.2 z.2.den.1 z.2.den.2 tail

theorem initial_state (z : RedundantCayley.Gaussian) (tail : Bits) :
 (initial z tail).stk=Function.update (fun _=>[]) rawSlot (input z tail).reverse := rfl
theorem reader_output (z : RedundantCayley.Gaussian) (tail : Bits) : finalState z tail readerSlot=tail := rfl
theorem real_output (z : RedundantCayley.Gaussian) (tail : Bits) :
 finalState z tail realSlot=(RedundantGridTable.encode z.1).reverse := rfl
theorem imag_output (z : RedundantCayley.Gaussian) (tail : Bits) :
 finalState z tail imagSlot=(RedundantGridTable.encode z.2).reverse := rfl
theorem budget_bound (z : RedundantCayley.Gaussian) (tail : Bits) :
 budget z tail≤10000*(1+(GaussianCodec.encode z++tail).length)^2:=le_rfl
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPrefixInput
