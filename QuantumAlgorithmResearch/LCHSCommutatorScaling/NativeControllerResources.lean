import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerModel
import Mathlib.Data.Nat.Size
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Small reusable resource lemmas for the concrete controller route.
These do not prove execution, the complete controller specification, or a
simplified whole-controller exponent. They justify using one maximal-round
budget for every actually sampled round, including the zero-bit window.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerResources


theorem bits_length_mono {r s : ℕ} (h : r ≤ s) : r.bits.length ≤ s.bits.length := by
  simpa only [Nat.size_eq_bits_len] using Nat.size_le_size h

theorem framed_length_mono {xs ys : List Bool} (h : xs.length ≤ ys.length) :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed xs).length ≤ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed ys).length := by
  have hb := bits_length_mono h
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed, List.length_append, natBits_length]
  omega

theorem combinedInput_length_mono (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) {r s : ℕ} (h : r ≤ s) :
    (NativeWord.combinedInput A Ω T E Z n p q i₀ r).length ≤
      (NativeWord.combinedInput A Ω T E Z n p q i₀ s).length := by
  have hb := framed_length_mono (bits_length_mono h)
  simp only [NativeWord.combinedInput, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_nil]
  omega

theorem budget_mono (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) {r s : ℕ} (h : r ≤ s) :
    NativeWord.budgetParameter A Ω T E Z n p q i₀ r ≤
      NativeWord.budgetParameter A Ω T E Z n p q i₀ s := by
  have hi := combinedInput_length_mono A Ω T E Z n p q i₀ h
  dsimp only [NativeWord.budgetParameter]
  apply Nat.add_le_add
  · omega
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))

theorem sampled_budget_le (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (w r : ℕ) (h : r < 2 ^ w) :
    NativeWord.budgetParameter A Ω T E Z n p q i₀ r ≤
      NativeWord.budgetParameter A Ω T E Z n p q i₀ (2 ^ w - 1) := by
  apply budget_mono A Ω T E Z n p q i₀
  omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerResources
