import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
/-! Execution of the fixed two-pass copying program, measured in its actual
single-bit stack instructions. The preserved input and copied output are both
present at halt, and scratch is empty. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped BigOperators

private def copyConfig (pc : Fin 9) (xs ys zs : List Bool) : BitStackConfig 9 3 :=
  ⟨pc, ![xs, ys, zs]⟩

private theorem copy_update_zero (xs ys zs ws : List Bool) :
    Function.update ![xs, ys, zs] (0 : Fin 3) ws = ![ws, ys, zs] := by
  funext i
  fin_cases i <;> simp

private theorem copy_update_one (xs ys zs ws : List Bool) :
    Function.update ![xs, ys, zs] (1 : Fin 3) ws = ![xs, ws, zs] := by
  funext i
  fin_cases i <;> simp

private theorem copy_update_two (xs ys zs ws : List Bool) :
    Function.update ![xs, ys, zs] (2 : Fin 3) ws = ![xs, ys, ws] := by
  funext i
  fin_cases i <;> simp

private theorem copy_run_add (m n : ℕ) (x : BitStackConfig 9 3) :
    bitStackRun binaryCopyProgram (m + n) x =
      bitStackRun binaryCopyProgram m (bitStackRun binaryCopyProgram n x) :=
  Function.iterate_add_apply _ m n x

private theorem copy_first_bit (b : Bool) (xs ys zs : List Bool) :
    bitStackRun binaryCopyProgram 2 (copyConfig 0 (b :: xs) ys zs) =
      copyConfig 0 xs ys (b :: zs) := by
  cases b <;>
    simp [bitStackRun, Function.iterate_succ_apply, copyConfig, bitStackStep,
      binaryCopyProgram, copy_update_zero, copy_update_two]

private theorem copy_second_bit (b : Bool) (xs ys zs : List Bool) :
    bitStackRun binaryCopyProgram 3 (copyConfig 3 xs ys (b :: zs)) =
      copyConfig 3 (b :: xs) (b :: ys) zs := by
  cases b <;>
    simp [bitStackRun, Function.iterate_succ_apply, copyConfig, bitStackStep,
      binaryCopyProgram, copy_update_zero, copy_update_one, copy_update_two]

private theorem copy_first_pass (xs ys zs : List Bool) :
    bitStackRun binaryCopyProgram (2 * xs.length + 1) (copyConfig 0 xs ys zs) =
      copyConfig 3 [] ys (xs.reverse ++ zs) := by
  induction xs generalizing ys zs with
  | nil => simp [bitStackRun, copyConfig, bitStackStep, binaryCopyProgram]
  | cons b xs ih =>
    have ht : 2 * (b :: xs).length + 1 = (2 * xs.length + 1) + 2 := by
      simp only [List.length_cons]
      omega
    rw [ht, copy_run_add, copy_first_bit, ih]
    simp [List.reverse_cons, List.append_assoc]

private theorem copy_second_pass (xs ys zs : List Bool) :
    bitStackRun binaryCopyProgram (3 * xs.length + 1) (copyConfig 3 ys zs xs) =
      copyConfig 8 (xs.reverse ++ ys) (xs.reverse ++ zs) [] := by
  induction xs generalizing ys zs with
  | nil => simp [bitStackRun, copyConfig, bitStackStep, binaryCopyProgram]
  | cons b xs ih =>
    have ht : 3 * (b :: xs).length + 1 = (3 * xs.length + 1) + 3 := by
      simp only [List.length_cons]
      omega
    rw [ht, copy_run_add, copy_second_bit, ih]
    simp [List.reverse_cons, List.append_assoc]

private theorem copy_stored_update (x : BitStackConfig 9 3) (pc : Fin 9)
    (i : Fin 3) (bs : List Bool) :
    bitStackStoredBits (⟨pc, Function.update x.tapes i bs⟩ : BitStackConfig 9 3) +
        (x.tapes i).length = bitStackStoredBits x + bs.length := by
  fin_cases i <;> simp [bitStackStoredBits, Fin.sum_univ_succ] <;> omega

private theorem copy_step_stored (x : BitStackConfig 9 3) :
    bitStackStoredBits (bitStackStep binaryCopyProgram x) ≤ bitStackStoredBits x + 1 := by
  cases h : binaryCopyProgram x.pc with
  | halt => simp [bitStackStep, h]
  | push i b next =>
    have he := copy_stored_update x next i (b :: x.tapes i)
    simp only [List.length_cons] at he
    simp only [bitStackStep, h]
    omega
  | pop i empty zero one =>
    cases ht : x.tapes i with
    | nil => simp [bitStackStep, h, ht, bitStackStoredBits]
    | cons b tail =>
      have he := copy_stored_update x (if b then one else zero) i tail
      rw [ht, List.length_cons] at he
      simp only [bitStackStep, h, ht]
      omega

private theorem copy_run_stored (x : BitStackConfig 9 3) (k : ℕ) :
    bitStackStoredBits (bitStackRun binaryCopyProgram k x) ≤ bitStackStoredBits x + k := by
  induction k with
  | zero => simp [bitStackRun]
  | succ k ih =>
    have hs := copy_step_stored (bitStackRun binaryCopyProgram k x)
    have hh := Nat.add_le_add_right ih 1
    simpa only [bitStackRun, Function.iterate_succ_apply', Nat.add_assoc] using hs.trans hh

/-- G47: the nine-state program has copied and restored arbitrary input bits
after the stated primitive transitions, with a uniform space bound. -/
theorem binary_stack_copy_execution (bits : List Bool) :
    bitStackRun binaryCopyProgram (5 * bits.length + 2) (binaryCopyInput bits) =
      binaryCopyOutput bits ∧
    binaryCopyProgram (binaryCopyOutput bits).pc = BitStackInstruction.halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryCopyProgram (5 * bits.length + 2 + extra) (binaryCopyInput bits) =
        binaryCopyOutput bits) ∧
    (∀ k : ℕ, k ≤ 5 * bits.length + 2 →
      bitStackStoredBits (bitStackRun binaryCopyProgram k (binaryCopyInput bits)) ≤
        6 * bits.length + 2) := by
  have hexec : bitStackRun binaryCopyProgram (5 * bits.length + 2)
      (binaryCopyInput bits) = binaryCopyOutput bits := by
    change bitStackRun binaryCopyProgram (5 * bits.length + 2)
      (copyConfig 0 bits [] []) = copyConfig 8 bits bits []
    have ht : 5 * bits.length + 2 = (3 * bits.length + 1) + (2 * bits.length + 1) := by
      omega
    rw [ht, copy_run_add, copy_first_pass]
    simpa only [List.append_nil, List.length_reverse, List.reverse_reverse] using
      copy_second_pass bits.reverse [] []
  have hhalt : bitStackStep binaryCopyProgram (binaryCopyOutput bits) =
      binaryCopyOutput bits := rfl
  refine ⟨hexec, rfl, ?_, ?_⟩
  · intro extra
    rw [Nat.add_comm (5 * bits.length + 2) extra, copy_run_add, hexec]
    exact Function.iterate_fixed hhalt extra
  · intro k hk
    have hb := copy_run_stored (binaryCopyInput bits) k
    have hinit : bitStackStoredBits (binaryCopyInput bits) = bits.length := by
      simp [bitStackStoredBits, binaryCopyInput, Fin.sum_univ_succ]
    rw [hinit] at hb
    omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling
