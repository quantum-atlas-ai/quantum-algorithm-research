import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSigned
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTM2
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! The existing 106-state signed subtraction, with its actual TM2 boot,
first halt and sweep fees retained. This is a physical core, not a codec API.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCanonicalIntegerDifferenceModel
open QuantumAlgorithmResearch.LCHSCommutatorScaling

abbrev Label := BitStackTM2.Label 106
abbrev Local := BitStackTM2.Local
def program := BitStackTM2.program binarySignedArithmeticProgram (1 : Fin 106)
def input (r t : ℕ) := binarySignedArithmeticInput true false false r.bits t.bits
def output (z : ℤ) : Fin 8 → Bits := (binarySignedArithmeticOutput z).tapes
def width (r t : ℕ) : ℕ := r.bits.length + t.bits.length
def height (r t : ℕ) : ℕ := 13 * width r t + 24
def fuel (r t : ℕ) : ℕ := binarySignedArithmeticBudget r.bits t.bits
def budget (r t : ℕ) : ℕ := (fuel r t + 2) * (2 * height r t + 5)

theorem execution (r t : ℕ) :
    ∃ v : Local, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (BitStackTM2.boot (input r t))
      ⟨none, v, output ((r : ℤ) - t)⟩ (budget r t) := by
  have h := binary_stack_signed_arithmetic_execution true false false r.bits t.bits
  simp only [binarySignedValue, Bool.false_eq_true, if_false, if_true, binary_lsb_value_bits] at h
  obtain ⟨he, _, _, _, _, _, hh, _, _, hs⟩ := h
  obtain ⟨j, v, hj, _, _, hr, _, _, _, hc, _, _⟩ := BitStackTM2.first_stop_execution
    106 8 binarySignedArithmeticProgram 1 (input r t).tapes (fuel r t) (height r t) hh hs
  have he' : bitStackRun binarySignedArithmeticProgram (fuel r t)
      (⟨1, (input r t).tapes⟩ : BitStackConfig 106 8) = binarySignedArithmeticOutput ((r : ℤ) - t) := he
  refine ⟨v, j + 2, ?_, ?_⟩
  · rw [he'] at hr
    exact hr
  · exact hc.trans (Nat.mul_le_mul_right _ (by omega))

theorem magnitude_length_bound (r t : ℕ) : (((r : ℤ) - t).natAbs.bits).length ≤ height r t := by
  have h := binary_stack_signed_arithmetic_execution true false false r.bits t.bits
  simp only [binarySignedValue, Bool.false_eq_true, if_false, if_true, binary_lsb_value_bits] at h
  obtain ⟨he, _, _, _, _, _, _, _, _, hs⟩ := h
  have hh := hs (fuel r t) le_rfl
  unfold fuel at hh
  rw [he] at hh
  simp only [bitStackStoredBits, binarySignedArithmeticOutput] at hh
  have hk : (decide ((r : ℤ) - t < 0) :: ((r : ℤ) - t).natAbs.bits).length ≤
      ∑ i : Fin 8, ((binarySignedArithmeticOutput ((r : ℤ) - t)).tapes i).length := by
    exact Finset.single_le_sum
      (f := fun i : Fin 8 => ((binarySignedArithmeticOutput ((r : ℤ) - t)).tapes i).length)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ (5 : Fin 8))
  change (decide ((r : ℤ) - t < 0) :: ((r : ℤ) - t).natAbs.bits).length ≤ _ at hk
  have hout := hk.trans hh
  simp only [List.length_cons] at hout
  unfold height width
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCanonicalIntegerDifferenceModel
