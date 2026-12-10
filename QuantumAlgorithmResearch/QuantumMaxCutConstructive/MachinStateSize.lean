import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateFrontend
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! Polynomial size of the exact unreduced Machin trajectory.

The bound concerns the original `atan` accumulator's four stored fields and
the actual framed state codec.  Rational interpretation and normalization do
not enter the proof.  These sizes support paid runtime-loop trajectory fees.
-/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.MachinStateSize
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def encodeState (s : RedundantMachinRecurrence.State) : Bits :=
  PaidMachinStateFrontend.input s.power s.odd s.negative s.acc
def encodeExpected (v L : ℕ) (hv : 0 < v) : Bits :=
  encodeState (RedundantMachinRecurrence.expected v L hv)
def termLengthBound (b L : ℕ) : ℕ := 2 * b * (2 * L + 1) + 4 * L + 7
def accBound (b L : ℕ) : ℕ := (b + 4) * L ^ 2 + 3 * L
def lengthBound (b L : ℕ) : ℕ :=
  3 * termLengthBound b L + 1 + (8 * accBound b L + 12)

theorem power_bits_bound {v b : ℕ} (hvb : v ≤ 2 ^ b) (L : ℕ) :
    (v ^ (2 * L + 1)).bits.length ≤ b * (2 * L + 1) + 1 := by
  have hp := Nat.pow_le_pow_left hvb (2 * L + 1)
  rw [← Nat.pow_mul] at hp
  rw [Nat.size_eq_bits_len]
  exact (Nat.size_le_size hp).trans_eq Nat.size_pow

theorem term_length_bound {v b : ℕ} (hvb : v ≤ 2 ^ b) (L : ℕ) (negative : Bool) :
    (PaidMachinTerm.input (v ^ (2 * L + 1)) (2 * L + 1) negative).length ≤
      termLengthBound b L := by
  have hp := power_bits_bound hvb L
  have ho := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (2 * L + 1)
  simp only [PaidMachinTerm.input, List.length_append, List.length_singleton, natBits_length]
  unfold termLengthBound
  nlinarith only [hp, ho]

theorem acc_bound {v b : ℕ} (hvb : v ≤ 2 ^ b) (L : ℕ) :
    Bound (accBound b L) (RedundantCayley.atan (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat v)) L) := by
  have h1 : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound 0 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (by decide)
  have hv : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat v) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound hvb
  have h := RedundantCayley.atan_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div_bound h1 hv) L
  simpa only [accBound, RedundantCayley.atanBudget, zero_add, Nat.add_assoc] using h

theorem framed_length_bound (bits : Bits) : (framed bits).length ≤ 3 * bits.length + 1 := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le bits.length
  simp only [framed, List.length_append, natBits_length]
  omega

theorem length_bound {v b : ℕ} (hv : 0 < v) (hvb : v ≤ 2 ^ b) (L : ℕ) :
    (encodeExpected v L hv).length ≤ lengthBound b L := by
  have ht := term_length_bound hvb L (RedundantMachinRecurrence.parity L)
  have hf := framed_length_bound
    (PaidMachinTerm.input (v ^ (2 * L + 1)) (2 * L + 1) (RedundantMachinRecurrence.parity L))
  have ha := RedundantGridTable.encode_length (acc_bound hvb L)
  change (framed (PaidMachinTerm.input (v ^ (2 * L + 1)) (2 * L + 1)
    (RedundantMachinRecurrence.parity L)) ++
      RedundantGridTable.encode (RedundantCayley.atan (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat v)) L)).length ≤ _
  rw [List.length_append]
  unfold lengthBound
  omega

theorem lengthBound_closed_form (b L : ℕ) :
    lengthBound b L = 8 * (b + 4) * L ^ 2 + 12 * b * L + 6 * b + 36 * L + 34 := by
  unfold lengthBound termLengthBound accBound
  ring

theorem mono_L (b : ℕ) {j L : ℕ} (hj : j ≤ L) : lengthBound b j ≤ lengthBound b L := by
  have hq := Nat.mul_le_mul_left (8 * (b + 4)) (Nat.pow_le_pow_left hj 2)
  have hl := Nat.mul_le_mul_left (12 * b) hj
  rw [lengthBound_closed_form, lengthBound_closed_form]
  omega

theorem one_le_lengthBound (b L : ℕ) : 1 ≤ lengthBound b L := by
  rw [lengthBound_closed_form]
  omega

theorem trajectory_length_bound {v b : ℕ} (hv : 0 < v) (hvb : v ≤ 2 ^ b)
    {j L : ℕ} (hj : j ≤ L) : (encodeExpected v j hv).length ≤ lengthBound b L :=
  (length_bound hv hvb j).trans (mono_L b hj)

theorem run_length_bound {v b : ℕ} (hv : 0 < v) (hvb : v ≤ 2 ^ b) (L : ℕ) :
    (encodeState (RedundantMachinRecurrence.run v hv L)).length ≤ lengthBound b L := by
  rw [RedundantMachinRecurrence.run_eq_expected]
  exact length_bound hv hvb L

theorem run_trajectory_length_bound {v b : ℕ} (hv : 0 < v) (hvb : v ≤ 2 ^ b)
    {j L : ℕ} (hj : j ≤ L) :
    (encodeState (RedundantMachinRecurrence.run v hv j)).length ≤ lengthBound b L :=
  (run_length_bound hv hvb j).trans (mono_L b hj)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.MachinStateSize
