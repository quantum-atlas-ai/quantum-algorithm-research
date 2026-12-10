import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.FramedBinaryAddition
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGridDataSize
import Mathlib.Data.Nat.Size
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.RationalDataSize
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Paid addition on the actual grid's normalized numerator magnitudes

The input contains the two separately framed canonical magnitude bit strings.
The bound is inherited from the actual certified table, without a caller field
size certificate. This is addition of numerator magnitudes, not rational
addition, and it does not charge generation of the input table itself.
-/

set_option autoImplicit false
open Turing

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FramedGridMagnitudeAddition

/-- Includes the exact power-of-two boundary, whose representation needs b+1 bits. -/
theorem bits_length {n b : ℕ} (h : n ≤ 2 ^ b) : n.bits.length ≤ b + 1 := by
  rw [Nat.size_eq_bits_len]
  exact (Nat.size_le_size h).trans_eq Nat.size_pow

/-- One machine is uniform in the rationals and their proven normalized-field budgets. -/
theorem bounded_numerators :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
      ∀ (b d : ℕ) (x y : ℚ), Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound b x → Qatlib.Concepts.FinitePrecision.ComputableInput.RationalDataSize.Bound d y →
      ∃ result : Bits,
        Runs M (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input x.num.natAbs.bits y.num.natAbs.bits) result
          (c * (b + d + 3) ^ 2) (c * (b + d + 3) ^ 2) ∧
        binaryValue result = x.num.natAbs + y.num.natAbs ∧ result.length ≤ b + d + 3 := by
  obtain ⟨q, c, M, hc, hM⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.raw_adder
  refine ⟨q, c, M, hc, ?_⟩
  intro b d x y hx hy
  obtain ⟨result, hr, hv, hl⟩ := hM x.num.natAbs.bits y.num.natAbs.bits
  have hxlen := bits_length hx.1
  have hylen := bits_length hy.1
  have hlen : x.num.natAbs.bits.length + y.num.natAbs.bits.length + 1 ≤ b + d + 3 := by omega
  have hb := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen 2)
  refine ⟨result, runs_mono hr hb hb, ?_, hl.trans hlen⟩
  simpa only [binaryValue_bits] using hv

/-- A real consumer of the q-polynomial actual grid-field bound. The same raw
machine adds the real and imaginary normalized numerator magnitudes of any
entry once their framed bit strings are provided. No caller size witness. -/
theorem certified_numerators :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2),
      let z := PellGridTable.certifiedTable k i u v
      let B := PellGridDataSize.gridPolynomial (PellGateParameters.denominator k)
      ∃ result : Bits,
        Runs M (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input z.1.num.natAbs.bits z.2.num.natAbs.bits) result
          (c * (2 * B + 3) ^ 2) (c * (2 * B + 3) ^ 2) ∧
        binaryValue result = z.1.num.natAbs + z.2.num.natAbs ∧ result.length ≤ 2 * B + 3 := by
  obtain ⟨q, c, M, hc, hM⟩ := bounded_numerators
  refine ⟨q, c, M, hc, ?_⟩
  intro k i u v z B
  have h := PellGridDataSize.certified_bound k i u v
  simpa only [two_mul] using hM B B z.1 z.2 h.1 h.2

/-- Concrete input size on those actual fields, including both delimiters. -/
theorem certified_input_length (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2) :
    let z := PellGridTable.certifiedTable k i u v
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input z.1.num.natAbs.bits z.2.num.natAbs.bits).length ≤
      4 * PellGridDataSize.gridPolynomial (PellGateParameters.denominator k) + 6 := by
  intro z
  rw [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input_length]
  have h := PellGridDataSize.certified_bound k i u v
  have hr := bits_length h.1.1
  have hi := bits_length h.2.1
  dsimp only [z]
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FramedGridMagnitudeAddition
