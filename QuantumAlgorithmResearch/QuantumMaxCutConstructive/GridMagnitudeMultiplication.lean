import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FramedBinaryMultiplication
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FramedGridMagnitudeAddition
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.FramedBinaryAddition
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual grid numerator magnitudes are multiplied by the same paid raw machine.
The framed input fields are given, and the result is raw little-endian. This
is not rational multiplication, canonical serialization, or table generation. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GridMagnitudeMultiplication

theorem certified_numerators :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2),
      let z := PellGridTable.certifiedTable k i u v
      let B := PellGridDataSize.gridPolynomial (PellGateParameters.denominator k)
      ∃ result : Bits,
        Runs M (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input z.1.num.natAbs.bits z.2.num.natAbs.bits) result
          (c * (2 * B + 3) ^ 3) (c * (2 * B + 3) ^ 3) ∧
        binaryValue result = z.1.num.natAbs * z.2.num.natAbs ∧ result.length ≤ 3 * B + 3 := by
  obtain ⟨q, c, M, hc, hM⟩ := FramedBinaryMultiplication.raw_multiplier
  refine ⟨q, c, M, hc, ?_⟩
  intro k i u v z B
  obtain ⟨result, hr, hv, hl⟩ := hM z.1.num.natAbs.bits z.2.num.natAbs.bits
  have h := PellGridDataSize.certified_bound k i u v
  have ha : z.1.num.natAbs.bits.length ≤ B + 1 := FramedGridMagnitudeAddition.bits_length h.1.1
  have hb : z.2.num.natAbs.bits.length ≤ B + 1 := FramedGridMagnitudeAddition.bits_length h.2.1
  have hn : z.1.num.natAbs.bits.length + z.2.num.natAbs.bits.length + 1 ≤ 2 * B + 3 := by omega
  have hcost := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hn 3)
  refine ⟨result, runs_mono hr hcost hcost, ?_, ?_⟩
  · simpa only [binaryValue_bits] using hv
  · omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GridMagnitudeMultiplication
