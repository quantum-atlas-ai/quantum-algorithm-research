import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatMultiplication
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FramedGridMagnitudeAddition
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Canonical-field multiplication of actual normalized grid numerator magnitudes

This consumer uses the unchanged natBits codec for both operands and the
exact canonical product output. The source table and its serialized input are
given; this theorem does not generate the table or multiply rational values.
-/

set_option autoImplicit false
open Turing

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CanonicalGridMagnitudeMultiplication

/-- The fixed machine reads and emits original canonical natural fields,
without a caller bit-size or cost certificate for the actual grid entries. -/
theorem certified_numerators :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2),
      let z := PellGridTable.certifiedTable k i u v
      let B := PellGridDataSize.gridPolynomial (PellGateParameters.denominator k)
      Runs M (natBits z.1.num.natAbs ++ natBits z.2.num.natAbs)
        (natBits (z.1.num.natAbs * z.2.num.natAbs))
        (c * (4 * B + 7) ^ 3) (c * (4 * B + 7) ^ 3) := by
  obtain ⟨q, c, M, hc, hM⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.raw_multiplier
  refine ⟨q, c, M, hc, ?_⟩
  intro k i u v z B
  have h := PellGridDataSize.certified_bound k i u v
  have hr := FramedGridMagnitudeAddition.bits_length h.1.1
  have hi := FramedGridMagnitudeAddition.bits_length h.2.1
  have hlen : 1 + (natBits z.1.num.natAbs ++ natBits z.2.num.natAbs).length ≤ 4 * B + 7 := by
    simp only [List.length_append, natBits_length]
    dsimp only [z, B]
    omega
  have hb := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen 3)
  exact runs_mono (hM z.1.num.natAbs z.2.num.natAbs) hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CanonicalGridMagnitudeMultiplication
