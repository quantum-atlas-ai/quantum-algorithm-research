import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPowerOfTwo
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalFraction
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Produce the original Cayley denominator fraction from the sole precision.

The runtime power-of-two machine feeds its actual natural output to the real
natural-to-fraction machine. Both programs and the tape-preserving composition
bridge are charged; the caller supplies neither the power nor its codec.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyDenominator

/-- One fixed machine emits the exact four original denominator fields.
The cubic budget is in numerical precision d, including the bridge step. -/
theorem raw_denominator :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ d : ℕ, Runs M (natBits d)
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (2 * 2 ^ d)))
        (coef * (d + 4) ^ 3) (coef * (d + 4) ^ 3) := by
  obtain ⟨qP, cP, P, hcP, hP⟩ := PaidCayleyPowerOfTwo.raw_denominator
  obtain ⟨qF, cF, F, hcF, hF⟩ := PaidNaturalFraction.raw_scaled 1
  let C := cP + 8 * cF + 1
  refine ⟨(qP + 1) + qF, C, @composeMachine qP qF P F,
    by dsimp [C]; omega, ?_⟩
  intro d
  let B := (d + 4) ^ 3
  have hp : Runs P (natBits d) (natBits (2 * 2 ^ d)) (cP * B) (cP * B) := hP d
  have hl : 1 + (natBits (2 * 2 ^ d)).length ≤ 2 * (d + 4) := by
    change 1 + (natBits (PaidCayleyPowerOfTwo.denominator d)).length ≤ _
    rw [PaidCayleyPowerOfTwo.natBits_denominator_length]
    omega
  have hb : cF * (1 + (natBits (2 * 2 ^ d)).length) ^ 3 ≤ 8 * cF * B := by
    exact (Nat.mul_le_mul_left cF (Nat.pow_le_pow_left hl 3)).trans_eq (by dsimp [B]; ring)
  have hf : Runs F (natBits (2 * 2 ^ d))
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (2 * 2 ^ d)))
      (8 * cF * B) (8 * cF * B) := by
    simpa only [Nat.one_mul] using runs_mono (hF (2 * 2 ^ d)) hb hb
  have hB : 1 ≤ B := Nat.one_le_pow 3 _ (by omega)
  have ht : cP * B + 8 * cF * B + 1 ≤ C * B := by
    dsimp only [C]
    nlinarith only [hB]
  exact compose_runs P F (natBits d) (natBits (2 * 2 ^ d))
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (2 * 2 ^ d)))
    _ _ _ _ _ _ hp hf ht
    (by change cP * B ≤ C * B; omega)
    (by change 8 * cF * B ≤ C * B; omega)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyDenominator
