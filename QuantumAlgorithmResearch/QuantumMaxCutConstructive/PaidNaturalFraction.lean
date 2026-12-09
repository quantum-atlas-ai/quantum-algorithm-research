import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedSuffix
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatMultiplication
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Produce the original natural fraction codec from one actual natural field.

For each fixed scale, the actual machine appends its operand, multiplies the
two canonical fields, then appends the zero numerator field and denominator
fields one/zero.  Both composition bridges and all literal emission are paid.
Zero scale and zero input retain the original canonical `ofNat` representation.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalFraction

def tailFields : Bits := natBits 0 ++ natBits 1 ++ natBits 0

theorem output_eq (scale n : ℕ) :
    natBits (n * scale) ++ tailFields =
      RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (scale * n)) := by
  simp only [tailFields, RedundantGridTable.encode, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat,
    Nat.mul_comm n scale, List.append_assoc]

theorem product_length_bound (scale n : ℕ) :
    (natBits (n * scale)).length ≤ (natBits n).length + 2 * (natBits scale).length := by
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.product_bits_length n scale
  simp only [natBits_length]
  omega

/-- The fixed scale and all machine coefficients precede the sole natural
runtime input. The output consists of the exact four fields of `ofNat`. -/
theorem raw_scaled (scale : ℕ) :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ n : ℕ, Runs M (natBits n)
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (scale * n)))
        (coef * (1 + (natBits n).length) ^ 3)
        (coef * (1 + (natBits n).length) ^ 3) := by
  obtain ⟨qF, CF, F, hCF, hF⟩ := PaidFixedSuffix.raw_append (natBits scale)
  obtain ⟨qM, CM, M, hCM, hM⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.raw_multiplier
  obtain ⟨qS, CS, S, hCS, hS⟩ := PaidFixedSuffix.raw_append tailFields
  let k := (natBits scale).length
  let EM := CM * (1 + k) ^ 3
  let ES := CS * (1 + 2 * k) ^ 2
  let coef := CF + EM + ES + 2
  let FM := @composeMachine qF qM F M
  let N := @composeMachine ((qF + 1) + qM) qS FM S
  refine ⟨(((qF + 1) + qM) + 1) + qS, coef, N, by dsimp [coef]; omega, ?_⟩
  intro n
  let P := 1 + (natBits n).length
  have hP : 0 < P := by dsimp [P]; omega
  have h23 : P ^ 2 ≤ P ^ 3 := Nat.pow_le_pow_right hP (by decide)
  have h13 : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P (by omega)
  have hinput : 1 + (natBits n ++ natBits scale).length ≤ (1 + k) * P := by
    simp only [List.length_append]
    dsimp [P, k]
    nlinarith [Nat.zero_le ((natBits scale).length * (natBits n).length)]
  have hprod : 1 + (natBits (n * scale)).length ≤ (1 + 2 * k) * P := by
    have h := product_length_bound scale n
    dsimp [P, k]
    nlinarith [Nat.zero_le ((natBits scale).length * (natBits n).length)]
  have hF' : Runs F (natBits n) (natBits n ++ natBits scale) (CF * P ^ 3) (CF * P ^ 3) :=
    runs_mono (hF (natBits n)) (Nat.mul_le_mul_left CF h23) (Nat.mul_le_mul_left CF h23)
  have hmfee : CM * (1 + (natBits n ++ natBits scale).length) ^ 3 ≤ EM * P ^ 3 := by
    have h := Nat.mul_le_mul_left CM (Nat.pow_le_pow_left hinput 3)
    simpa only [EM, Nat.mul_pow, Nat.mul_assoc] using h
  have hM' : Runs M (natBits n ++ natBits scale) (natBits (n * scale)) (EM * P ^ 3) (EM * P ^ 3) :=
    runs_mono (hM n scale) hmfee hmfee
  have hsfee : CS * (1 + (natBits (n * scale)).length) ^ 2 ≤ ES * P ^ 3 := by
    have h := Nat.mul_le_mul_left CS (Nat.pow_le_pow_left hprod 2)
    calc
      _ ≤ ES * P ^ 2 := by simpa only [ES, Nat.mul_pow, Nat.mul_assoc] using h
      _ ≤ ES * P ^ 3 := Nat.mul_le_mul_left ES h23
  have hS' : Runs S (natBits (n * scale))
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (scale * n))) (ES * P ^ 3) (ES * P ^ 3) := by
    have h := runs_mono (hS (natBits (n * scale))) hsfee hsfee
    rwa [output_eq] at h
  have hFM : Runs FM (natBits n) (natBits (n * scale))
      (CF * P ^ 3 + EM * P ^ 3 + 1) (CF * P ^ 3 + EM * P ^ 3 + 1) :=
    compose_runs F M (natBits n) (natBits n ++ natBits scale) (natBits (n * scale))
      _ _ _ _ _ _ hF' hM' (by omega) (by omega) (by omega)
  have htime : (CF * P ^ 3 + EM * P ^ 3 + 1) + ES * P ^ 3 + 1 ≤ coef * P ^ 3 := by
    dsimp only [coef]
    simp only [Nat.add_mul]
    omega
  exact compose_runs FM S (natBits n) (natBits (n * scale))
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (scale * n)))
    (CF * P ^ 3 + EM * P ^ 3 + 1) (CF * P ^ 3 + EM * P ^ 3 + 1)
    (ES * P ^ 3) (ES * P ^ 3) (coef * P ^ 3) (coef * P ^ 3)
    hFM hS' htime (by omega) (by omega)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalFraction
