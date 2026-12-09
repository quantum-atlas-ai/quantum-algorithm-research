import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairProductCoordinate
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Complete paid multiplication of both stored coordinates of signed pairs.
Inputs retain the original pair order. This pays internal routing and reuse;
extracting pairs from a larger external table remains a separate operation. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantPairProduct
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley

def encode (x : Pair) : Bits := natBits x.1 ++ natBits x.2

theorem raw_product :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧ ∀ x y : Pair,
      Runs M (encode x ++ encode y) (encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul x y))
        (c * (1 + (encode x ++ encode y).length) ^ 3)
        (c * (1 + (encode x ++ encode y).length) ^ 3) := by
  obtain ⟨q, c, M, hc, hM⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.raw_product
  refine ⟨q, c, M, hc, ?_⟩
  intro x y
  simpa only [encode, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output, List.append_assoc] using hM x.1 x.2 y.1 y.2

theorem input_length {b c : ℕ} {x y : Pair} (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.Bound c y) :
    1 + (encode x ++ encode y).length ≤ 4 * b + 4 * c + 13 := by
  have hs {n B : ℕ} (h : n ≤ 2 ^ B) : n.bits.length ≤ B + 1 := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size h).trans_eq Nat.size_pow
  have h1 := hs hx.1
  have h2 := hs hx.2
  have h3 := hs hy.1
  have h4 := hs hy.2
  simp only [encode, List.length_append, natBits_length]
  omega

/-- Both exact stored coordinates from actual certified table pairs. No
external routing, second-coordinate input or intermediate product certificate. -/
theorem grid_product :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2) (den den' : Bool),
      let z := RedundantGridTable.certifiedTable k i u v
      let x := PaidPairProductCoordinate.pairAt z r den
      let y := PaidPairProductCoordinate.pairAt z r' den'
      let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      Runs M (encode x ++ encode y) (encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul x y))
        (c * (8 * H + 13) ^ 3) (c * (8 * H + 13) ^ 3) := by
  obtain ⟨q, c, M, hc, hM⟩ := raw_product
  refine ⟨q, c, M, hc, ?_⟩
  intro k i u v r r' den den' z x y H
  have h := RedundantGridTable.certified_bound k i u v
  have hl := input_length (PaidPairProductCoordinate.pairAt_bound h r den)
    (PaidPairProductCoordinate.pairAt_bound h r' den')
  change 1 + (encode x ++ encode y).length ≤ 4 * H + 4 * H + 13 at hl
  have hl' : 1 + (encode x ++ encode y).length ≤ 8 * H + 13 := by omega
  have hb := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hl' 3)
  exact runs_mono (hM x y) hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantPairProduct
