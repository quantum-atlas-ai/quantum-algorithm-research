import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplication
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Complete multiplication of encoded unreduced rational data. The machine
returns the exact four stored fields of the existing Frac.mul, including
negative denominators and redundant zero. ℚ is only a semantic interpretation;
there is no gcd stage or free rational register in this source program. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionProduct
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley

/-- One fixed machine before all valid fractions, with the exact existing
backend codec and no routed inputs, intermediate results or cost witnesses. -/
theorem raw_product :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ x y : Frac,
      Runs M (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
        (RedundantGridTable.encode (mul x y))
        (coef * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3)
        (coef * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3) := by
  obtain ⟨q, coef, M, hc, hM⟩ := PaidFractionMultiplication.raw_product
  refine ⟨q, coef, M, hc, ?_⟩
  intro x y
  simpa only [RedundantGridTable.encode, mul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul, PaidFractionMultiplication.input,
    PaidFractionMultiplication.output, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output, List.append_assoc]
    using hM x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2

theorem input_length {b c : ℕ} {x y : Frac} (hx : Bound b x) (hy : Bound c y) :
    1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length ≤ 8 * b + 8 * c + 25 := by
  have h1 := RedundantGridTable.encode_length hx
  have h2 := RedundantGridTable.encode_length hy
  simp only [List.length_append]
  omega

def fracAt (z : Gaussian) (r : Fin 2) : Frac := if r = 0 then z.1 else z.2

theorem fracAt_bound {b : ℕ} {z : Gaussian} (h : PairBound b z) (r : Fin 2) : Bound b (fracAt z r) := by
  fin_cases r
  · exact h.1
  · exact h.2

/-- Both numerator and denominator products on actual certified-table data,
with routing, full arithmetic and all four output fields charged together.
Extracting coordinates from an external table remains outside this contract. -/
theorem grid_product :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2),
      let z := RedundantGridTable.certifiedTable k i u v
      let x := fracAt z r
      let y := fracAt z r'
      let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      Runs M (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
        (RedundantGridTable.encode (mul x y))
        (coef * (16 * H + 25) ^ 3) (coef * (16 * H + 25) ^ 3) := by
  obtain ⟨q, coef, M, hc, hM⟩ := raw_product
  refine ⟨q, coef, M, hc, ?_⟩
  intro k i u v r r' z x y H
  have h := RedundantGridTable.certified_bound k i u v
  have hl := input_length (fracAt_bound h r) (fracAt_bound h r')
  change 1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length ≤ 8 * H + 8 * H + 25 at hl
  have hl' : 1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length ≤ 16 * H + 25 := by omega
  have hb := Nat.mul_le_mul_left coef (Nat.pow_le_pow_left hl' 3)
  exact runs_mono (hM x y) hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionProduct
