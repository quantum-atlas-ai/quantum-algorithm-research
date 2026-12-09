import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidFractionInverse
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Exact original total inverse, including the redundant-zero branch.
The machine pays its zero test and original-codec output. Table extraction,
composition into division and the remaining arithmetic stages are separate. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionInverse
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley

theorem raw_inverse :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ x : Frac,
      Runs M (RedundantGridTable.encode x) (RedundantGridTable.encode (inv x))
        (coef * (1 + (RedundantGridTable.encode x).length) ^ 2)
        (coef * (1 + (RedundantGridTable.encode x).length) ^ 2) := by
  obtain ⟨q, coef, M, hc, hM⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.raw_inverse
  refine ⟨q, coef, M, hc, ?_⟩
  intro x
  have h := hM x.num.1 x.num.2 x.den.1 x.den.2
  by_cases hz : x.num.1 = x.num.2
  · simpa only [RedundantGridTable.encode, inv, dif_pos hz, ofNat,
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output, if_pos hz, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.zeroCodec,
      List.append_assoc] using h
  · simpa only [RedundantGridTable.encode, inv, dif_neg hz,
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output, if_neg hz, List.append_assoc] using h

def fracAt (z : Gaussian) (r : Fin 2) : Frac := if r = 0 then z.1 else z.2

theorem fracAt_bound {b : ℕ} {z : Gaussian} (h : PairBound b z) (r : Fin 2) : Bound b (fracAt z r) := by
  fin_cases r
  · exact h.1
  · exact h.2

/-- Original total inverse on actual certified-table real/imaginary data,
without a caller zero flag, cost witness or alternative branch output. -/
theorem grid_inverse :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r : Fin 2),
      let x := fracAt (RedundantGridTable.certifiedTable k i u v) r
      let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      Runs M (RedundantGridTable.encode x) (RedundantGridTable.encode (inv x))
        (coef * (8 * H + 13) ^ 2) (coef * (8 * H + 13) ^ 2) := by
  obtain ⟨q, coef, M, hc, hM⟩ := raw_inverse
  refine ⟨q, coef, M, hc, ?_⟩
  intro k i u v r x H
  have hl := RedundantGridTable.encode_length (fracAt_bound (RedundantGridTable.certified_bound k i u v) r)
  change (RedundantGridTable.encode x).length ≤ 8 * H + 12 at hl
  have hi : 1 + (RedundantGridTable.encode x).length ≤ 8 * H + 13 := by omega
  have hb := Nat.mul_le_mul_left coef (Nat.pow_le_pow_left hi 2)
  exact runs_mono (hM x) hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionInverse
