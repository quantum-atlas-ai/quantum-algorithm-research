import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# A paid coordinate of actual redundant signed multiplication

The four original fields are given in the specified order. Their two products,
intermediate encoding, join, sum and canonical output are all charged together.
This does not pay field extraction/permutation or both coordinates in one run.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairProductCoordinate
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley

def inputs (negative : Bool) (x y : Pair) : Bits :=
  if negative then Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input x.1 y.2 x.2 y.1
  else Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input x.1 y.1 x.2 y.2

def coordinate (negative : Bool) (x y : Pair) : ℕ :=
  if negative then (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul x y).2 else (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul x y).1

theorem raw_coordinate :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧ ∀ (negative : Bool) (x y : Pair),
      Runs M (inputs negative x y) (natBits (coordinate negative x y))
        (c * (1 + (inputs negative x y).length) ^ 3)
        (c * (1 + (inputs negative x y).length) ^ 3) := by
  obtain ⟨q, c, M, hc, hM⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.raw_sum_products
  refine ⟨q, c, M, hc, ?_⟩
  intro negative x y
  cases negative
  · exact hM x.1 y.1 x.2 y.2
  · exact hM x.1 y.2 x.2 y.1

theorem input_length {b c : ℕ} {x y : Pair} (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.Bound c y) (negative : Bool) :
    1 + (inputs negative x y).length ≤ 4 * b + 4 * c + 13 := by
  have hs {n B : ℕ} (h : n ≤ 2 ^ B) : n.bits.length ≤ B + 1 := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size h).trans_eq Nat.size_pow
  have h1 := hs hx.1
  have h2 := hs hx.2
  have h3 := hs hy.1
  have h4 := hs hy.2
  cases negative <;> simp only [inputs, Bool.false_eq_true, ↓reduceIte, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input_length, natBits_length] <;> omega

def pairAt (z : Gaussian) (r : Fin 2) (den : Bool) : Pair :=
  let f := if r = 0 then z.1 else z.2
  if den then f.den else f.num

theorem pairAt_bound {b : ℕ} {z : Gaussian} (h : PairBound b z) (r : Fin 2) (den : Bool) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.Bound b (pairAt z r den) := by
  fin_cases r <;> cases den <;> simp only [pairAt]
  · exact h.1.1
  · exact h.1.2
  · exact h.2.1
  · exact h.2.2

/-- The same machine on the actual unreduced certified-table fields, with no
caller magnitude, product, clock or encoding-size certificate. -/
theorem grid_coordinate :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2) (den den' negative : Bool),
      let z := RedundantGridTable.certifiedTable k i u v
      let x := pairAt z r den
      let y := pairAt z r' den'
      let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      Runs M (inputs negative x y) (natBits (coordinate negative x y))
        (c * (8 * H + 13) ^ 3) (c * (8 * H + 13) ^ 3) := by
  obtain ⟨q, c, M, hc, hM⟩ := raw_coordinate
  refine ⟨q, c, M, hc, ?_⟩
  intro k i u v r r' den den' negative z x y H
  have h := RedundantGridTable.certified_bound k i u v
  have hl := input_length (pairAt_bound h r den) (pairAt_bound h r' den') negative
  change 1 + (inputs negative x y).length ≤ 4 * H + 4 * H + 13 at hl
  have hl' : 1 + (inputs negative x y).length ≤ 8 * H + 13 := by omega
  have hb := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hl' 3)
  exact runs_mono (hM negative x y) hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairProductCoordinate
