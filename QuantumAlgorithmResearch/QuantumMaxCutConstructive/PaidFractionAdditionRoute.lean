import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantFractionAdditionBridge
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! ABI contract for the three Pair products needed by unreduced `Frac.add`.

This module fixes the physical four-field order for each future product consumer.
It deliberately stops before claiming a three-product finite machine: the
existing `PaidPairMultiplication` consumer is reused only as the exact codec and
field-level interface here.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionRoute
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

set_option backward.isDefEq.respectTransparency false in
inductive Product where
  | left | right | denominator
  deriving DecidableEq, Fintype

def route (p : Product) : Fin 4 → Fin 8
  | 0 => match p with
    | .left => 0
    | .right => 4
    | .denominator => 2
  | 1 => match p with
    | .left => 1
    | .right => 5
    | .denominator => 3
  | 2 => match p with
    | .left => 6
    | .right => 2
    | .denominator => 6
  | _ => match p with
    | .left => 7
    | .right => 3
    | .denominator => 7

def fields (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Fin 8 → ℕ
  | 0 => x.num.1
  | 1 => x.num.2
  | 2 => x.den.1
  | 3 => x.den.2
  | 4 => y.num.1
  | 5 => y.num.2
  | 6 => y.den.1
  | _ => y.den.2

def productInput (p : Product) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input (fields x y (route p 0)) (fields x y (route p 1))
    (fields x y (route p 2)) (fields x y (route p 3))

def productOutput (p : Product) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits :=
  match p with
  | .left => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output x.num.1 x.num.2 y.den.1 y.den.2
  | .right => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output y.num.1 y.num.2 x.den.1 x.den.2
  | .denominator => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output x.den.1 x.den.2 y.den.1 y.den.2

def productPair (p : Product) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair :=
  match p with
  | .left => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul x.num y.den
  | .right => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul y.num x.den
  | .denominator => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul x.den y.den

def numerator (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.add (productPair .left x y) (productPair .right x y)
def denominator (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair := productPair .denominator x y

theorem fields_route (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (p : Product) (i : Fin 4) :
    fields x y (route p i) =
      match p, i with
      | .left, 0 => x.num.1
      | .left, 1 => x.num.2
      | .left, 2 => y.den.1
      | .left, _ => y.den.2
      | .right, 0 => y.num.1
      | .right, 1 => y.num.2
      | .right, 2 => x.den.1
      | .right, _ => x.den.2
      | .denominator, 0 => x.den.1
      | .denominator, 1 => x.den.2
      | .denominator, 2 => y.den.1
      | .denominator, _ => y.den.2 := by
  cases p <;> fin_cases i <;> rfl

theorem productInput_spec (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (p : Product) :
    productInput p x y =
      match p with
      | .left => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input x.num.1 x.num.2 y.den.1 y.den.2
      | .right => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input y.num.1 y.num.2 x.den.1 x.den.2
      | .denominator => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input x.den.1 x.den.2 y.den.1 y.den.2 := by
  cases p <;> simp [productInput, fields, route]

theorem productOutput_spec (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (p : Product) :
    productOutput p x y = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output
      (fields x y (route p 0)) (fields x y (route p 1))
      (fields x y (route p 2)) (fields x y (route p 3)) := by
  cases p <;> rfl

theorem productPair_spec (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (p : Product) :
    productPair p x y =
      match p with
      | .left => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul x.num y.den
      | .right => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul y.num x.den
      | .denominator => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul x.den y.den := by
  rfl

theorem add_fields_spec (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    (numerator x y, denominator x y) = ((Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).num, (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y).den) := by
  simp [numerator, denominator, productPair, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add]

theorem productInput_length (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (p : Product) :
    (productInput p x y).length =
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input
        (fields x y (route p 0)) (fields x y (route p 1))
        (fields x y (route p 2)) (fields x y (route p 3))).length := by
  rfl

theorem productInput_bound {b c : ℕ} {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) (p : Product) :
    1 + (productInput p x y).length ≤ 4 * b + 4 * c + 13 := by
  have hs {n B : ℕ} (h : n ≤ 2 ^ B) : n.bits.length ≤ B + 1 := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size h).trans_eq Nat.size_pow
  have hxa := hs hx.1.1
  have hxb := hs hx.1.2
  have hxd := hs hx.2.1
  have hxe := hs hx.2.2
  have hya := hs hy.1.1
  have hyb := hs hy.1.2
  have hyd := hs hy.2.1
  have hye := hs hy.2.2
  cases p <;>
    simp [productInput, fields, route, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input,
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input, natBits_length] at *
  all_goals omega

/-- Each of the three ABI products is consumed by the same fixed raw Pair
multiplier contract.  The theorem is a backend contract; same-run orchestration
is handled by the next outer program. -/
theorem raw_product (p : Product) :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
      ∀ x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
        Runs M (productInput p x y) (productOutput p x y)
          (c * (1 + (productInput p x y).length) ^ 3)
          (c * (1 + (productInput p x y).length) ^ 3) := by
  obtain ⟨q, c, M, hc, hM⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.raw_product
  refine ⟨q, c, M, hc, ?_⟩
  intro x y
  cases p with
  | left => simpa [productInput, productOutput, fields, route] using hM x.num.1 x.num.2 y.den.1 y.den.2
  | right => simpa [productInput, productOutput, fields, route] using hM y.num.1 y.num.2 x.den.1 x.den.2
  | denominator => simpa [productInput, productOutput, fields, route] using hM x.den.1 x.den.2 y.den.1 y.den.2

theorem raw_product_bound {b c : ℕ} {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) (p : Product) :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      Runs M (productInput p x y) (productOutput p x y)
        (coef * (4 * b + 4 * c + 13) ^ 3)
        (coef * (4 * b + 4 * c + 13) ^ 3) := by
  obtain ⟨q, coef, M, hc, hM⟩ := raw_product p
  refine ⟨q, coef, M, hc, ?_⟩
  have hlen := productInput_bound hx hy p
  have hb := Nat.mul_le_mul_left coef (Nat.pow_le_pow_left hlen 3)
  exact runs_mono (hM x y) hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionRoute
