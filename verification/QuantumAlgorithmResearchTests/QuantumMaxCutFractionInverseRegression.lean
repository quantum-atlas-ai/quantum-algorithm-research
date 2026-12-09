import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionInverse
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidFractionInverse
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse
private instance localDecEq : DecidableEq Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Local := inferInstance

-- Same fixed physical machine before arbitrary four-field input, including
-- redundant zero. The zero predicate is computed, not a caller certificate.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ p n r s : ℕ,
    Runs M (natBits p ++ (natBits n ++ (natBits r ++ natBits s)))
      (if p = n then natBits 0 ++ (natBits 0 ++ (natBits 1 ++ natBits 0))
       else natBits r ++ (natBits s ++ (natBits p ++ natBits n)))
      (coef * (1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).length) ^ 2)
      (coef * (1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).length) ^ 2) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.raw_inverse

example (p n r s : ℕ) : ∃ ticks,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program ticks (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).reverse) =
      some ⟨none, default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.state (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.operands [] [] [] []) [] [] [] [] (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output p n r s).reverse⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program ticks (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).reverse) ≤
      10000 * (1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).length) ^ 2 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.source_exec p n r s

-- Exact original backend codec and old total inverse, with no alternative
-- output word, zero oracle, field arrangement or clock supplied by the caller.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
    Runs M (RedundantGridTable.encode x) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv x))
      (coef * (1 + (RedundantGridTable.encode x).length) ^ 2)
      (coef * (1 + (RedundantGridTable.encode x).length) ^ 2) := PaidRedundantFractionInverse.raw_inverse

example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv x) =
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)⁻¹ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_inv x

example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r : Fin 2),
    let x := PaidRedundantFractionInverse.fracAt (RedundantGridTable.certifiedTable k i u v) r
    let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
    Runs M (RedundantGridTable.encode x) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv x))
      (coef * (8 * H + 13) ^ 2) (coef * (8 * H + 13) ^ 2) := PaidRedundantFractionInverse.grid_inverse

private def canceled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(9, 9), (2, 1), by decide⟩
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv canceled = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0 := by decide +kernel
private def negativeBoth : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(3, 6), (0, 2), by decide⟩
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv negativeBoth) = (2 / 3 : ℚ) := by decide +kernel

-- Every physical bank, local reset and exact clock for both actual branches.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program 74 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input 0 0 0 0).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk (.arg 0), cfg.stk (.arg 1), cfg.stk (.arg 2), cfg.stk (.arg 3),
        cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .temp, cfg.stk .first, cfg.stk .second, cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output 0 0 0 0).reverse]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program 74
    (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input 0 0 0 0).reverse) = 326 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program 250 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input 9 9 2 1).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk (.arg 0), cfg.stk (.arg 1), cfg.stk (.arg 2), cfg.stk (.arg 3),
        cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .temp, cfg.stk .first, cfg.stk .second, cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output 9 9 2 1).reverse]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program 250
    (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input 9 9 2 1).reverse) = 5424 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program 238 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input 5 6 1 0).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk (.arg 0), cfg.stk (.arg 1), cfg.stk (.arg 2), cfg.stk (.arg 3),
        cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .temp, cfg.stk .first, cfg.stk .second, cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output 5 6 1 0).reverse]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program 238
    (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input 5 6 1 0).reverse) = 3600 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program 233 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input 3 6 0 2).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk (.arg 0), cfg.stk (.arg 1), cfg.stk (.arg 2), cfg.stk (.arg 3),
        cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .temp, cfg.stk .first, cfg.stk .second, cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output 3 6 0 2).reverse]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.program 233
    (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input 3 6 0 2).reverse) = 3469 := by decide +kernel
