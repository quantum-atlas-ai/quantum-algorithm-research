import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionDivision
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PaidDivisionPreparation
private instance localDecEq : DecidableEq Local := inferInstance

-- Actual middle tape production, no inverse result or prepared multiplication
-- input supplied by the caller; all temporary payloads are physically drained.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ a b c d e f g h : ℕ,
    Runs M (input a b c d e f g h)
      ((natBits a ++ (natBits b ++ (natBits c ++ natBits d))) ++
        (if e = f then natBits 0 ++ (natBits 0 ++ (natBits 1 ++ natBits 0))
         else natBits g ++ (natBits h ++ (natBits e ++ natBits f))))
      (coef * (1 + (input a b c d e f g h).length) ^ 2)
      (coef * (1 + (input a b c d e f g h).length) ^ 2) := raw_preparation

example (a b c d e f g h : ℕ) : ∃ ticks,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (TM2.init Slot.raw (input a b c d e f g h).reverse) =
      some ⟨none, default, state [] [] [] [] [] (output a b c d e f g h).reverse⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init Slot.raw (input a b c d e f g h).reverse) ≤
      20000 * (1 + (input a b c d e f g h).length) ^ 2 := source_exec a b c d e f g h

example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    (RedundantGridTable.encode x ++ RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv y)).length ≤
      (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length + 2 :=
  PaidRedundantFractionDivision.preparation_length x y

-- One fixed composed raw machine for full original total division, including
-- y=0. Its exact middle tape and physical bridge are proved by composition.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
    Runs M (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div x y))
      (coef * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3)
      (coef * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3) :=
  PaidRedundantFractionDivision.raw_division

private def expected (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits :=
  if y.num.1 = y.num.2 then natBits 0 ++ (natBits 0 ++ (natBits x.den.1 ++ natBits x.den.2))
  else natBits (x.num.1 * y.den.1 + x.num.2 * y.den.2) ++
    (natBits (x.num.1 * y.den.2 + x.num.2 * y.den.1) ++
      (natBits (x.den.1 * y.num.1 + x.den.2 * y.num.2) ++ natBits (x.den.1 * y.num.2 + x.den.2 * y.num.1)))
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
    Runs M (RedundantGridTable.encode x ++ RedundantGridTable.encode y) (expected x y)
      (coef * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3)
      (coef * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3) := by
  obtain ⟨q, coef, M, hc, hM⟩ := PaidRedundantFractionDivision.raw_division
  refine ⟨q, coef, M, hc, ?_⟩
  intro x y
  by_cases hz : y.num.1 = y.num.2
  all_goals simpa [expected, RedundantGridTable.encode, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul, hz, List.append_assoc] using hM x y

example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div x y) =
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x / Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_div x y

example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2),
    let z := RedundantGridTable.certifiedTable k i u v
    let x := PaidRedundantFractionProduct.fracAt z r
    let y := PaidRedundantFractionProduct.fracAt z r'
    let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
    Runs M (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div x y))
      (coef * (16 * H + 25) ^ 3) (coef * (16 * H + 25) ^ 3) := PaidRedundantFractionDivision.grid_division

private def half : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(1, 0), (2, 0), by decide⟩
private def thirds : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(2, 0), (3, 0), by decide⟩
private def negative : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(0, 1), (3, 0), by decide⟩
private def canceled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(9, 9), (2, 1), by decide⟩
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div half thirds) = (3 / 4 : ℚ) := by decide +kernel
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div half negative) = (-3 / 2 : ℚ) := by decide +kernel
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div half canceled) = 0 := by decide +kernel

-- Kernel traces below cover the complete actual preparation (including the
-- inverse). Full raw division additionally uses the proved TM0 tape bridge and
-- the existing complete multiplication theorem; these are not whole-division
-- source trace fixtures. Every preparation bank and local state is checked.
set_option maxRecDepth 4096 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 187 (TM2.init Slot.raw (input 0 0 0 0 0 0 0 0).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .value, cfg.stk .temp, cfg.stk (.inverse (.arg 0)), cfg.stk (.inverse (.arg 1)),
        cfg.stk (.inverse (.arg 2)), cfg.stk (.inverse (.arg 3)), cfg.stk (.inverse .raw), cfg.stk (.inverse .reader),
        cfg.stk (.inverse .markers), cfg.stk (.inverse .payload), cfg.stk (.inverse .temp), cfg.stk (.inverse .first),
        cfg.stk (.inverse .second), cfg.stk (.inverse .output), cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], (natBits 0 ++ natBits 0 ++ natBits 0 ++ natBits 0 ++ natBits 0 ++ natBits 0 ++ natBits 1 ++ natBits 0).reverse]) := by decide +kernel
set_option maxRecDepth 4096 in
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 187
    (TM2.init Slot.raw (input 0 0 0 0 0 0 0 0).reverse) = 1085 := by decide +kernel
set_option maxRecDepth 4096 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 364 (TM2.init Slot.raw (input 1 0 2 0 2 0 3 0).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .value, cfg.stk .temp, cfg.stk (.inverse (.arg 0)), cfg.stk (.inverse (.arg 1)),
        cfg.stk (.inverse (.arg 2)), cfg.stk (.inverse (.arg 3)), cfg.stk (.inverse .raw), cfg.stk (.inverse .reader),
        cfg.stk (.inverse .markers), cfg.stk (.inverse .payload), cfg.stk (.inverse .temp), cfg.stk (.inverse .first),
        cfg.stk (.inverse .second), cfg.stk (.inverse .output), cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], (natBits 1 ++ natBits 0 ++ natBits 2 ++ natBits 0 ++ natBits 3 ++ natBits 0 ++ natBits 2 ++ natBits 0).reverse]) := by decide +kernel
set_option maxRecDepth 4096 in
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 364
    (TM2.init Slot.raw (input 1 0 2 0 2 0 3 0).reverse) = 5220 := by decide +kernel
set_option maxRecDepth 4096 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 543 (TM2.init Slot.raw (input 3 6 0 2 9 9 2 1).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .value, cfg.stk .temp, cfg.stk (.inverse (.arg 0)), cfg.stk (.inverse (.arg 1)),
        cfg.stk (.inverse (.arg 2)), cfg.stk (.inverse (.arg 3)), cfg.stk (.inverse .raw), cfg.stk (.inverse .reader),
        cfg.stk (.inverse .markers), cfg.stk (.inverse .payload), cfg.stk (.inverse .temp), cfg.stk (.inverse .first),
        cfg.stk (.inverse .second), cfg.stk (.inverse .output), cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], (natBits 3 ++ natBits 6 ++ natBits 0 ++ natBits 2 ++ natBits 0 ++ natBits 0 ++ natBits 1 ++ natBits 0).reverse]) := by decide +kernel
set_option maxRecDepth 4096 in
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 543
    (TM2.init Slot.raw (input 3 6 0 2 9 9 2 1).reverse) = 14663 := by decide +kernel
set_option maxRecDepth 4096 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 328 (TM2.init Slot.raw (input 1 0 2 0 0 1 3 0).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .value, cfg.stk .temp, cfg.stk (.inverse (.arg 0)), cfg.stk (.inverse (.arg 1)),
        cfg.stk (.inverse (.arg 2)), cfg.stk (.inverse (.arg 3)), cfg.stk (.inverse .raw), cfg.stk (.inverse .reader),
        cfg.stk (.inverse .markers), cfg.stk (.inverse .payload), cfg.stk (.inverse .temp), cfg.stk (.inverse .first),
        cfg.stk (.inverse .second), cfg.stk (.inverse .output), cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], (natBits 1 ++ natBits 0 ++ natBits 2 ++ natBits 0 ++ natBits 3 ++ natBits 0 ++ natBits 0 ++ natBits 1).reverse]) := by decide +kernel
set_option maxRecDepth 4096 in
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 328
    (TM2.init Slot.raw (input 1 0 2 0 0 1 3 0).reverse) = 4110 := by decide +kernel
