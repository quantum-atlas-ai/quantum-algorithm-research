import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantPellSelection
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Full literal uniform machine: all four canonical natural fields, including
-- zero denominator and redundant zero. No supplied sign or clock certificate.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧ ∀ p n r s : ℕ,
    Runs M (natBits p ++ (natBits n ++ (natBits r ++ natBits s)))
      [decide (((p : ℚ) - n) / ((r : ℚ) - s) < 0)]
      (c * (1 + (PaidRedundantSign.input p n r s).length) ^ 2)
      (c * (1 + (PaidRedundantSign.input p n r s).length) ^ 2) := PaidRedundantSign.raw_negative

example (p n r s : ℕ) : ∃ ticks,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidRedundantSign.program ticks
      (TM2.init PaidRedundantSign.Slot.raw (PaidRedundantSign.input p n r s).reverse) =
      some ⟨none, default, PaidRedundantSign.state [] [] [] (PaidRedundantSign.operands [] [] [] []) []
        [RedundantOrder.negativeData p n r s]⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidRedundantSign.program ticks
      (TM2.init PaidRedundantSign.Slot.raw (PaidRedundantSign.input p n r s).reverse) ≤
      1000 * (1 + (PaidRedundantSign.input p n r s).length) ^ 2 := PaidRedundantSign.source_exec p n r s

-- Same exact selected index and original opcode list, not merely an equally
-- good score. These statements include the earlier-index tie convention.
example (k : ℕ) (A : RedundantPellSelection.Qubit) :
    RedundantPellSelection.selected k A = PellRationalSelection.selected k
      (RedundantPellSelection.valuesMatrix A) (PellGridTable.certifiedTable k) := RedundantPellSelection.selected_eq k A
example (k : ℕ) (A : RedundantPellSelection.Qubit) :
    RedundantPellSelection.codes k A = PellGridTable.codes k (RedundantPellSelection.valuesMatrix A) :=
  RedundantPellSelection.codes_eq k A

-- Literal actual old-score comparison. Preparation of the encoded difference
-- remains separate; this machine pays its physical parse and comparisons.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
    ∀ (k : ℕ) (A : RedundantPellSelection.Qubit) (i j : PellRationalSelection.Index k),
    Runs M (RedundantPellSelection.comparisonInput k A i j)
      [decide (PellRationalSelection.scores k (RedundantPellSelection.valuesMatrix A) (PellGridTable.certifiedTable k) i <
        PellRationalSelection.scores k (RedundantPellSelection.valuesMatrix A) (PellGridTable.certifiedTable k) j)]
      (c * (1 + (RedundantPellSelection.comparisonInput k A i j).length) ^ 2)
      (c * (1 + (RedundantPellSelection.comparisonInput k A i j).length) ^ 2) := RedundantPellSelection.paid_comparison

example {b k : ℕ} {A : RedundantPellSelection.Qubit} (hA : RedundantPellSelection.MatrixBound b A)
    (i j : PellRationalSelection.Index k) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound
      (32 * b + 32 * RedundantGridTable.gridPolynomial (PellGateParameters.denominator k) + 110)
      (RedundantPellSelection.difference k A i j) := by
  exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (RedundantPellSelection.difference_bound hA i j)
    (by unfold RedundantPellSelection.scoreBudget; omega)

private def halfA : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (1 / 2)
private def halfB : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(3, 2), (4, 2), by decide⟩
example : RedundantOrder.lt halfA halfB = false ∧ RedundantOrder.lt halfB halfA = false := by decide +kernel
example : RedundantOrder.scan (fun b : Bool => if b then halfB else halfA) false [true] = false := by decide +kernel
example : RedundantOrder.negativeData 5 6 1 0 = true ∧ RedundantOrder.negativeData 5 6 0 1 = false := by decide +kernel
example : RedundantOrder.negativeData 7 2 5 5 = false ∧ RedundantOrder.negativeData 9 9 2 1 = false := by decide +kernel

-- Full kernel executions: non-palindromic fields, negative denominator,
-- redundant zero and total zero division. Every physical scratch bank is empty.
open PaidRedundantSign
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 94 (TM2.init Slot.raw (input 5 6 1 0).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .first,
        cfg.stk .second, cfg.stk .third, cfg.stk .fourth, cfg.stk .temp, cfg.stk .output])) =
      some (none, [[], [], [], [], [], [], [], [], [true]]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 94
    (TM2.init Slot.raw (input 5 6 1 0).reverse) = 1551 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 94 (TM2.init Slot.raw (input 5 6 0 1).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .first,
        cfg.stk .second, cfg.stk .third, cfg.stk .fourth, cfg.stk .temp, cfg.stk .output])) =
      some (none, [[], [], [], [], [], [], [], [], [false]]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 94
    (TM2.init Slot.raw (input 5 6 0 1).reverse) = 1551 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 124 (TM2.init Slot.raw (input 9 9 2 1).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .first,
        cfg.stk .second, cfg.stk .third, cfg.stk .fourth, cfg.stk .temp, cfg.stk .output])) =
      some (none, [[], [], [], [], [], [], [], [], [false]]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 124
    (TM2.init Slot.raw (input 9 9 2 1).reverse) = 2945 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 124 (TM2.init Slot.raw (input 7 2 5 5).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .first,
        cfg.stk .second, cfg.stk .third, cfg.stk .fourth, cfg.stk .temp, cfg.stk .output])) =
      some (none, [[], [], [], [], [], [], [], [], [false]]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 124
    (TM2.init Slot.raw (input 7 2 5 5).reverse) = 2885 := by decide +kernel
