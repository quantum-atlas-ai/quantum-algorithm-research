import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionStrictComparison
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The eight original natural fields are the sole physical input. Parsing,
-- subtraction and sign testing occur in one execution of a fixed source.
example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionStrictComparison.program
  (TM2.init PaidFractionStrictComparison.rawSlot
   (RedundantGridTable.encode x++RedundantGridTable.encode y).reverse)
  ⟨none,default,PaidFractionStrictComparison.finalState x y⟩
  (PaidFractionStrictComparison.budget x y) :=
 PaidFractionStrictComparison.source_exec x y
example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidFractionStrictComparison.afterSub x y
  (PaidFractionStrictComparison.signCode PaidRedundantSign.Slot.raw)=
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y)).reverse :=
 PaidFractionStrictComparison.sign_input x y PaidRedundantSign.Slot.raw
example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidFractionStrictComparison.finalState x y PaidFractionStrictComparison.outputSlot=
 [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y)] :=
 PaidFractionStrictComparison.output x y
example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidFractionStrictComparison.finalState x x PaidFractionStrictComparison.outputSlot=[false] := by
 rw [PaidFractionStrictComparison.output]
 simp
example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (h : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y) :
 PaidFractionStrictComparison.finalState x y PaidFractionStrictComparison.outputSlot=[false] := by
 rw [PaidFractionStrictComparison.output,h]
 simp

-- Quantifier order excludes supplied banks, difference, sign or subruns.
example :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
  Runs M (RedundantGridTable.encode x++RedundantGridTable.encode y)
   [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y)]
   (coef*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^6)
   (coef*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^6) :=
 PaidFractionStrictComparison.raw_compare

-- Frac stores a proof that its denominator fields differ. Negative
-- denominators and redundant zero numerators remain original fields.
private def redundantZero : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(3,1),by decide⟩
private def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(3,0),(0,1),by decide⟩
private def otherZero : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(4,4),(2,5),by decide⟩
example : PaidFractionStrictComparison.finalState negativeDen redundantZero
 PaidFractionStrictComparison.outputSlot=[true] := by
 rw [PaidFractionStrictComparison.output]
 norm_num [negativeDen,redundantZero,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
example : PaidFractionStrictComparison.finalState redundantZero otherZero
 PaidFractionStrictComparison.outputSlot=[false] := by
 rw [PaidFractionStrictComparison.output]
 norm_num [otherZero,redundantZero,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
example : PaidFractionStrictComparison.finalState otherZero negativeDen
 PaidFractionStrictComparison.outputSlot=[false] := by
 rw [PaidFractionStrictComparison.output]
 norm_num [otherZero,negativeDen,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]

-- The lower-level four-field sign source separately covers zero denominator.
-- Such fields do not inhabit the existing Frac type used by raw_compare.
example :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidRedundantSign.program
  (TM2.init PaidRedundantSign.Slot.raw (PaidRedundantSign.input 4 1 2 2).reverse)
  ⟨none,default,PaidRedundantSign.state [] [] [] (PaidRedundantSign.operands [] [] [] []) [] [false]⟩
  (1000*(1+(PaidRedundantSign.input 4 1 2 2).length)^2) :=
 PaidRedundantSign.source_exec 4 1 2 2

-- Cleanup consumes the full subtraction ledger, without assuming it empty.
example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
  (PaidResidualCompiler.program PaidFractionStrictComparison.program PaidFractionStrictComparison.outputSlot)
  (TM2.init (.body PaidFractionStrictComparison.rawSlot)
   (RedundantGridTable.encode x++RedundantGridTable.encode y).reverse)
  ⟨none,default,Function.update (fun _=>[]) .output
   [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y)]⟩
  (PaidResidualCompiler.sourceBudget (K:=PaidFractionStrictComparison.Slot)
   (RedundantGridTable.encode x++RedundantGridTable.encode y)
   [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y)]
   (PaidFractionStrictComparison.budget x y)) :=
 PaidResidualCompiler.source_exec PaidFractionStrictComparison.program
  PaidFractionStrictComparison.rawSlot PaidFractionStrictComparison.outputSlot
  (RedundantGridTable.encode x++RedundantGridTable.encode y)
  [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y)]
  (PaidFractionStrictComparison.budget x y) default (PaidFractionStrictComparison.finalState x y)
  (PaidFractionStrictComparison.source_exec x y)
  (by simpa only [List.reverse_singleton] using PaidFractionStrictComparison.output x y)
