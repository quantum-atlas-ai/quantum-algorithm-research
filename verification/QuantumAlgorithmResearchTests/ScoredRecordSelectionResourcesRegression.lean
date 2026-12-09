import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScoredRecordSelectionResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- One fixed machine reads two complete original records. Neither a comparison
-- run nor parsed payload/score banks appear among its inputs or premises.
example :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
  Runs M ((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y))
   (if decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)
    then framed v++RedundantGridTable.encode y else framed u++RedundantGridTable.encode x)
   (coef*(1+((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y)).length)^24)
   (coef*(1+((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y)).length)^24) :=
 ScoredRecordSelectionResources.raw_select

example {α : Type} (payload : α→Bits) (score : α→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : α) :
 PaidScoredRecordSelection.selected
  (decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (score b)<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (score a)))
  (payload a) (payload b) (score a) (score b)=
 framed (payload (RedundantOrder.scanStep score a b))++
  RedundantGridTable.encode (score (RedundantOrder.scanStep score a b)) :=
 ScoredRecordSelectionResources.selected_record payload score a b

example (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (h : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y) :
 PaidScoredRecordSelection.selected (decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x))
  u v x y=framed u++RedundantGridTable.encode x := by
 simp [h,PaidScoredRecordSelection.selected,PaidScoredRecordSelection.record]
example (u v : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidScoredRecordSelection.selected (decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x))
  u v x x=framed u++RedundantGridTable.encode x := by
 simp [PaidScoredRecordSelection.selected,PaidScoredRecordSelection.record]

private def earlier : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(3,1),by decide⟩
private def later : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(4,4),(2,5),by decide⟩
-- Equal values with different unreduced words retain the first original word.
example : RedundantGridTable.encode earlier≠RedundantGridTable.encode later := by decide
example : PaidScoredRecordSelection.selected
 (decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value later<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value earlier))
 [true,false] [false,true,true] earlier later=
 framed [true,false]++RedundantGridTable.encode earlier := by
 norm_num [earlier,later,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,
  PaidScoredRecordSelection.selected,PaidScoredRecordSelection.record]

-- Actual cleanup consumes all returned banks, including the unselected record.
example {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
 (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (time space : ℕ)
 (h : Runs M (RedundantGridTable.encode y++RedundantGridTable.encode x)
  [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)] time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
  (PaidResidualCompiler.program (PaidScoredRecordSelection.program M) PaidScoredRecordSelection.outputSlot)
  (TM2.init (.body PaidScoredRecordSelection.rawSlot)
   ((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y)).reverse)
  ⟨none,default,Function.update (fun _=>[]) .output
   (PaidScoredRecordSelection.selected
    (decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)) u v x y).reverse⟩
  (PaidResidualCompiler.sourceBudget (K:=PaidScoredRecordSelection.Slot)
   ((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y))
   (PaidScoredRecordSelection.selected
    (decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)) u v x y)
   (PaidScoredRecordSelection.budget u v x y time)) :=
 PaidResidualCompiler.source_exec (PaidScoredRecordSelection.program M)
  PaidScoredRecordSelection.rawSlot PaidScoredRecordSelection.outputSlot
  ((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y))
  (PaidScoredRecordSelection.selected
   (decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)) u v x y)
  (PaidScoredRecordSelection.budget u v x y time) default
  (PaidScoredRecordSelection.finalState u v x y)
  (PaidScoredRecordSelection.source_exec M u v x y time space h)
  (PaidScoredRecordSelection.output u v x y)

example (c n : ℕ) : ScoredRecordSelectionResources.sizeBudget c n ≤
 ScoredRecordSelectionResources.resourceCoefficient c*(1+n)^24 :=
 ScoredRecordSelectionResources.sizeBudget_bound c n
