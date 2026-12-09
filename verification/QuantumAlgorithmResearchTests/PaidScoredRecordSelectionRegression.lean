import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordSelection
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The actual observed bit chooses a finite control branch and is consumed.
example {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
 (X : PaidScoredRecordSelection.Store) (b : Bool) (h : X.flag=[b]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidScoredRecordSelection.program M)
  ⟨some .choose,default,PaidScoredRecordSelection.state X⟩
  ⟨some (.pack b default),default,PaidScoredRecordSelection.state {X with flag:=[]}⟩ 10 :=
 PaidScoredRecordSelection.choose_call M X b h

-- Original input words are parsed and compared in the same source execution.
example {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
 (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (time space : ℕ)
 (h : Runs M (RedundantGridTable.encode y++RedundantGridTable.encode x)
  [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)] time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidScoredRecordSelection.program M)
  (TM2.init PaidScoredRecordSelection.rawSlot
   ((framed u++RedundantGridTable.encode x)++(framed v++RedundantGridTable.encode y)).reverse)
  ⟨none,default,PaidScoredRecordSelection.finalState u v x y⟩
  (PaidScoredRecordSelection.budget u v x y time) :=
 PaidScoredRecordSelection.source_exec M u v x y time space h

example (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidScoredRecordSelection.finalState u v x y PaidScoredRecordSelection.outputSlot =
  (if decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)
   then framed v++RedundantGridTable.encode y else framed u++RedundantGridTable.encode x).reverse :=
 PaidScoredRecordSelection.output u v x y

-- The source retains the unselected record until the actual raw wrapper clears it.
example (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (h : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x) :
 PaidScoredRecordSelection.finalState u v x y
  (.record false PaidScoredRecordInput.payloadSlot)=u.reverse := by
 simp [PaidScoredRecordSelection.finalState,PaidScoredRecordSelection.finalStore,
  PaidScoredRecordSelection.prepared,PaidScoredRecordSelection.state,
  PaidScoredRecordInput.state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,h]
