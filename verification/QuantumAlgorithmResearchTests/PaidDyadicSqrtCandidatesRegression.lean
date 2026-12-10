import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtCandidates
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Qatlib Turing

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidDyadicSqrtCandidatesRegression

-- The actual child machines are internal witnesses, preceding all prepared data.
example :
 ∃ (q20 q21 c20 c21 : ℕ)
 (M20 : TM0.Machine Symbol (Fin (q20+1))) (M21 : TM0.Machine Symbol (Fin (q21+1))),
 0<c20 ∧ 0<c21 ∧ ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ),
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidDyadicSqrtCandidates.program M20 M21)
  (PaidDyadicSqrtCandidates.initial q a b)
  ⟨none,default,PaidDyadicSqrtCandidates.finalState q a b⟩
  (PaidDyadicSqrtCandidates.budget c20 c21 a b) := PaidDyadicSqrtCandidates.actual_source

example (q20 q21 : ℕ) (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 (PaidDyadicSqrtCandidates.initial (q20:=q20) (q21:=q21) q a b).stk=
 Function.update (Function.update (Function.update (fun _=>[]) PaidDyadicSqrtCandidates.qSlot
  (RedundantGridTable.encode q).reverse) PaidDyadicSqrtCandidates.lowerSlot (natBits a).reverse)
  PaidDyadicSqrtCandidates.denominatorSlot (natBits b).reverse :=
 PaidDyadicSqrtCandidates.initial_state q a b

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 PaidDyadicSqrtCandidates.finalState q a b PaidDyadicSqrtCandidates.qSlot=(RedundantGridTable.encode q).reverse ∧
 PaidDyadicSqrtCandidates.finalState q a b PaidDyadicSqrtCandidates.evenSlot=(natBits (2*a)).reverse ∧
 PaidDyadicSqrtCandidates.finalState q a b PaidDyadicSqrtCandidates.oddSlot=(natBits (2*a+1)).reverse ∧
 PaidDyadicSqrtCandidates.finalState q a b PaidDyadicSqrtCandidates.doubleDenominatorSlot=(natBits (2*b)).reverse :=
 ⟨PaidDyadicSqrtCandidates.q_output q a b,PaidDyadicSqrtCandidates.even_output q a b,
  PaidDyadicSqrtCandidates.odd_output q a b,PaidDyadicSqrtCandidates.denominator_output q a b⟩

example (c20 c21 : ℕ) (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 PaidDyadicSqrtCandidates.budget c20 c21 a b ≤
 PaidDyadicSqrtCandidates.sizeBudget c20 c21
  ((RedundantGridTable.encode q).length+(natBits a).length+(natBits b).length) :=
 PaidDyadicSqrtCandidates.budget_bound c20 c21 q a b
example : PaidDyadicSqrtCandidates.finalState ⟨(3,3),(0,2),by decide⟩ 0 0 PaidDyadicSqrtCandidates.oddSlot=(natBits 1).reverse := rfl
example : PaidDyadicSqrtCandidates.finalState ⟨(3,3),(0,2),by decide⟩ 0 0 PaidDyadicSqrtCandidates.qSlot=
 (RedundantGridTable.encode ⟨(3,3),(0,2),by decide⟩).reverse := rfl

end QuantumAlgorithmResearchTests.PaidDyadicSqrtCandidatesRegression
