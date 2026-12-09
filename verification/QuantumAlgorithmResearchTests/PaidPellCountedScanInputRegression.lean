import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellCountedScanInput
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- A fixed machine starts with only the original complete canonical State.
-- The count and outer framing header are actual outputs, not extra inputs.
example : ∃ (states Ccount coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),
 0<Ccount ∧ 0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k),
 Runs M
  (framed (MatrixCodec.encode A)++(natBits k++
   (PaidScoredRecordSelection.record (PaidScoredRecordUpdate.indexedInput k A s.incumbent)
     (RedundantPellSelection.scores k A s.incumbent)++
    s.pending.flatMap PaidPellIndexEnumeration.encodeIndex)))
  (natBits s.pending.length++framed (PellScoredScanState.encode k A s))
  (coef*PaidPellCountedScanInput.sizeBudget Ccount (PellScoredScanState.encode k A s).length)
  (coef*PaidPellCountedScanInput.sizeBudget Ccount (PellScoredScanState.encode k A s).length) :=
 PaidPellCountedScanInput.raw_prepare

-- The zero count is genuinely derived from an empty pending suffix.
example : ∃ (states Ccount coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),
 0<Ccount ∧ 0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix) (inc : PellRationalSelection.Index k),
 let word:=PellScoredScanState.encode k A ⟨inc,[]⟩
 Runs M word (natBits 0++framed word)
  (coef*PaidPellCountedScanInput.sizeBudget Ccount word.length)
  (coef*PaidPellCountedScanInput.sizeBudget Ccount word.length) := by
 obtain ⟨states,Ccount,coef,M,hCcount,hcoef,hM⟩:=PaidPellCountedScanInput.raw_prepare
 refine ⟨states,Ccount,coef,M,hCcount,hcoef,?_⟩
 intro k A inc
 exact hM k A ⟨inc,[]⟩

-- A generic actual counted run may be used only by the source helper.
example {q : ℕ} (R : TM0.Machine Symbol (Fin (q+1)))
 (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending count : Bits) (time space : ℕ)
 (h : Runs R pending count time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellCountedScanInput.program R)
  (TM2.init PaidPellCountedScanInput.rawSlot (PaidPellScanStateInput.input Aword k u x pending).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidPellCountedScanInput.outputSlot
    (count++framed (PaidPellScanStateInput.input Aword k u x pending)).reverse⟩
  (PaidPellCountedScanInput.budget Aword k u x pending count time) :=
 PaidPellCountedScanInput.source_exec R Aword k u x pending count time space h

example (word count : Bits) : PaidPellCountedScanInput.finalState word count PaidPellCountedScanInput.rawSlot=[] := by
 simp [PaidPellCountedScanInput.finalState,PaidPellCountedScanInput.outputSlot,PaidPellCountedScanInput.rawSlot]
example (word count : Bits) : PaidPellCountedScanInput.finalState word count
 (.front PaidPellScanStateInput.contextSlot)=[] := by
 simp [PaidPellCountedScanInput.finalState,PaidPellCountedScanInput.outputSlot]
example (word count : Bits) : PaidPellCountedScanInput.finalState word count (.count .output)=[] := by
 simp [PaidPellCountedScanInput.finalState,PaidPellCountedScanInput.outputSlot]
example (word count : Bits) : PaidPellCountedScanInput.finalState word count (.pack .left)=[] := by
 simp [PaidPellCountedScanInput.finalState,PaidPellCountedScanInput.outputSlot]
example (C n : ℕ) : PaidPellCountedScanInput.sizeBudget C n=
 (1+n)^2+100000000*(1+n)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (C*(1+n)^3)+(1+5*n+2)^2 := by
 simp only [PaidPellCountedScanInput.sizeBudget,PaidPellCountedScanInput.sourceSize,Nat.add_assoc]
