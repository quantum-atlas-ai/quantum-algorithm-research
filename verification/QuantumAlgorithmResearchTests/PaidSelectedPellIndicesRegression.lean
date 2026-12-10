import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSelectedPellIndices
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- One actual machine precedes every original precision, target and incumbent.
-- The cache is exactly the original score; no decoded field or child Run is supplied.
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix) (i : PellRationalSelection.Index k),
 Runs M (PellScoredScanState.encode k A ⟨i,[]⟩)
  (natBits k++(natBits i.1.1++(natBits i.1.2.1++natBits i.1.2.2)))
  (coef*(1+(PellScoredScanState.encode k A ⟨i,[]⟩).length)^3)
  (coef*(1+(PellScoredScanState.encode k A ⟨i,[]⟩).length)^3) :=
 PaidSelectedPellIndices.raw_indices

-- Specializing the same machine at the actual selected index changes no ABI.
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix),
 let i:=RedundantPellSelection.selected k A
 Runs M (PellScoredScanState.encode k A ⟨i,[]⟩)
  (natBits k++(natBits i.1.1++(natBits i.1.2.1++natBits i.1.2.2)))
  (coef*(1+(PellScoredScanState.encode k A ⟨i,[]⟩).length)^3)
  (coef*(1+(PellScoredScanState.encode k A ⟨i,[]⟩).length)^3) := by
 obtain ⟨states,coef,M,hcoef,hM⟩:=PaidSelectedPellIndices.raw_indices
 exact ⟨states,coef,M,hcoef,fun k A=>hM k A (RedundantPellSelection.selected k A)⟩

-- The source physically consumes the sign and duplicate precision. Neither is
-- assumed equal to the outer precision for the generic parser contract.
example (context : Bits) (A : MatrixCodec.Matrix) (k duplicateK r s t : ℕ)
 (b : Bool) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSelectedPellIndices.program
  (PaidSelectedPellIndices.initial context A k duplicateK r s t b x)
  ⟨none,default,Function.update (fun _=>[]) PaidSelectedPellIndices.outputSlot
   (natBits k++(natBits r++(natBits s++natBits t))).reverse⟩
  (PaidSelectedPellIndices.budget context A k duplicateK r s t b x) :=
 PaidSelectedPellIndices.source_exec context A k duplicateK r s t b x

example (k r s t : ℕ) (j : PaidSelectedPellIndices.Slot) (h:j≠PaidSelectedPellIndices.outputSlot) :
 PaidSelectedPellIndices.finalState k r s t j=[] := by simp [PaidSelectedPellIndices.finalState,h]

example (context : Bits) (A : MatrixCodec.Matrix) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSelectedPellIndices.program
  (PaidSelectedPellIndices.initial context A 0 0 0 0 0 true x)
  ⟨none,default,PaidSelectedPellIndices.finalState 0 0 0 0⟩
  (PaidSelectedPellIndices.budget context A 0 0 0 0 0 true x) :=
 PaidSelectedPellIndices.source_exec context A 0 0 0 0 0 true x

example : Fintype PaidSelectedPellIndices.Slot := inferInstance
noncomputable example : Fintype PaidSelectedPellIndices.Local := inferInstance
