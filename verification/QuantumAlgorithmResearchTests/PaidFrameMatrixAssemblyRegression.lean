import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFrameMatrixAssembly
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearchTests.PaidFrameMatrixAssemblyRegression
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

example (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (south : Bool) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFrameMatrixAssembly.program (PaidFrameMatrixAssembly.initial r0 r1 major south)
  ⟨none,default,PaidFrameMatrixAssembly.finalState r0 r1 major south⟩
  (PaidFrameMatrixAssembly.budget r0 r1 major south) := PaidFrameMatrixAssembly.source_exec r0 r1 major south

example (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (south : Bool) :
 PaidFrameMatrixAssembly.finalState r0 r1 major south PaidFrameMatrixAssembly.outputSlot=
  (CandidateMatrixData.encodeParts (FrameMatrixData.parts r0 r1 major south)).reverse :=
 PaidFrameMatrixAssembly.output r0 r1 major south

example (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 FrameMatrixData.parts r0 r1 major false 0=major ∧
 FrameMatrixData.parts r0 r1 major false 1=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0 ∧
 FrameMatrixData.parts r0 r1 major false 2=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg r0 ∧
 FrameMatrixData.parts r0 r1 major false 3=r1 := ⟨rfl,rfl,rfl,rfl⟩
example (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 FrameMatrixData.parts r0 r1 major true 0=r0 ∧
 FrameMatrixData.parts r0 r1 major true 1=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg r1 ∧
 FrameMatrixData.parts r0 r1 major true 2=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg major ∧
 FrameMatrixData.parts r0 r1 major true 3=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0 := ⟨rfl,rfl,rfl,rfl⟩

/-- A genuine untouched original remains as residue; this helper does not
claim a clean raw output or discard the other source banks. -/
example (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidFrameMatrixAssembly.finalState r0 r1 major false PaidFrameMatrixAssembly.r0Slot=
  (RedundantGridTable.encode r0).reverse := by
 unfold PaidFrameMatrixAssembly.finalState
 rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside]
 · rfl
 · intro k;cases k with
   | part i=>fin_cases i <;> decide
   | _=>simp [PaidFrameMatrixAssembly.branchMap,PaidFrameMatrixAssembly.r0Slot,PaidFrameMatrixAssembly.outputSlot]

example {k : ℕ} {r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (h0:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound k r0) (h1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound k r1) (hm:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound k major) (south : Bool) :
 PaidFrameMatrixAssembly.budget r0 r1 major south≤ PaidFrameMatrixAssembly.sizeBudget k :=
 PaidFrameMatrixAssembly.budget_bound h0 h1 hm south
example (j : ℕ) (y : VectorNormRadiusData.Vec) :
 PaidFrameMatrixAssembly.finalState (FrameMatrixData.r0 j y) (FrameMatrixData.r1 j y) (FrameMatrixData.major j y)
  (FrameMatrixData.south y) PaidFrameMatrixAssembly.outputSlot=(FrameMatrixData.encode j y).reverse :=
 PaidFrameMatrixAssembly.output _ _ _ _
end QuantumAlgorithmResearchTests.PaidFrameMatrixAssemblyRegression
