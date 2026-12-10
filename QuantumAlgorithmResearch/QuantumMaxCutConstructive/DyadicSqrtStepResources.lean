import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtStep
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtGuard
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtStepBounds
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Actual uniform dyadic step from its original six fields. All child machines
are selected internally, and all width-dependent copying, assembly, simulation,
branching and cleanup costs remain in the original-input envelope. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtStepResources

structure Constants where
 even : ℕ
 odd : ℕ
 guardCoef : ℕ
 guard : PaidDyadicSqrtGuard.Constants

def guardTime (P : Constants) (n : ℕ) :=
 P.guardCoef*PaidDyadicSqrtGuard.sizeBudget P.guard (3*DyadicSqrtStepBounds.width n)
def sizeBudget (P : Constants) (n : ℕ) := DyadicSqrtStepBounds.sizeBudget P.even P.odd n (guardTime P n)

theorem source_budget_bound (c20 c21 : ℕ) (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b time : ℕ) :
 PaidDyadicSqrtStep.budget c20 c21 q a b time ≤ DyadicSqrtStepBounds.sourceSize c20 c21 (DyadicSqrtStepBounds.input q a b).length time := by
 let n:=(DyadicSqrtStepBounds.input q a b).length
 let W:=DyadicSqrtStepBounds.width n
 obtain ⟨hq,_,_,he,ho,hd⟩:=DyadicSqrtStepBounds.candidate_lengths q a b
 have hf:PaidDyadicSqrtInput.budget q a b ≤ 10000*(1+n)^2:=le_rfl
 have hc:PaidDyadicSqrtCandidates.budget c20 c21 a b ≤ PaidDyadicSqrtCandidates.sizeBudget c20 c21 n:=by
  simpa only [PaidDyadicSqrtCandidates.preparedWidth,n,DyadicSqrtStepBounds.input,DyadicSqrtData.encode,
   List.length_append,Nat.add_assoc] using PaidDyadicSqrtCandidates.budget_bound c20 c21 q a b
 have copy_bound (word : Bits) (h:word.length ≤ W) : PaidWordCopy.budget word ≤ 100*(1+W)^2 :=
  (PaidWordCopy.budget_bound word).trans (Nat.mul_le_mul_left 100
   (Nat.pow_le_pow_left (Nat.add_le_add_left h 1) 2))
 have cq:=copy_bound _ hq
 have co:=copy_bound _ ho
 have cd:=copy_bound _ hd
 have pack_bound (x y z : Bits) (hx:x.length ≤ W) (hy:y.length ≤ W) (hz:z.length ≤ W) :
  PaidIndexedScoreInputPack.budget x y z [] ≤ 200*(1+3*W)^2:=by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  apply Nat.mul_le_mul_left 200
  apply Nat.pow_le_pow_left _ 2
  simp only [List.length_nil]
  omega
 have pe:=pack_bound _ _ _ hq he hd
 have po:=pack_bound _ _ _ hq ho hd
 have hi:=DyadicSqrtStepBounds.guard_input_length q a b
 have hg:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (DyadicSqrtGuardData.input q (2*a+1) (2*b)).length time ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (3*W) time:=by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 have drain_bound (word : Bits) (h:word.length ≤ W) : PaidDyadicSqrtStep.drainFee word ≤ W^2+3*W+3:=by
  unfold PaidDyadicSqrtStep.drainFee
  gcongr
 have de:=drain_bound _ he
 have do':=drain_bound _ ho
 unfold PaidDyadicSqrtStep.budget DyadicSqrtStepBounds.sourceSize
 change _ ≤ 10000*(1+n)^2+PaidDyadicSqrtCandidates.sizeBudget c20 c21 n+
  300*(1+W)^2+600*(1+3*W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (3*W) time+20+
  2*(W^2+3*W+3)+1
 omega

/-- A single fixed machine before every rational input and both natural fields.
No prepared bank, guard flag or child execution is an external premise. -/
theorem raw_step :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ),
 Runs M (DyadicSqrtData.encode q (a,b)) (DyadicSqrtData.encode q (DyadicSqrtData.step q (a,b)))
  (coef*sizeBudget P (DyadicSqrtData.encode q (a,b)).length)
  (coef*sizeBudget P (DyadicSqrtData.encode q (a,b)).length) := by
 obtain ⟨q20,c20,M20,hc20,h20⟩:=PaidNaturalAffine.raw_affine 2 0
 obtain ⟨q21,c21,M21,hc21,h21⟩:=PaidNaturalAffine.raw_affine 2 1
 obtain ⟨qG,PG,cG,G,hcG,hG⟩:=PaidDyadicSqrtGuard.raw_guard
 simp only [Nat.add_zero] at h20
 let P:Constants:=⟨c20,c21,cG,PG⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidDyadicSqrtStep.program M20 M21 G) PaidDyadicSqrtStep.rawSlot PaidDyadicSqrtStep.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro q a b
 let n:=(DyadicSqrtStepBounds.input q a b).length
 let t:=guardTime P n
 have hglen:=DyadicSqrtStepBounds.guard_input_length q a b
 have hgfee:cG*PaidDyadicSqrtGuard.sizeBudget PG (DyadicSqrtGuardData.input q (2*a+1) (2*b)).length ≤ t:=by
  exact Nat.mul_le_mul_left cG (PaidDyadicSqrtGuard.sizeBudget_mono PG hglen)
 have hg:=runs_mono (hG q (2*a+1) (2*b)) hgfee hgfee
 obtain ⟨ticks,hr,hclock⟩:=PaidDyadicSqrtStep.source_exec M20 M21 G c20 c21 h20 h21 q a b t t hg
 have h:=hM (PaidDyadicSqrtStep.input q a b) (PaidDyadicSqrtStep.output q a b) ticks default hr
 have hb:=source_budget_bound c20 c21 q a b t
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidDyadicSqrtStep.program M20 M21 G) ticks
  (TM2.init PaidDyadicSqrtStep.rawSlot (PaidDyadicSqrtStep.input q a b).reverse) ≤
  PaidDyadicSqrtStep.budget c20 c21 q a b t at hclock
 change PaidDyadicSqrtStep.budget c20 c21 q a b t ≤
  DyadicSqrtStepBounds.sourceSize c20 c21 n t at hb
 have hout:(PaidDyadicSqrtStep.output q a b).length ≤ DyadicSqrtStepBounds.width n:=by
  rw [PaidDyadicSqrtStep.output_eq_step]
  exact DyadicSqrtStepBounds.output_length q a b
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left hout 1) 2
 have hf:(1+(PaidDyadicSqrtStep.input q a b).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidDyadicSqrtStep.program M20 M21 G) ticks
   (TM2.init PaidDyadicSqrtStep.rawSlot (PaidDyadicSqrtStep.input q a b).reverse)+(1+(PaidDyadicSqrtStep.output q a b).length)^2 ≤ sizeBudget P n:=by
  change (1+n)^2+_+_ ≤ DyadicSqrtStepBounds.sizeBudget c20 c21 n t
  unfold DyadicSqrtStepBounds.sizeBudget
  omega
 have hh:=runs_mono h (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)
 rw [PaidDyadicSqrtStep.output_eq_step] at hh
 exact hh

/-- The same machine advances every original bracket trajectory. The runtime
loop that repeats it is still a separate producer. -/
theorem raw_trajectory_step :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),
 Runs M (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q j))
  (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q (j+1)))
  (coef*sizeBudget P (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q j)).length)
  (coef*sizeBudget P (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q j)).length) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_step
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro q j
 have h:=hM q (DyadicSqrtData.trajectory q j).1 (DyadicSqrtData.trajectory q j).2
 simpa only [DyadicSqrtData.trajectory_succ] using h

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (hm:m ≤ n) : sizeBudget P m ≤ sizeBudget P n := by
 apply DyadicSqrtStepBounds.sizeBudget_mono P.even P.odd hm
 apply Nat.mul_le_mul_left P.guardCoef
 apply PaidDyadicSqrtGuard.sizeBudget_mono P.guard
 unfold DyadicSqrtStepBounds.width DyadicSqrtGuardData.width
 omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtStepResources
