import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanInitializerResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanPipeline
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual original-input selection: matrix codec plus precision, with no
prepared State, seed/cache, denominator, enumeration, count or header input.
The output is the original selected State; opcode projection is still separate. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanColdPipeline

structure Constants where
 initializer : PellScoredScanInitializerCost.Constants
 scan : PaidScoredRecordUpdate.Constants
 CU : ℕ
 CB : ℕ
 CC : ℕ

theorem prepared_budget_mono (P : PaidScoredRecordUpdate.Constants) (CU CB CC q : ℕ)
 {m n : ℕ} (h : m≤n) :
 PellScoredScanPipeline.sizeBudget P CU CB CC m q≤PellScoredScanPipeline.sizeBudget P CU CB CC n q := by
 have hc : PaidPellScoredScanIteration.width m q≤PaidPellScoredScanIteration.width n q := by
  unfold PaidPellScoredScanIteration.width PellScoredScanState.stateWidth PellScoredScanState.recordWidth
   PellScoredScanState.inputWidth IndexedScoreResources.outputWidth
  omega
 have hw:=Nat.mul_le_mul_left CB (PaidPellScoredScanIteration.sizeBudget_mono P CU q hc)
 unfold PellScoredScanPipeline.sizeBudget PaidPellCountedScanInput.sizeBudget PaidPellCountedScanInput.sourceSize
  PaidPellScoredScanIteration.sizeBudget PaidPellScoredScanIteration.budgetBase Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

def sizeBudget (P : Constants) (n q : ℕ) : ℕ :=
 PellScoredScanInitializerCost.sizeBudget P.initializer n q+
 PellScoredScanPipeline.sizeBudget P.scan P.CU P.CB P.CC (PellScoredScanInitializerBounds.outWidth n q) q+1

/-- Same fixed actual machine before all original targets and precisions.
The original score/cache and entire original candidate stream are produced
inside this run; they are not arguments, assumptions, or initialized banks. -/
theorem raw_selected_state :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix),
 Runs M (MatrixCodec.encode A++natBits k)
  (PellScoredScanState.encode k A ⟨RedundantPellSelection.selected k A,[]⟩)
  (coef*sizeBudget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k))
  (coef*sizeBudget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k)) := by
 obtain ⟨qI,PI,CI,I,hCI,hI⟩:=PellScoredScanInitializerResources.raw_initial_state
 obtain ⟨qS,PS,CU,CB,CC,CS,S,hCU,hCB,hCC,hCS,hS⟩:=PellScoredScanPipeline.raw_initial_scan
 let P : Constants:=⟨PI,PS,CU,CB,CC⟩
 let coef:=CI+CS+1
 refine ⟨(qI+1)+qS,P,coef,@composeMachine qI qS I S,by dsimp [coef];omega,?_⟩
 intro k A
 let n:=(MatrixCodec.encode A++natBits k).length
 let q:=PellGateParameters.denominator k
 let W:=PellScoredScanInitializerBounds.outWidth n q
 let U:=PellScoredScanInitializerCost.sizeBudget PI n q
 let V:=PellScoredScanPipeline.sizeBudget PS CU CB CC W q
 let total:=sizeBudget P n q
 have hi:=hI k A
 have hwidth:=PellScoredScanInitializerBounds.initial_output_length_bound A k
 have hm:=Nat.mul_le_mul_left CS (prepared_budget_mono PS CU CB CC q hwidth)
 have hs:=runs_mono (hS k A) hm hm
 have ht : CI*U+CS*V+1≤coef*total := by
  change CI*U+CS*V+1≤(CI+CS+1)*(U+V+1)
  nlinarith only [Nat.zero_le (CI*V),Nat.zero_le (CS*U),Nat.zero_le CI,Nat.zero_le CS,Nat.zero_le U,Nat.zero_le V]
 exact compose_runs I S (MatrixCodec.encode A++natBits k)
  (PellScoredScanState.encode k A (PellScoredScanState.initial k))
  (PellScoredScanState.encode k A ⟨RedundantPellSelection.selected k A,[]⟩)
  (CI*U) (CI*U) (CS*V) (CS*V) (coef*total) (coef*total) hi hs ht (by omega) (by omega)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanColdPipeline
