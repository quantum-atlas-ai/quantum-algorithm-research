import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScoredScanIteration
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellCountedScanInput
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Complete actual scanning from a prepared canonical State alone.
A real token counter and dynamic framing produce the counted loop's input.
The original raw matrix/precision initializer and opcode projection remain
separate obligations. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanPipeline

theorem pending_length_le (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k) :
 s.pending.length≤(PellScoredScanState.encode k A s).length := by
 have h:=PaidPellTokenCount.length_le_input (s.pending.map PaidPellTokenCount.ofIndex)
 rw [PaidPellTokenCount.input_indices,List.length_map] at h
 exact h.trans (PaidPellScoredScanIteration.input_components k A s).2.2

theorem iteration_budget_mono (P : PaidScoredRecordUpdate.Constants) (CU CB n q : ℕ)
 {a b : ℕ} (hab : a≤b) :
 PaidPellScoredScanIteration.sizeBudget P CU CB n q a≤
 PaidPellScoredScanIteration.sizeBudget P CU CB n q b := by
 unfold PaidPellScoredScanIteration.sizeBudget PaidPellScoredScanIteration.budgetBase
 gcongr

def sizeBudget (P : PaidScoredRecordUpdate.Constants) (CU CB CC n q : ℕ) : ℕ :=
 PaidPellCountedScanInput.sizeBudget CC n+PaidPellScoredScanIteration.sizeBudget P CU CB n q n+1

/-- Same fixed machine before all original targets and canonical states. The
caller provides no count, outer frame, current score, or subroutine run. -/
theorem raw_scan :
 ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (CU CB CC coef : ℕ)
  (M : TM0.Machine Symbol (Fin (states+1))),0<CU ∧ 0<CB ∧ 0<CC ∧ 0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k),
 Runs M (PellScoredScanState.encode k A s)
  (PellScoredScanState.encode k A
   ⟨RedundantOrder.scan (RedundantPellSelection.scores k A) s.incumbent s.pending,[]⟩)
  (coef*sizeBudget P CU CB CC (PellScoredScanState.encode k A s).length (PellGateParameters.denominator k))
  (coef*sizeBudget P CU CB CC (PellScoredScanState.encode k A s).length (PellGateParameters.denominator k)) := by
 obtain ⟨qF,CC,CF,F,hCC,hCF,hF⟩:=PaidPellCountedScanInput.raw_prepare
 obtain ⟨qL,P,CU,CB,CL,L,hCU,hCB,hCL,hL⟩:=PaidPellScoredScanIteration.raw_complete
 let coef:=CF+CL+1
 refine ⟨(qF+1)+qL,P,CU,CB,CC,coef,@composeMachine qF qL F L,hCU,hCB,hCC,by dsimp [coef];omega,?_⟩
 intro k A s
 let n:=(PellScoredScanState.encode k A s).length
 let q:=PellGateParameters.denominator k
 let U:=PaidPellCountedScanInput.sizeBudget CC n
 let V:=PaidPellScoredScanIteration.sizeBudget P CU CB n q n
 let total:=sizeBudget P CU CB CC n q
 have hf:=hF k A s
 have hm:=Nat.mul_le_mul_left CL (iteration_budget_mono P CU CB n q (pending_length_le k A s))
 have hl:=runs_mono (hL k A s) hm hm
 have ht : CF*U+CL*V+1≤coef*total := by
  change CF*U+CL*V+1≤(CF+CL+1)*(U+V+1)
  nlinarith only [Nat.zero_le (CF*V),Nat.zero_le (CL*U),Nat.zero_le CF,Nat.zero_le CL,Nat.zero_le U,Nat.zero_le V]
 exact compose_runs F L (PellScoredScanState.encode k A s)
  (natBits s.pending.length++framed (PellScoredScanState.encode k A s))
  (PellScoredScanState.encode k A
   ⟨RedundantOrder.scan (RedundantPellSelection.scores k A) s.incumbent s.pending,[]⟩)
  (CF*U) (CF*U) (CL*V) (CL*V) (coef*total) (coef*total) hf hl ht (by omega) (by omega)

/-- Actual complete original scan from its prepared initial State, with no
external count or loop-input header. Constructing that State is still unpaid
by this contract and must be connected to the original input separately. -/
theorem raw_initial_scan :
 ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (CU CB CC coef : ℕ)
  (M : TM0.Machine Symbol (Fin (states+1))),0<CU ∧ 0<CB ∧ 0<CC ∧ 0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix),
 Runs M (PellScoredScanState.encode k A (PellScoredScanState.initial k))
  (PellScoredScanState.encode k A ⟨RedundantPellSelection.selected k A,[]⟩)
  (coef*sizeBudget P CU CB CC (PellScoredScanState.encode k A (PellScoredScanState.initial k)).length
   (PellGateParameters.denominator k))
  (coef*sizeBudget P CU CB CC (PellScoredScanState.encode k A (PellScoredScanState.initial k)).length
   (PellGateParameters.denominator k)) := by
 obtain ⟨states,P,CU,CB,CC,coef,M,hCU,hCB,hCC,hcoef,hM⟩:=raw_scan
 refine ⟨states,P,CU,CB,CC,coef,M,hCU,hCB,hCC,hcoef,?_⟩
 intro k A
 exact hM k A (PellScoredScanState.initial k)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanPipeline
