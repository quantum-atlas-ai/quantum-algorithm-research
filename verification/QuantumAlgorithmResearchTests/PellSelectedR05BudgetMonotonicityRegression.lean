import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05BudgetMonotonicity
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The original complete expression, with arbitrary fixed natural constants.
example (P : PellSelectedR05Word.Constants) {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PellSelectedR05Word.budget P n q ≤ PellSelectedR05Word.budget P N Q :=
 PellSelectedR05BudgetMonotonicity.budget_mono P hn hq

-- Both boundaries and equal arguments are valid without positivity premises.
example (P : PellSelectedR05Word.Constants) (n q : ℕ) :
 PellSelectedR05Word.budget P 0 0 ≤ PellSelectedR05Word.budget P n q :=
 PellSelectedR05BudgetMonotonicity.budget_mono P (Nat.zero_le _) (Nat.zero_le _)
example (P : PellSelectedR05Word.Constants) (n q : ℕ) :
 PellSelectedR05Word.budget P n q ≤ PellSelectedR05Word.budget P n q :=
 PellSelectedR05BudgetMonotonicity.budget_mono P (le_refl _) (le_refl _)

-- Numerical q can be uniformly replaced by the actual error-denominator cap.
example (P : PellSelectedR05Word.Constants) {n L q N : ℕ} (hn:n ≤ L) (hq:q ≤ 96*N) :
 PellSelectedR05Word.budget P n q ≤ PellSelectedR05Word.budget P L (96*N) :=
 PellSelectedR05BudgetMonotonicity.budget_mono P hn hq

-- This is the original uniform completed-state width, including cached score.
example {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PellScoredScanState.stateWidth n n 0 q ≤ PellScoredScanState.stateWidth N N 0 Q :=
 PellSelectedR05BudgetMonotonicity.state_width_mono hn hn (le_refl 0) hq

-- The same actual gate-word machine remains fixed before every original
-- matrix/precision and every admissible numerical upper bound. No subroutine
-- execution, selected index, address or frame is supplied to this consumer.
example : ∃ (states : ℕ) (P : PellSelectedR05Word.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix) (L Q : ℕ),
 (MatrixCodec.encode A++natBits k).length ≤ L → PellGateParameters.denominator k ≤ Q →
 Runs M (MatrixCodec.encode A++natBits k)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0 : Fin 1) (RedundantPellSelection.codes k A)))
  (coef*PellSelectedR05Word.budget P L Q) (coef*PellSelectedR05Word.budget P L Q) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PellSelectedR05Word.raw_selected_word
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro k A L Q hn hq
 have hb:=Nat.mul_le_mul_left coef (PellSelectedR05BudgetMonotonicity.budget_mono P hn hq)
 exact runs_mono (hM k A) hb hb
