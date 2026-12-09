import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellAccuracyInputResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05BudgetMonotonicity
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual R05 word from the original matrix and integer accuracy denominator.
The threshold 32N and original first-crossing index are produced inside this
run. The full original selection/word budget is bounded using q≤96N+1. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellReciprocalR05Word
structure Constants where
 indexCoef : ℕ
 word : PellSelectedR05Word.Constants

def qCap (N : ℕ) := 96*N+1
def budget (P : Constants) (n N : ℕ) := PellAccuracyInputResources.sizeBudget P.indexCoef n N+
 PellSelectedR05Word.budget P.word (PellAccuracyInputResources.outWidth n N) (qCap N)+1

theorem denominator_bound (N : ℕ) :
 PellGateParameters.denominator (PaidReciprocalPellIndex.index N) ≤ qCap N := by
 by_cases hz:N=0
 · subst N
   decide
 · have h:=PaidReciprocalPellIndex.denominator_bounds N (by omega)
   unfold qCap
   omega

/-- Every original input has one fixed actual machine, including N=0.
Quality interpretations of reciprocal accuracy separately require N>0. -/
theorem raw_word :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (A : MatrixCodec.Matrix) (N : ℕ), Runs M (MatrixCodec.encode A++natBits N)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0:Fin 1)
   (RedundantPellSelection.codes (PaidReciprocalPellIndex.index N) A)))
  (coef*budget P (MatrixCodec.encode A++natBits N).length N)
  (coef*budget P (MatrixCodec.encode A++natBits N).length N) := by
 obtain ⟨qI,CS,CI,I,hCS,hCI,hI⟩:=PellAccuracyInputResources.raw_input
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=PellSelectedR05Word.raw_selected_word
 let P:Constants:=⟨CS,PW⟩
 let coef:=CI+CW+1
 refine ⟨(qI+1)+qW,P,coef,@composeMachine qI qW I W,by dsimp [coef];omega,?_⟩
 intro A N
 let n:=(MatrixCodec.encode A++natBits N).length
 let k:=PaidReciprocalPellIndex.index N
 let U:=PellAccuracyInputResources.sizeBudget CS n N
 let V:=PellSelectedR05Word.budget PW (PellAccuracyInputResources.outWidth n N) (qCap N)
 let D:=budget P n N
 have hwidth:=PellAccuracyInputResources.output_length A N
 have hm:=Nat.mul_le_mul_left CW
  (PellSelectedR05BudgetMonotonicity.budget_mono PW hwidth (denominator_bound N))
 have hw:=runs_mono (hW k A) hm hm
 have hU:U ≤ D:=by dsimp [D,budget,P,U,V];omega
 have hV:V ≤ D:=by dsimp [D,budget,P,U,V];omega
 have hD:1 ≤ D:=by dsimp [D,budget];omega
 have ht:CI*U+CW*V+1 ≤ coef*D:=by
  calc
   _ ≤ CI*D+CW*D+D:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CI hU) (Nat.mul_le_mul_left CW hV)) hD
   _ = coef*D:=by dsimp [coef];ring
 exact compose_runs I W (MatrixCodec.encode A++natBits N) (MatrixCodec.encode A++natBits k)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0:Fin 1) (RedundantPellSelection.codes k A))) _ _ _ _ _ _
  (hI A N) hw ht (Nat.mul_le_mul (by dsimp [coef];omega) hU) (Nat.mul_le_mul (by dsimp [coef];omega) hV)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellReciprocalR05Word
