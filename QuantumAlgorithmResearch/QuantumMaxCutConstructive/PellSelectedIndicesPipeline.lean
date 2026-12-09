import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanColdPipeline
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSelectedPellIndices
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Compose actual original-input selection with paid complete-state index
projection. The cached score, payload and framing are produced and consumed
inside the same run; none is an input premise. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedIndicesPipeline

def width (n q : ℕ) := PellScoredScanState.stateWidth n n 0 q

def budget (P : PellScoredScanColdPipeline.Constants) (n q : ℕ) :=
 PellScoredScanColdPipeline.sizeBudget P n q+(1+width n q)^3+1

theorem state_width_bound (a K n q : ℕ) (ha:a≤n) (hK:K≤n) :
 PellScoredScanState.stateWidth a K 0 q≤width n q := by
 unfold width PellScoredScanState.stateWidth PellScoredScanState.recordWidth
  PellScoredScanState.inputWidth IndexedScoreResources.outputWidth
 omega

/-- Every possible completed incumbent satisfies the same bound, including
its original cached score. No assumption about which candidate won is used. -/
theorem completed_state_length (k : ℕ) (A : MatrixCodec.Matrix) (i : PellRationalSelection.Index k) :
 (PellScoredScanState.encode k A ⟨i,[]⟩).length≤
 width (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k) := by
 have h:=PellScoredScanState.encode_length k A ⟨i,[]⟩
 have hA:(MatrixCodec.encode A).length≤(MatrixCodec.encode A++natBits k).length:=by
  simp only [List.length_append];omega
 have hK:(natBits k).length≤(MatrixCodec.encode A++natBits k).length:=by
  simp only [List.length_append];omega
 simpa only [PellScoredScanState.pendingWord,List.flatMap_nil,List.length_nil] using
  h.trans (state_width_bound _ _ _ _ hA hK)

theorem selected_state_length (k : ℕ) (A : MatrixCodec.Matrix) :
 (PellScoredScanState.encode k A ⟨RedundantPellSelection.selected k A,[]⟩).length≤
 width (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k) :=
 completed_state_length k A _

/-- Shared composition estimate. Both child programs are fixed before inputs;
this auxiliary contract is closed internally by `raw_selected_indices`. -/
private theorem compose_indices {qS qI : ℕ}
 (S : TM0.Machine Symbol (Fin (qS+1))) (I : TM0.Machine Symbol (Fin (qI+1)))
 (P : PellScoredScanColdPipeline.Constants) (CS CI : ℕ)
 (hS:∀ k A,Runs S (MatrixCodec.encode A++natBits k)
  (PellScoredScanState.encode k A ⟨RedundantPellSelection.selected k A,[]⟩)
  (CS*PellScoredScanColdPipeline.sizeBudget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k))
  (CS*PellScoredScanColdPipeline.sizeBudget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k)))
 (hI:∀ k A (i : PellRationalSelection.Index k),Runs I (PellScoredScanState.encode k A ⟨i,[]⟩)
  (natBits k++(natBits i.1.1++(natBits i.1.2.1++natBits i.1.2.2)))
  (CI*(1+(PellScoredScanState.encode k A ⟨i,[]⟩).length)^3)
  (CI*(1+(PellScoredScanState.encode k A ⟨i,[]⟩).length)^3))
 (k : ℕ) (A : MatrixCodec.Matrix) :
 Runs (@composeMachine qS qI S I) (MatrixCodec.encode A++natBits k)
  (natBits k++(natBits (RedundantPellSelection.selected k A).1.1++
   (natBits (RedundantPellSelection.selected k A).1.2.1++natBits (RedundantPellSelection.selected k A).1.2.2)))
  ((CS+CI+1)*budget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k))
  ((CS+CI+1)*budget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k)) := by
 let i:=RedundantPellSelection.selected k A
 let word:=PellScoredScanState.encode k A ⟨i,[]⟩
 let out:=natBits k++(natBits i.1.1++(natBits i.1.2.1++natBits i.1.2.2))
 let n:=(MatrixCodec.encode A++natBits k).length
 let q:=PellGateParameters.denominator k
 let B:=PellScoredScanColdPipeline.sizeBudget P n q
 let H:=(1+width n q)^3
 let D:=budget P n q
 have hlen:word.length≤width n q:=completed_state_length k A i
 have hsize:(1+word.length)^3≤H:=Nat.pow_le_pow_left (Nat.add_le_add_left hlen 1) 3
 have hi:=runs_mono (hI k A i) (Nat.mul_le_mul_left CI hsize) (Nat.mul_le_mul_left CI hsize)
 have hB:B≤D:=by dsimp [D,budget,B,H];omega
 have hH:H≤D:=by dsimp [D,budget,B,H];omega
 have hD:1≤D:=by dsimp [D,budget];omega
 have ht:CS*B+CI*H+1≤(CS+CI+1)*D:=by
  calc
   _≤CS*D+CI*D+D:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CS hB) (Nat.mul_le_mul_left CI hH)) hD
   _=(CS+CI+1)*D:=by ring
 have hsS:CS*B≤(CS+CI+1)*D:=Nat.mul_le_mul (by omega) hB
 have hsI:CI*H≤(CS+CI+1)*D:=Nat.mul_le_mul (by omega) hH
 exact compose_runs S I (MatrixCodec.encode A++natBits k) word out _ _ _ _ _ _ (hS k A) hi ht hsS hsI

/-- One fixed actual raw machine before all original matrices and precisions.
The selector produces the complete state, then the actual projection consumes
its score, context and payload to return the four original selected fields. -/
theorem raw_selected_indices :
 ∃ (states : ℕ) (P : PellScoredScanColdPipeline.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ (k : ℕ) (A : MatrixCodec.Matrix),
 Runs M (MatrixCodec.encode A++natBits k)
  (natBits k++(natBits (RedundantPellSelection.selected k A).1.1++
   (natBits (RedundantPellSelection.selected k A).1.2.1++natBits (RedundantPellSelection.selected k A).1.2.2)))
  (coef*budget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k))
  (coef*budget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k)) := by
 obtain ⟨qS,P,CS,S,hCS,hS⟩:=PellScoredScanColdPipeline.raw_selected_state
 obtain ⟨qI,CI,I,hCI,hI⟩:=PaidSelectedPellIndices.raw_indices
 refine ⟨(qS+1)+qI,P,CS+CI+1,@composeMachine qS qI S I,by omega,?_⟩
 exact compose_indices S I P CS CI hS hI

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedIndicesPipeline
