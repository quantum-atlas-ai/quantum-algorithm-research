import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellReciprocalR05Word
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05WireWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! An actual wire-specific R05 producer from the original rational matrix
and integer reciprocal accuracy. Neither a precision index, threshold nor
answer word is an input; all preparation and emission costs are retained. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellReciprocalR05WireWord
structure Constants where
 indexCoef : ℕ
 initializerCoef : ℕ
 word : PellSelectedR05WireWord.Constants

def input (w : ℕ) (A : MatrixCodec.Matrix) (N : ℕ) := natBits w++(MatrixCodec.encode A++natBits N)
def initializerTime (P : Constants) (n N : ℕ) :=
 P.initializerCoef*PellAccuracyInputResources.sizeBudget P.indexCoef n N
def stageBudget (P : Constants) (n N : ℕ) := PaidNaturalPrefixCall.sizeBudget n
 (PellAccuracyInputResources.outWidth n N) (initializerTime P n N)
def budget (P : Constants) (n N : ℕ) := stageBudget P n N+
 PellSelectedR05WireWord.budget P.word (n+PellAccuracyInputResources.outWidth n N) (PellReciprocalR05Word.qCap N)+1

/-- The dimension only types a legal runtime wire. It is not an extra field,
header or validity flag supplied to the producer. N=0 is also a total run. -/
theorem raw_word :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (A : MatrixCodec.Matrix) (N : ℕ),
 Runs M (input w A N)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w
   (RedundantPellSelection.codes (PaidReciprocalPellIndex.index N) A)))
  (coef*budget P (input w A N).length N) (coef*budget P (input w A N).length N) := by
 obtain ⟨qI,CS,CI,I,hCS,hCI,hI⟩:=PellAccuracyInputResources.raw_input
 obtain ⟨qL,CL,L,hCL,hL⟩:=PaidNaturalPrefixCall.raw_lift I
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=PellSelectedR05WireWord.raw_word
 let P:Constants:=⟨CS,CI,PW⟩
 let coef:=CL+CW+1
 refine ⟨(qL+1)+qW,P,coef,@composeMachine qL qW L W,by dsimp [coef];omega,?_⟩
 intro d w A N
 let n:=(input w A N).length
 let k:=PaidReciprocalPellIndex.index N
 let old:=MatrixCodec.encode A++natBits N
 let prepared:=MatrixCodec.encode A++natBits k
 let t:=CI*PellAccuracyInputResources.sizeBudget CS old.length N
 let U:=stageBudget P n N
 let V:=PellSelectedR05WireWord.budget PW (n+PellAccuracyInputResources.outWidth n N) (PellReciprocalR05Word.qCap N)
 let D:=budget P n N
 have hn:old.length ≤ n:=by
  dsimp [old,n,input]
  simp only [List.length_append]
  omega
 have hp:(natBits (w:ℕ)).length ≤ n:=by
  dsimp [n,input]
  simp only [List.length_append]
  omega
 have ho:prepared.length ≤ PellAccuracyInputResources.outWidth n N:=
  (PellAccuracyInputResources.output_length A N).trans (PellAccuracyInputResources.outWidth_mono hn (le_refl N))
 have ht:t ≤ initializerTime P n N:=
  Nat.mul_le_mul_left CI (PellAccuracyInputResources.sizeBudget_mono CS hn (le_refl N))
 have hlift:=hL w old prepared t t (hI A N)
 have hLiftBound:=Nat.mul_le_mul_left CL
  (PaidNaturalPrefixCall.sizeBudget_mono (le_refl n) ho ht)
 have hl:=runs_mono hlift hLiftBound hLiftBound
 have hwordInput:(natBits (w:ℕ)++prepared).length ≤ n+PellAccuracyInputResources.outWidth n N:=by
  simp only [List.length_append]
  omega
 have hm:=Nat.mul_le_mul_left CW
  (PellSelectedR05WireWord.budget_mono PW hwordInput (PellReciprocalR05Word.denominator_bound N))
 have hw:=runs_mono (hW d w k A) hm hm
 have hU:U ≤ D:=by change U ≤ U+V+1;omega
 have hV:V ≤ D:=by change V ≤ U+V+1;omega
 have hD:1 ≤ D:=by change 1 ≤ U+V+1;omega
 have htime:CL*U+CW*V+1 ≤ coef*D:=by
  calc
   _ ≤ CL*D+CW*D+D:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CL hU) (Nat.mul_le_mul_left CW hV)) hD
   _ = coef*D:=by dsimp [coef];ring
 exact compose_runs L W (input w A N) (natBits (w:ℕ)++prepared)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w (RedundantPellSelection.codes k A))) _ _ _ _ _ _
  hl hw htime (Nat.mul_le_mul (by dsimp [coef];omega) hU) (Nat.mul_le_mul (by dsimp [coef];omega) hV)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellReciprocalR05WireWord
