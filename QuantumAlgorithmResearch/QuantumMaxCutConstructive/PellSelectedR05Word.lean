import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedIndicesPipeline
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshWordResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual R05 gate word for the original selected candidate from matrix/k
alone. Selection, cached-score cleanup, index projection, three address calls
and physical header/record emission are all internally chosen actual machines.
This is the finite one-qubit selection word, not the complete graph solver. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05Word
structure Constants where
 selection : PellScoredScanColdPipeline.Constants
 word : PellMeshWordResources.Constants

def paramsWidth (q : ℕ) := 8*q+4
def paramsWord (k : ℕ) (i : PellRationalSelection.Index k) :=
 natBits k++(natBits i.1.1++(natBits i.1.2.1++natBits i.1.2.2))
def budget (P : Constants) (n q : ℕ) := PellSelectedIndicesPipeline.budget P.selection n q+
 PellMeshWordResources.budget P.word (paramsWidth q) q (3*q)+1

theorem params_length (k : ℕ) (i : PellRationalSelection.Index k) :
 (paramsWord k i).length ≤ paramsWidth (PellGateParameters.denominator k) := by
 have hk:=PellGateParameters.denominator_ge_index k
 have hr:=i.1.1.isLt
 have hs:=i.1.2.1.isLt
 have ht:=i.1.2.2.isLt
 have hkB:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le k
 have hrB:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (i.1.1:ℕ)
 have hsB:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (i.1.2.1:ℕ)
 have htB:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (i.1.2.2:ℕ)
 simp only [paramsWord,paramsWidth,List.length_append,natBits_length]
 omega

theorem coordinate_sum_bound (k : ℕ) (i : PellRationalSelection.Index k) :
 (i.1.1:ℕ)+i.1.2.1+i.1.2.2 ≤ 3*PellGateParameters.denominator k := by
 have hr:=i.1.1.isLt
 have hs:=i.1.2.1.isLt
 have ht:=i.1.2.2.isLt
 omega

/-- The raw word uses the original selected codes and original R05 codec.
All machines and constants precede every original matrix and precision; no
seed, score/cache, selected index, mesh address, header or run is supplied. -/
theorem raw_selected_word :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix), Runs M (MatrixCodec.encode A++natBits k)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0 : Fin 1) (RedundantPellSelection.codes k A)))
  (coef*budget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k))
  (coef*budget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k)) := by
 obtain ⟨qS,PS,CS,S,hCS,hS⟩:=PellSelectedIndicesPipeline.raw_selected_indices
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=PellMeshWordResources.raw_word
 let P:Constants:=⟨PS,PW⟩
 let coef:=CS+CW+1
 refine ⟨(qS+1)+qW,P,coef,@composeMachine qS qW S W,by dsimp [coef];omega,?_⟩
 intro k A
 let i:=RedundantPellSelection.selected k A
 let n:=(MatrixCodec.encode A++natBits k).length
 let q:=PellGateParameters.denominator k
 let U:=PellSelectedIndicesPipeline.budget PS n q
 let V:=PellMeshWordResources.budget PW (paramsWidth q) q (3*q)
 let D:=budget P n q
 have hbound:=Nat.mul_le_mul_left CW
  (PellMeshWordResources.budget_mono PW q (params_length k i) (coordinate_sum_bound k i))
 have hw:=runs_mono (hW k i.1.1 i.1.2.1 i.1.2.2) hbound hbound
 change Runs W (paramsWord k i)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0 : Fin 1) (RedundantPellSelection.codes k A))) (CW*V) (CW*V) at hw
 have hU:U ≤ D:=by dsimp [D,budget,P,U,V];omega
 have hV:V ≤ D:=by dsimp [D,budget,P,U,V];omega
 have hD:1 ≤ D:=by dsimp [D,budget];omega
 have htime:CS*U+CW*V+1 ≤ coef*D:=by
  calc
   _ ≤ CS*D+CW*D+D:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CS hU) (Nat.mul_le_mul_left CW hV)) hD
   _ = coef*D:=by dsimp [coef];ring
 exact compose_runs S W (MatrixCodec.encode A++natBits k) (paramsWord k i)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0 : Fin 1) (RedundantPellSelection.codes k A))) _ _ _ _ _ _
  (hS k A) hw htime (Nat.mul_le_mul (by dsimp [coef];omega) hU) (Nat.mul_le_mul (by dsimp [coef];omega) hV)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05Word
