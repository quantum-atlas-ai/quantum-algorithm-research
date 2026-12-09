import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05Word
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution

-- Entire actual original-input route: no State, cached score, chosen index,
-- mesh address, header, loop frame, parameter table or child execution input.
example : ∃ (states : ℕ) (P : PellSelectedR05Word.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ (k : ℕ) (A : MatrixCodec.Matrix),
 Runs M (MatrixCodec.encode A++natBits k)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0 : Fin 1) (RedundantPellSelection.codes k A)))
  (coef*PellSelectedR05Word.budget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k))
  (coef*PellSelectedR05Word.budget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k)) :=
 PellSelectedR05Word.raw_selected_word

-- Both signs give the empty original code list at k=0. Coupled with the
-- all-k machine contract above, its emitted bytes decode to an empty word.
example (A : MatrixCodec.Matrix) :
 FiniteAlgorithmContract.decodeWord 1
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0:Fin 1) (RedundantPellSelection.codes 0 A)))=
 some ([] : List (LocalGate 1)) := by
 have hden:PellGateParameters.denominator 0=1:=by decide
 have hz (r : ℕ) : PellGateParameters.meshIndex 0 r=0:=by
  have h:=PellGateParameters.meshIndex_lt 0 r
  rw [hden] at h
  omega
 have hc:RedundantPellSelection.codes 0 A=[]:=by
  simp only [RedundantPellSelection.codes,PellGateParameters.meshCodes,hz,
   PellGateParameters.zCodes,PellGateParameters.yCodes,List.replicate_zero,List.append_nil]
 rw [FiniteAlgorithmContract.decodeWord_wordBits,hc]
 rfl
