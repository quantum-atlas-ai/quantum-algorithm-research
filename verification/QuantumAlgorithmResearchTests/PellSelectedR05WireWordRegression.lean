import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05WireWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- One fixed actual machine precedes the ambient dimension, original wire,
-- precision and target. The input has no width header or supplied selected index.
example : ∃ (states : ℕ) (P : PellSelectedR05WireWord.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (k : ℕ) (A : MatrixCodec.Matrix),
 Runs M (natBits w.val++(MatrixCodec.encode A++natBits k))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w (RedundantPellSelection.codes k A)))
  (coef*PellSelectedR05WireWord.budget P (natBits w.val++(MatrixCodec.encode A++natBits k)).length
   (PellGateParameters.denominator k))
  (coef*PellSelectedR05WireWord.budget P (natBits w.val++(MatrixCodec.encode A++natBits k)).length
   (PellGateParameters.denominator k)) := PellSelectedR05WireWord.raw_word

example (P : PellSelectedR05WireWord.Constants) {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 PellSelectedR05WireWord.budget P n q ≤ PellSelectedR05WireWord.budget P N Q :=
 PellSelectedR05WireWord.budget_mono P hn hq

example (P : PellSelectedR05WireWord.Constants) (n q : ℕ) :
 PellSelectedR05WireWord.budget P 0 0 ≤ PellSelectedR05WireWord.budget P n q :=
 PellSelectedR05WireWord.budget_mono P (Nat.zero_le _) (Nat.zero_le _)

-- Wire zero is a specialization of that same machine, including precision 0.
example : ∃ (states : ℕ) (P : PellSelectedR05WireWord.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (A : MatrixCodec.Matrix), Runs M (natBits 0++(MatrixCodec.encode A++natBits 0))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0 : Fin 1) (RedundantPellSelection.codes 0 A)))
  (coef*PellSelectedR05WireWord.budget P (natBits 0++(MatrixCodec.encode A++natBits 0)).length
   (PellGateParameters.denominator 0))
  (coef*PellSelectedR05WireWord.budget P (natBits 0++(MatrixCodec.encode A++natBits 0)).length
   (PellGateParameters.denominator 0)) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PellSelectedR05WireWord.raw_word
 exact ⟨states,P,coef,M,hcoef,fun A=>hM 1 0 0 A⟩

example (w k : ℕ) (A : MatrixCodec.Matrix) :
 PellSelectedR05WireWord.input w A k=natBits w++(MatrixCodec.encode A++natBits k) := rfl
