import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellReciprocalR05WireWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Same machine for every dimension and legal runtime wire. No dimension,
-- legality flag, k, threshold, header or precomputed word is a tape input.
example : ∃ (states : ℕ) (P : PellReciprocalR05WireWord.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (A : MatrixCodec.Matrix) (N : ℕ),
 Runs M (natBits (w:ℕ)++(MatrixCodec.encode A++natBits N))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w
   (RedundantPellSelection.codes (PellGateParameters.firstIndex (32*N)) A)))
  (coef*PellReciprocalR05WireWord.budget P (natBits (w:ℕ)++(MatrixCodec.encode A++natBits N)).length N)
  (coef*PellReciprocalR05WireWord.budget P (natBits (w:ℕ)++(MatrixCodec.encode A++natBits N)).length N) :=
 PellReciprocalR05WireWord.raw_word
