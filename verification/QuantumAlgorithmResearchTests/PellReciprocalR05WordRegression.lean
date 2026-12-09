import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellReciprocalR05Word
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example : ∃ (states : ℕ) (P : PellReciprocalR05Word.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ (A : MatrixCodec.Matrix) (N : ℕ),
 Runs M (MatrixCodec.encode A++natBits N)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0:Fin 1)
   (RedundantPellSelection.codes (PellGateParameters.firstIndex (32*N)) A)))
  (coef*PellReciprocalR05Word.budget P (MatrixCodec.encode A++natBits N).length N)
  (coef*PellReciprocalR05Word.budget P (MatrixCodec.encode A++natBits N).length N) :=
 PellReciprocalR05Word.raw_word

example : PellReciprocalR05Word.qCap 0=1 := rfl
example (N : ℕ) : PellGateParameters.denominator (PellGateParameters.firstIndex (32*N)) ≤
 96*N+1 := PellReciprocalR05Word.denominator_bound N
