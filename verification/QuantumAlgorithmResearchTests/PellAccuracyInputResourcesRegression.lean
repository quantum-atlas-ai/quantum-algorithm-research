import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellAccuracyInputResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The only accuracy data are the original N field, with no k/threshold/run.
example : ∃ (states C coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ (A : MatrixCodec.Matrix) (N : ℕ), Runs M (MatrixCodec.encode A++natBits N)
  (MatrixCodec.encode A++natBits (PellGateParameters.firstIndex (32*N)))
  (coef*PellAccuracyInputResources.sizeBudget C (MatrixCodec.encode A++natBits N).length N)
  (coef*PellAccuracyInputResources.sizeBudget C (MatrixCodec.encode A++natBits N).length N) :=
 PellAccuracyInputResources.raw_input

example (C : ℕ) {n n' N N' : ℕ} (hn:n ≤ n') (hN:N ≤ N') :
 PellAccuracyInputResources.sizeBudget C n N ≤ PellAccuracyInputResources.sizeBudget C n' N' :=
 PellAccuracyInputResources.sizeBudget_mono C hn hN
