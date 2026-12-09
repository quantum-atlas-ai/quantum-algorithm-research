import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidReciprocalPellIndex
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ N : ℕ,
 Runs M (natBits N) (natBits (PellGateParameters.firstIndex (32*N)))
  (coef*((1+N)^4+(1+32*N)^10+1)) (coef*((1+N)^4+(1+32*N)^10+1)) :=
 PaidReciprocalPellIndex.raw_index
example (N : ℕ) : PellGateParameters.precisionThreshold (1/(N:ℚ))=32*N := PaidReciprocalPellIndex.threshold_eq N
example (N : ℕ) : PellGateParameters.precisionIndex (1/(N:ℚ))=PellGateParameters.firstIndex (32*N) :=
 PaidReciprocalPellIndex.precisionIndex_eq N
example (N : ℕ) (hN:0<N) : 32*N≤PellGateParameters.denominator (PaidReciprocalPellIndex.index N) ∧
 PellGateParameters.denominator (PaidReciprocalPellIndex.index N)<96*N := PaidReciprocalPellIndex.denominator_bounds N hN
example (N : ℕ) : PaidReciprocalPellIndex.index N≤32*N := PaidReciprocalPellIndex.index_le N
example (N : ℕ) : (natBits (PaidReciprocalPellIndex.index N)).length≤64*N+1 := PaidReciprocalPellIndex.output_length N
example : PaidReciprocalPellIndex.index 0=0 := rfl
example : PellGateParameters.precisionThreshold (1:ℚ)=32 := by simpa using PaidReciprocalPellIndex.threshold_eq 1
