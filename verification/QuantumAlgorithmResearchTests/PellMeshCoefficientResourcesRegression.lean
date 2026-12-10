import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshCoefficientResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The original k field is the only input; no pair, parity, inverse or Runs.
example : ∃ (states : ℕ) (P : PellMeshCoefficientBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ k : ℕ,
 Runs M (natBits k)
  (natBits (PellGateParameters.denominator k)++
   natBits (if Even k then 2*PellGateParameters.denominator k-PellGateParameters.numerator k
    else PellGateParameters.numerator k-PellGateParameters.denominator k))
  (coef*PellMeshCoefficientBounds.sizeBudget P (PellGateParameters.denominator k))
  (coef*PellMeshCoefficientBounds.sizeBudget P (PellGateParameters.denominator k)) :=
 PellMeshCoefficientResources.raw_coefficient

example : ∃ (states : ℕ) (P : PellMeshCoefficientBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 Runs M (natBits 0) (natBits 1++natBits 1)
  (coef*PellMeshCoefficientBounds.sizeBudget P 1) (coef*PellMeshCoefficientBounds.sizeBudget P 1) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PellMeshCoefficientResources.raw_coefficient
 refine ⟨states,P,coef,M,hcoef,?_⟩
 simpa [PellGateParameters.denominator,PellGateParameters.numerator,PellGateParameters.pair,
  PellMeshAddressRecurrence.coefficient] using hM 0

example (P : PellMeshCoefficientBounds.Constants) {m n : ℕ} (h:m ≤ n) :
 PellMeshCoefficientBounds.sizeBudget P m ≤ PellMeshCoefficientBounds.sizeBudget P n :=
 PellMeshCoefficientBounds.sizeBudget_mono P h
