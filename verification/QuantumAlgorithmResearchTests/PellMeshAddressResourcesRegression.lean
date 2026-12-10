import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshAddressResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
-- A single raw machine, selected before both original inputs, computes just
-- the original extended-Euclid mesh index. Both discarded fields are paid.
example : ∃ (states : ℕ) (P : PellMeshColdBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ k r : ℕ,
 Runs M (natBits k++natBits r) (natBits (PellGateParameters.meshIndex k r))
  (coef*PellMeshAddressResources.budget P (natBits k++natBits r).length (PellGateParameters.denominator k) r)
  (coef*PellMeshAddressResources.budget P (natBits k++natBits r).length (PellGateParameters.denominator k) r) :=
 PellMeshAddressResources.raw_address
example : ∃ (states : ℕ) (P : PellMeshColdBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ k : ℕ,
 Runs M (natBits k++natBits 0) (natBits 0)
  (coef*PellMeshAddressResources.budget P (natBits k++natBits 0).length (PellGateParameters.denominator k) 0)
  (coef*PellMeshAddressResources.budget P (natBits k++natBits 0).length (PellGateParameters.denominator k) 0) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PellMeshAddressResources.raw_address
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro k
 simpa [PellMeshAddressRecurrence.meshIndex_eq_mod] using hM k 0
