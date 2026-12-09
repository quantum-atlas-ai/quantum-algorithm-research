import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshColdResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- A single fixed machine precedes every original k/r. q/c/seed/count frame
-- and every subroutine execution are absent from the input premises.
example : ∃ (states : ℕ) (P : PellMeshColdBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ k r : ℕ,
 Runs M (natBits k++natBits r)
  (natBits (PellGateParameters.denominator k)++
   (natBits (PellMeshAddressRecurrence.coefficient k)++
    natBits (PellGateParameters.address (PellGateParameters.numerator k) (PellGateParameters.denominator k) r)))
  (coef*PellMeshColdBounds.sizeBudget P (natBits k++natBits r).length (PellGateParameters.denominator k) r)
  (coef*PellMeshColdBounds.sizeBudget P (natBits k++natBits r).length (PellGateParameters.denominator k) r) :=
 PellMeshColdResources.raw_address_state

-- q=1,c=q remains valid for every runtime count, with actual loop fees.
example : ∃ (states : ℕ) (P : PellMeshColdBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ r : ℕ,
 Runs M (natBits 0++natBits r) (natBits 1++(natBits 1++natBits 0))
  (coef*PellMeshColdBounds.sizeBudget P (natBits 0++natBits r).length 1 r)
  (coef*PellMeshColdBounds.sizeBudget P (natBits 0++natBits r).length 1 r) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PellMeshColdResources.raw_address_state
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro r
 have hden:PellGateParameters.denominator 0=1:=by decide
 have hc:PellMeshAddressRecurrence.coefficient 0=1:=by decide
 have hm:=PellGateParameters.meshIndex_lt 0 r
 rw [hden] at hm
 have hz:PellGateParameters.meshIndex 0 r=0:=by omega
 have h:=hM 0 r
 rw [hden,hc,hz] at h
 exact h
