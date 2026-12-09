import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshColdResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellAddressProjection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The actual original mesh index alone. The modulus and coefficient produced
by the cold machine are discarded by a paid physical projection. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshAddressResources

def budget (P : PellMeshColdBounds.Constants) (n q r : ℕ) :=
 PellMeshColdBounds.sizeBudget P n q r+(1+3*PellMeshColdBounds.width q)^2+1

/-- The same raw machine computes the original address from just the original
precision and address count. No modulus, coefficient, frame or run is supplied. -/
theorem raw_address :
 ∃ (states : ℕ) (P : PellMeshColdBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ k r : ℕ,
 Runs M (natBits k++natBits r) (natBits (PellGateParameters.meshIndex k r))
  (coef*budget P (natBits k++natBits r).length (PellGateParameters.denominator k) r)
  (coef*budget P (natBits k++natBits r).length (PellGateParameters.denominator k) r) := by
 obtain ⟨qC,P,CC,C,hCC,hC⟩:=PellMeshColdResources.raw_address_state
 obtain ⟨qP,CP,Proj,hCP,hProj⟩:=PaidPellAddressProjection.raw_projection
 let coef:=CC+CP+1
 refine ⟨(qC+1)+qP,P,coef,@composeMachine qC qP C Proj,by dsimp [coef];omega,?_⟩
 intro k r
 let q:=PellGateParameters.denominator k
 let c:=PellMeshAddressRecurrence.coefficient k
 let m:=PellGateParameters.meshIndex k r
 let word:=natBits q++(natBits c++natBits m)
 let B:=PellMeshColdBounds.sizeBudget P (natBits k++natBits r).length q r
 let H:=(1+3*PellMeshColdBounds.width q)^2
 let D:=budget P (natBits k++natBits r).length q r
 have hlen:word.length≤3*PellMeshColdBounds.width q:=PellMeshColdBounds.output_length k r
 have hsize:(1+word.length)^2≤H:=Nat.pow_le_pow_left (Nat.add_le_add_left hlen 1) 2
 have hP:=runs_mono (hProj q c m) (Nat.mul_le_mul_left CP hsize) (Nat.mul_le_mul_left CP hsize)
 have hB:B≤D:=by dsimp [D,budget,B,H];omega
 have hH:H≤D:=by dsimp [D,budget,B,H];omega
 have hD:1≤D:=by dsimp [D,budget];omega
 have ht:CC*B+CP*H+1≤coef*D:=by
  calc
   _≤CC*D+CP*D+D:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CC hB) (Nat.mul_le_mul_left CP hH)) hD
   _=coef*D:=by dsimp [coef];ring
 have hsC:CC*B≤coef*D:=Nat.mul_le_mul (by dsimp [coef];omega) hB
 have hsP:CP*H≤coef*D:=Nat.mul_le_mul (by dsimp [coef];omega) hH
 exact compose_runs C Proj (natBits k++natBits r) word (natBits m) _ _ _ _ _ _
  (hC k r) hP ht hsC hsP
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshAddressResources
