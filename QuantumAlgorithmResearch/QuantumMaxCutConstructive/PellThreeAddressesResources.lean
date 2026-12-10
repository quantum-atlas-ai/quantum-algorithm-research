import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellThreeAddresses
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellThreeAddressesBounds
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! One fixed raw machine computes the original three mesh addresses in
Z(t),Y(s),Z(r) order. All three calls use the internally chosen actual address
machine, with real precision copies and physical input concatenation. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellThreeAddressesResources

theorem raw_addresses :
 ∃ (states : ℕ) (P : PellThreeAddressesBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ k r s t : ℕ,
 Runs M (natBits k++(natBits r++(natBits s++natBits t)))
  (natBits (PellGateParameters.meshIndex k t)++
   (natBits (PellGateParameters.meshIndex k s)++natBits (PellGateParameters.meshIndex k r)))
  (coef*PellThreeAddressesBounds.sizeBudget P (natBits k++(natBits r++(natBits s++natBits t))).length
   (PellGateParameters.denominator k) (r+s+t))
  (coef*PellThreeAddressesBounds.sizeBudget P (natBits k++(natBits r++(natBits s++natBits t))).length
   (PellGateParameters.denominator k) (r+s+t)) := by
 obtain ⟨qA,PA,CA,A,hCA,hA⟩:=PellMeshAddressResources.raw_address
 let P:PellThreeAddressesBounds.Constants:=⟨PA,CA⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidPellThreeAddresses.program A)
  PaidPellThreeAddresses.rawSlot PaidPellThreeAddresses.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro k r s t
 let n:=(PellThreeAddressesBounds.input k r s t).length
 let q:=PellGateParameters.denominator k
 let m:=r+s+t
 let T:=PellThreeAddressesBounds.addressTime P n q m
 obtain ⟨_,_,_,_,_,hr,hs,ht⟩:=PellThreeAddressesBounds.input_components k r s t
 have hR:=Nat.mul_le_mul_left CA (PellThreeAddressesBounds.address_budget_mono PA q hr (by omega : r ≤ m))
 have hS:=Nat.mul_le_mul_left CA (PellThreeAddressesBounds.address_budget_mono PA q hs (by omega : s ≤ m))
 have hT:=Nat.mul_le_mul_left CA (PellThreeAddressesBounds.address_budget_mono PA q ht (by omega : t ≤ m))
 have rR:=runs_mono (hA k r) hR hR
 have rS:=runs_mono (hA k s) hS hS
 have rT:=runs_mono (hA k t) hT hT
 obtain ⟨ticks,hrun,hclock⟩:=PaidPellThreeAddresses.source_exec A k r s t T T T rR rS rT
 have h:=hM (PaidPellThreeAddresses.input k r s t) (PaidPellThreeAddresses.output k r s t) ticks default hrun
 have hb:=PellThreeAddressesBounds.sourceBudget_bound P k r s t
 change PaidPellThreeAddresses.budget k r s t T T T ≤ PellThreeAddressesBounds.sourceSize P n q m at hb
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPellThreeAddresses.program A) ticks
  (TM2.init PaidPellThreeAddresses.rawSlot (PaidPellThreeAddresses.input k r s t).reverse) ≤
  PaidPellThreeAddresses.budget k r s t T T T at hclock
 have hf:=Nat.mul_le_mul_left coef (PellThreeAddressesBounds.compiler_fee_bound P k r s t _ (hclock.trans hb))
 exact runs_mono h hf hf
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellThreeAddressesResources
