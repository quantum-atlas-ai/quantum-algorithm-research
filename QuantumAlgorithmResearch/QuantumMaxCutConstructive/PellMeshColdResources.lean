import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellMeshColdInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellMeshLoopInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshCoefficientResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshColdBounds
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Original mesh-address state from only the original k/r fields. The actual
Pell pair, parity, coefficient, zero seed and counted-loop framing are produced
inside the same fixed raw machine, with all preparation and loop costs paid. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshColdResources

theorem raw_address_state :
 ∃ (states : ℕ) (P : PellMeshColdBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ k r : ℕ,
 Runs M (natBits k++natBits r)
  (natBits (PellGateParameters.denominator k)++
   (natBits (PellMeshAddressRecurrence.coefficient k)++natBits (PellGateParameters.meshIndex k r)))
  (coef*PellMeshColdBounds.sizeBudget P (natBits k++natBits r).length (PellGateParameters.denominator k) r)
  (coef*PellMeshColdBounds.sizeBudget P (natBits k++natBits r).length (PellGateParameters.denominator k) r) := by
 obtain ⟨qC,PC,CC,C,hCC,hC⟩:=PellMeshCoefficientResources.raw_coefficient
 obtain ⟨qF,CF,F,hCF,hF⟩:=PaidPellMeshLoopInput.raw_prepare
 obtain ⟨qL,PL,CB,CL,L,hCB,hCL,hL⟩:=PaidPellModularAddIteration.raw_prepared_mesh
 let P:PellMeshColdBounds.Constants:=⟨PC,CC,CF,PL,CB,CL⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidPellMeshColdInput.program C F L)
  PaidPellMeshColdInput.rawSlot PaidPellMeshColdInput.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro k r
 let n:=(PellMeshColdBounds.input k r).length
 let q:=PellGateParameters.denominator k
 let c:=PellMeshAddressRecurrence.coefficient k
 let tC:=PellMeshColdBounds.coefficientTime P q
 let tF:=PellMeshColdBounds.prepareTime P n q
 let tL:=PellMeshColdBounds.loopTime P q r
 have hprep:=hF r q c
 have hf:=Nat.mul_le_mul_left CF (Nat.pow_le_pow_left
  (Nat.add_le_add_left (PellMeshColdBounds.prep_length k r) 1) 3)
 rw [←Nat.add_assoc] at hf
 have hFR:=runs_mono hprep hf hf
 have hl:=Nat.mul_le_mul_left CL (PellMeshColdBounds.loop_size_mono PL CB r (PellMeshColdBounds.triple_length k))
 have hLR:=runs_mono (hL k r) hl hl
 obtain ⟨ticks,hr,hclock⟩:=PaidPellMeshColdInput.source_exec C F L k r tC tF tL (hC k) hFR hLR
 have h:=hM (PaidPellMeshColdInput.input k r) (PaidPellMeshColdInput.output k r) ticks default hr
 have hb:=PellMeshColdBounds.sourceBudget_bound P k r
 change PaidPellMeshColdInput.budget k r tC tF tL ≤ PellMeshColdBounds.sourceSize P n q r at hb
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPellMeshColdInput.program C F L) ticks
  (TM2.init PaidPellMeshColdInput.rawSlot (PaidPellMeshColdInput.input k r).reverse) ≤
  PaidPellMeshColdInput.budget k r tC tF tL at hclock
 have hfee:=Nat.mul_le_mul_left coef (PellMeshColdBounds.compiler_fee_bound P k r _ (hclock.trans hb))
 exact runs_mono h hfee hfee
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshColdResources
