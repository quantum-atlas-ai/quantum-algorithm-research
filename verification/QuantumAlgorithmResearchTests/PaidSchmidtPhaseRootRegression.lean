import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtPhaseRoot
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidSchmidtPhaseRootRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- The two fixed child machines consume the same original tolerance: the
-- phase receives all eight original fractions and the root its copied delta.
example {qP qR : ℕ} (P : TM0.Machine Symbol (Fin (qP+1)))
 (R : TM0.Machine Symbol (Fin (qR+1)))
 (rho delta : Frac) (x y : SchmidtSpinorData.Vec) (tP sP tR sR : ℕ)
 (hP : Runs P (SchmidtPhaseData.originalInput rho delta x y)
   (SchmidtPhaseData.originalOutput rho delta x y) tP sP)
 (hR : Runs R (RedundantGridTable.encode delta) (SchmidtRootUpperData.output delta) tR sR) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidSchmidtPhaseRoot.program P R)
  (PaidSchmidtPhaseRoot.initial rho delta x y)
  ⟨none,default,PaidSchmidtPhaseRoot.finalState rho delta x y⟩
  (PaidSchmidtPhaseRoot.budget rho delta x y tP tR) :=
 PaidSchmidtPhaseRoot.source_exec P R rho delta x y tP sP tR sR hP hR

example (rho delta : Frac) (x y : SchmidtSpinorData.Vec) :
 PaidSchmidtPhaseRoot.input rho delta x y=GaussianCodec.encode (rho,delta)++
  (VectorNormRadiusData.encode x++VectorNormRadiusData.encode y) :=
 PaidSchmidtPhaseRoot.input_eq rho delta x y

-- Both actual outputs occur in their original codec order, with no other
-- surviving bank. The root output is generated from the same delta field.
example (rho delta : Frac) (x y : SchmidtSpinorData.Vec) :
 PaidSchmidtPhaseRoot.finalState rho delta x y PaidSchmidtPhaseRoot.outputSlot=
 (GaussianCodec.encode (SchmidtPhaseData.originalPhase rho delta x y)++
  RedundantGridTable.encode (SchmidtRootUpperData.endpoint delta)).reverse :=
 PaidSchmidtPhaseRoot.output_only rho delta x y

example (rho delta : Frac) (x y : SchmidtSpinorData.Vec)
 (k : PaidSchmidtPhaseRoot.Slot) (h:k≠PaidSchmidtPhaseRoot.outputSlot) :
 PaidSchmidtPhaseRoot.finalState rho delta x y k=[] := PaidSchmidtPhaseRoot.outside rho delta x y k h

-- The real source allowance explicitly contains each complete child wrapper.
example (rho delta : Frac) (x y : SchmidtSpinorData.Vec) (tP tR : ℕ) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (SchmidtPhaseData.originalInput rho delta x y).length tP+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode delta).length tR ≤
 PaidSchmidtPhaseRoot.budget rho delta x y tP tR := by
 unfold PaidSchmidtPhaseRoot.budget
 change Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (PaidSchmidtPhaseRoot.input rho delta x y).length tP+_ ≤ _
 omega
end QuantumAlgorithmResearchTests.PaidSchmidtPhaseRootRegression
