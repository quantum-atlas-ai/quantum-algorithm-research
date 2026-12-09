import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CnotFrameSuffixResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

namespace QuantumAlgorithmResearchTests.CnotFrameSuffixResourcesRegression

-- A fixed machine's actual output is the CNOT-plus-frames suffix in the
-- original reciprocal-precision pair, with the true paid budget and the
-- two frame errors on the same run.
example :
 ∃ (states : ℕ) (P : CnotFrameSuffixResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (X : Fin d → Fin 3 → ℚ) (u v : Fin d) (hne : u ≠ v)
 (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : CnotFrameSuffixData.Vec),
 X u = VectorNormRadiusData.values x → X v = VectorNormRadiusData.values y →
 0<N → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho →
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
 Runs M (CnotFrameSuffixData.inputs u v N rho x y) (CnotFrameSuffixData.output u v hne N rho x y)
  (coef*CnotFrameSuffixResources.boundedBudget P u v N rho x y)
  (coef*CnotFrameSuffixResources.boundedBudget P u v N rho x y) ∧
 decodeWord d (CnotFrameSuffixData.output u v hne N rho x y)=
  some (CnotFrameSuffixData.gates u v hne N rho x y) ∧
 ExecutableUPM.pairWord X (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (u,v) =
  onWire u (SchmidtReciprocalData.codes N rho x y) ++ CnotFrameSuffixData.gates u v hne N rho x y ∧
 (∀ ζ : ℝ, 1/(N:ℝ)≤ζ → PairProducerResources.frameQuality N rho x y ζ) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=CnotFrameSuffixResources.raw_suffix_bounded
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d X u v hne N rho x y hXu hXv hN hρ hx hy
 have h:=hM d u v hne N rho x y hN hρ hx hy
 exact ⟨h.1,h.2.1,CnotFrameSuffixData.executable_pairWord X u v hne N rho x y hXu hXv,h.2.2.2⟩

end QuantumAlgorithmResearchTests.CnotFrameSuffixResourcesRegression
