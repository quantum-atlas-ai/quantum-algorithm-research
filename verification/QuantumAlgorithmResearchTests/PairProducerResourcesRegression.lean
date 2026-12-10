import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairProducerResources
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

namespace QuantumAlgorithmResearchTests.PairProducerResourcesRegression

-- One actual machine consumes two independent original wire inputs and
-- produces the adjacent pair frames in their literal original order.
example :
 ∃ (states : ℕ) (P : PairProducerResources.FrameConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
 ∀ (d : ℕ) (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : PairFrameJoinData.Vec),
 let input := framed (ReciprocalFrameResources.wireInput u.val N rho x) ++
  ReciprocalFrameResources.wireInput v.val N rho y
 let gates := onWire u (ReciprocalFrameData.codes N rho x) ++
  onWire v (ReciprocalFrameData.codes N rho y)
 Runs M input (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits gates)
  (coef*PairProducerResources.frameBudget P u v N rho x y)
  (coef*PairProducerResources.frameBudget P u v N rho x y) ∧
 decodeWord d (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits gates)=some gates ∧
 (0<N → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  gates.length ≤ 576*N ∧ (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits gates).length ≤ (4*d+19)*(576*N)+1) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PairProducerResources.raw_two_frames
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d u v N rho x y
 simpa only [PairFrameJoinData.inputs,PairFrameJoinData.leftInput,PairFrameJoinData.rightInput,
  PairFrameJoinData.output,PairFrameJoinData.gates,PairFrameJoinData.leftGates,
  PairFrameJoinData.rightGates] using hM d u v N rho x y

-- On the very same run, the reciprocal-precision codes satisfy both original
-- projective frame error bounds whenever 1/N is below the requested tolerance.
example :
 ∃ (states : ℕ) (P : PairProducerResources.FrameConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
 ∀ (d : ℕ) (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : PairFrameJoinData.Vec),
 0<N → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho →
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
 Runs M (PairFrameJoinData.inputs u v N rho x y) (PairFrameJoinData.output u v N rho x y)
  (coef*PairProducerResources.explicitFrameBudget P u v N rho x y)
  (coef*PairProducerResources.explicitFrameBudget P u v N rho x y) ∧
 ∀ ζ : ℝ, 1/(N:ℝ)≤ζ → PairProducerResources.frameQuality N rho x y ζ := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PairProducerResources.raw_two_frames_bounded
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro d u v N rho x y hN hρ hx hy
 have h:=hM d u v N rho x y hN hρ hx hy
 exact ⟨h.1,h.2.2⟩

end QuantumAlgorithmResearchTests.PairProducerResourcesRegression
