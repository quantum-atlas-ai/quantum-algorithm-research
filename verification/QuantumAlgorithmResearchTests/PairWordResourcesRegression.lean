import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairWordResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped ComplexOrder Matrix.Norms.L2Operator
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec (Runs)
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

namespace QuantumAlgorithmResearchTests.PairWordResourcesRegression

-- X is only a mathematical identification of the actual input vectors.
-- The one fixed machine emits the original executable pairWord, and the
-- same output has both the original decoder result and the proved bit bound.
example :
    ∃ (states : ℕ) (P : PairWordResources.Constants) (coef : ℕ)
      (M : TM0.Machine Symbol (Fin (states + 1))), 0 < coef ∧
      ∀ (d : ℕ) (X : Fin d → Fin 3 → ℚ) (u v : Fin d) (_hne : u ≠ v)
        (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : VectorNormRadiusData.Vec),
        X u = VectorNormRadiusData.values x →
        X v = VectorNormRadiusData.values y →
        0 < N → 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho →
        Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
        Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
        0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
          (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
          (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
        let gates := ExecutableUPM.pairWord X (1 / (N : ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (u, v)
        Runs M (PairWordData.input u v N rho x y) (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits gates)
          (coef * PairWordResources.boundedBudget P u v N rho x y)
          (coef * PairWordResources.boundedBudget P u v N rho x y) ∧
        decodeWord d (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits gates) = some gates ∧
        (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits gates).length ≤ (4 * d + 19) * (864 * N + 1) + 1 ∧
        (∀ ζ : ℝ, 1 / (N : ℝ) ≤ ζ → PairWordResources.quality N rho x y ζ) := by
  obtain ⟨states, P, coef, M, hcoef, hM⟩ := PairWordResources.raw_pair_bounded
  refine ⟨states, P, coef, M, hcoef, ?_⟩
  intro d X u v hne N rho x y hXu hXv hN hρ hx hy hg
  have h := hM d u v hne N rho x y hN hρ hx hy hg
  have hword := h.2.2.2.1 X hXu hXv
  have hgates := PairWordData.executable_pairWord X u v hne N rho x y hXu hXv
  refine ⟨?_, ?_, ?_, h.2.2.2.2⟩
  · rw [← hword]
    exact h.1
  · rw [← hword, hgates]
    exact h.2.1
  · rw [← hword]
    exact h.2.2.1

-- The original two-wire placement is a concrete consumer of the raw run.
-- The density assertion concerns pairOutput on |00>, formed from the same
-- emitted opcode matrices. It does not identify that local density with a
-- decoded ambient-register or arbitrarily entangled execution.
example :
    ∃ (states : ℕ) (P : PairWordResources.Constants) (coef : ℕ)
      (M : TM0.Machine Symbol (Fin (states + 1))), 0 < coef ∧
      ∀ (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : VectorNormRadiusData.Vec),
        0 < N → 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho →
        Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
        Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
        0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
          (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
          (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
        let gates : List (LocalGate 2) := onWire (0 : Fin 2) (SchmidtReciprocalData.codes N rho x y) ++
          [Sum.inr ⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩] ++
          onWire (0 : Fin 2) (ReciprocalFrameData.codes N rho x) ++
          onWire (1 : Fin 2) (ReciprocalFrameData.codes N rho y)
        let σ := UPMDensityError.pairOutput
          (oneWordMatrix (SchmidtReciprocalData.codes N rho x y))
          (oneWordMatrix (ReciprocalFrameData.codes N rho x))
          (oneWordMatrix (ReciprocalFrameData.codes N rho y))
        Runs M (PairWordData.input (0 : Fin 2) 1 N rho x y) (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits gates)
          (coef * PairWordResources.boundedBudget P (0 : Fin 2) 1 N rho x y)
          (coef * PairWordResources.boundedBudget P (0 : Fin 2) 1 N rho x y) ∧
        decodeWord 2 (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits gates) = some gates ∧
        σ.PosSemidef ∧ Matrix.trace σ = 1 ∧
        (σ - outerProduct (matchedPairState
          (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
          (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))).traceNorm ≤
          6 * (1 / (N : ℝ)) := by
  obtain ⟨states, P, coef, M, hcoef, hM⟩ := PairWordResources.raw_pair_local_density
  refine ⟨states, P, coef, M, hcoef, ?_⟩
  intro N rho x y hN hρ hx hy hg
  have h := hM 2 0 1 (by decide) N rho x y (1 / (N : ℝ)) hN hρ hx hy hg le_rfl
  simpa only [PairWordData.output, PairWordData.gates, PairWordData.schmidtGates,
    CnotFrameSuffixData.gates, CnotFrameSuffixData.cnotGates, PairFrameJoinData.gates,
    PairFrameJoinData.leftGates, PairFrameJoinData.rightGates, PairWordDensity.schmidtMatrix,
    PairWordDensity.frameMatrix, PairWordDensity.direction, List.append_assoc] using h

-- The original executable word produced by this one fixed machine acts on
-- the same arbitrary normalized ambient input as the ideal pair circuit.
-- The ideal output depends on ψ; it is not the fixed matchedPairState.
example :
    ∃ (states : ℕ) (P : PairWordResources.Constants) (coef : ℕ)
      (M : TM0.Machine Symbol (Fin (states + 1))), 0 < coef ∧
      ∀ (d : ℕ) (X : Fin d → Fin 3 → ℚ) (u v : Fin d) (hne : u ≠ v)
        (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : VectorNormRadiusData.Vec) (ζ : ℝ),
        X u = VectorNormRadiusData.values x →
        X v = VectorNormRadiusData.values y →
        0 < N → 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho →
        Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
        Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
        0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
          (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
          (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
        1 / (N : ℝ) ≤ ζ →
        let gates := ExecutableUPM.pairWord X (1 / (N : ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (u, v)
        Runs M (PairWordData.input u v N rho x y) (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits gates)
          (coef * PairWordResources.boundedBudget P u v N rho x y)
          (coef * PairWordResources.boundedBudget P u v N rho x y) ∧
        decodeWord d (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits gates) = some gates ∧
        ∀ (ψ : QState (Fin d → Fin 2)), Normalized ψ →
          (outerProduct (Run 1 (fixedCircuit gates) ψ) -
            outerProduct (Run 1 (PairWordDensity.idealCircuit u v hne x y) ψ)).traceNorm ≤ 6 * ζ := by
  obtain ⟨states, P, coef, M, hcoef, hM⟩ := PairWordResources.raw_pair_global_density
  refine ⟨states, P, coef, M, hcoef, ?_⟩
  intro d X u v hne N rho x y ζ hXu hXv hN hρ hx hy hg hζ
  have h := hM d u v hne N rho x y ζ hN hρ hx hy hg hζ
  have hgates := PairWordData.executable_pairWord X u v hne N rho x y hXu hXv
  have hword : PairWordData.output u v hne N rho x y =
      QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (ExecutableUPM.pairWord X (1 / (N : ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (u, v)) := by
    rw [PairWordData.output, hgates]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hword]
    exact h.1
  · rw [← hword, hgates]
    exact h.2.1
  · intro ψ hψ
    rw [hgates]
    exact h.2.2 ψ hψ

end QuantumAlgorithmResearchTests.PairWordResourcesRegression
