import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairWordDensity
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped ComplexOrder Matrix.Norms.L2Operator
open Qatlib QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

namespace QuantumAlgorithmResearchTests.PairWordDensityRegression

/-! Consume the literal three original opcode lists, independently of the
consumer's short matrix and direction names. -/
example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : VectorNormRadiusData.Vec) (ζ : ℝ)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
    (hg : 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
      (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
      (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))))
    (hζ : 1 / (N : ℝ) ≤ ζ) :
    let S := LocalMacroCompiler.oneWordMatrix (SchmidtReciprocalData.codes N rho x y)
    let A := LocalMacroCompiler.oneWordMatrix (ReciprocalFrameData.codes N rho x)
    let B := LocalMacroCompiler.oneWordMatrix (ReciprocalFrameData.codes N rho y)
    let output := UPMDensityError.pairOutput S A B
    output.PosSemidef ∧ Matrix.trace output = 1 ∧
      (output - outerProduct (matchedPairState
        (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
        (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))).traceNorm ≤ 6 * ζ := by
  simpa only [PairWordDensity.schmidtMatrix, PairWordDensity.frameMatrix, PairWordDensity.direction]
    using PairWordDensity.local_pair_quality N rho x y ζ hN hρ hx hy hg hζ

/-! Compare the actual original pair word with the original UPM target on
the same arbitrary ambient state. No tensor-product or zero-state assumption
is present, and the target ignores the independently supplied proof-side code
and phase functions. -/
example {d : ℕ} (X : Fin d → Fin 3 → ℚ) (u v : Fin d) (hne : u ≠ v)
    (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : PairWordData.Vec) (ζ : ℝ)
    (hXu : X u = VectorNormRadiusData.values x) (hXv : X v = VectorNormRadiusData.values y)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
    (hg : 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
      (PairWordDensity.direction x) (PairWordDensity.direction y)))
    (hζ : 1/(N:ℝ) ≤ ζ) (ψ : QState (Fin d → Fin 2)) (hψ : Normalized ψ)
    (codes : UPMMacroAssembly.Codes d) (phases : UPMMacroAssembly.Phases d) :
    (outerProduct (Run 1 (FixedGateExecution.fixedCircuit
      (ExecutableUPM.pairWord X (1/(N:ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (u,v))) ψ) -
      outerProduct (Run 1 (LocalMacroCompiler.targetCircuit
        (UPMMacroAssembly.pairSteps codes phases (PairWordDensity.direction x)
          (PairWordDensity.direction y) u v hne)) ψ)).traceNorm ≤ 6*ζ := by
  rw [PairWordData.executable_pairWord X u v hne N rho x y hXu hXv,
    ← PairWordDensity.idealCircuit_original u v hne x y codes phases]
  exact PairWordDensity.global_pair_error u v hne N rho x y ζ hN hρ hx hy hg hζ ψ hψ

/-! With the two acted-on wires explicitly zero, the independent spectator
amplitude hypotheses identify the ideal output with the original matched-pair
state. These extra hypotheses are necessary for that stronger target. -/
example {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
    (x y : PairWordData.Vec) (ζ : ℝ) (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
    (hg : 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
      (PairWordDensity.direction x) (PairWordDensity.direction y)))
    (hζ : 1/(N:ℝ) ≤ ζ) (g : QState (Fin d → Fin 2))
    (hgu : ∀ z b, g (PhysicalGlobalState.setOneQubit u z b) = g z)
    (hgv : ∀ z b, g (PhysicalGlobalState.setOneQubit v z b) = g z)
    (hn : Normalized (FixedSingletPreparation.zeroPair u v g)) :
    (outerProduct (Run 1 (FixedGateExecution.fixedCircuit (PairWordData.gates u v hne N rho x y))
        (FixedSingletPreparation.zeroPair u v g)) -
      outerProduct (UPMMacroAssembly.pairLift u v
        (matchedPairState (PairWordDensity.direction x) (PairWordDensity.direction y)) g)).traceNorm ≤ 6*ζ := by
  have h := PairWordDensity.global_pair_error u v hne N rho x y ζ hN hρ hx hy hg hζ
    (FixedSingletPreparation.zeroPair u v g) hn
  rw [PairWordDensity.idealCircuit_original u v hne x y (fun _ _ => []) (fun _ _ => 1),
    UPMMacroAssembly.run_pairSteps _ _ _ _ u v hne g hgu hgv] at h
  exact h

end QuantumAlgorithmResearchTests.PairWordDensityRegression
