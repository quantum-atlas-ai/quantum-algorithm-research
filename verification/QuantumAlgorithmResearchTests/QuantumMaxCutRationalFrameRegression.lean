import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalFrameCoordinates
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ScaledSqrt.SqrtBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution LocalMacroCompiler RationalDirectionIntervals RationalFrameCoordinates

private def north : Fin 3 → ℚ := fun i => if i = 2 then 1 else 0
private def south : Fin 3 → ℚ := fun i => if i = 2 then -1 else 0
private def equator : Fin 3 → ℚ := fun i => if i = 1 then 1 else 0

-- Actual rational branch and square-root data at a deliberately coarse fuel.
-- These data are coordinate approximations, not asserted unitary matrices.
example : spinorData north 2 0 0 = (1, 0) := by
  norm_num [spinorData, north, chartUpper, Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket, rationalSqrtBracket]
example : spinorData south 2 0 1 = (1, 0) := by
  norm_num [spinorData, south, chartUpper, Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket, rationalSqrtBracket]
example : frameData equator 2 0 0 1 = (0, 1 / 4) := by
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [frameData, spinorData, equator, chartUpper, scaled, upperNorm,
    Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket, rationalSqrtBracket, PellGridTable.conjPair, h21]
example : radius north = 2 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [radius, north, Fin.sum_univ_three, h02, h12]
example : fuel 1 2 (1 / 1000) = 15 := by norm_num [fuel]

-- Chart denominators stay >=1 without a pole-avoidance premise.
example (s t : ℝ) : 1 ≤ chartRoot s ∧ |chartRoot s - chartRoot t| ≤ |s - t| :=
  ⟨chartRoot_one_le s, chartRoot_lipschitz s t⟩

-- No approximate target coordinates, numerical upper radius, grid, argmin,
-- or local operator-error certificate is supplied to this frame compiler.
example (x : Fin 3 → ℚ) (ζ ρ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) :
    ‖phase ζ ρ x‖ = 1 ∧
      ‖oneWordMatrix (codes ζ ρ x) - phase ζ ρ x • spinorFrame (exactDirection x)‖ < (ζ : ℝ) ∧
      ((codes ζ ρ x).length : ℚ) < 288 / ζ := compile_frame x ζ ρ hζ hζ1 hρ hlo

-- Antipodal chart phases agree with the actual singletonGate, for both labels.
example (x : Fin 3 → ℚ) (ζ ρ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (label : Fin 2) :
    let y := signedRaw x label
    ‖phase ζ ρ y‖ = 1 ∧
      ‖oneWordMatrix (codes ζ ρ y) - phase ζ ρ y • UPMMacroPreparation.singletonGate (exactDirection x) label‖ <
        (ζ : ℝ) ∧ ((codes ζ ρ y).length : ℚ) < 288 / ζ := compile_singleton x ζ ρ hζ hζ1 hρ hlo label

-- All nonfallback source tapes, including tapes outside the coupling good event.
example (T ρ ζ : ℚ) (hρ : 0 < ρ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (N K : ℕ) (hN : 0 < N) (b : ℕ) {n : ℕ} (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (bits : Reg (3 * n * b)) (hf : ActualGaussianProjection.fallbackNeeded T N K hN b Bhat bits ρ = false)
    (v : Fin n) :
    let x := ActualGaussianProjection.rationalProjection T N K hN b Bhat bits v
    ‖phase ζ ρ x‖ = 1 ∧
      ‖oneWordMatrix (codes ζ ρ x) - phase ζ ρ x •
        spinorFrame (ActualGaussianProjection.projectedBloch T N K hN b Bhat bits v)‖ < (ζ : ℝ) ∧
      ((codes ζ ρ x).length : ℚ) < 288 / ζ := compile_projected_frame T ρ ζ hρ hζ hζ1 N K hN b Bhat bits hf v

example {n : ℕ} (w : Fin n) (x : Fin 3 → ℚ) (ζ ρ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ρ ^ 2 / 4 ≤ rationalNormSq x) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    (outerProduct (Run 1 (fixedCircuit (onWire w (codes ζ ρ x))) ψ) -
      outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w (spinorFrame (exactDirection x))) ψ)).traceNorm <
        2 * (ζ : ℝ) := compile_wire_density w x ζ ρ hζ hζ1 hρ hlo ψ hψ
