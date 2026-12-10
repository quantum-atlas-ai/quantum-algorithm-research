import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalSchmidtCoordinates
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ScaledSqrt.SqrtBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution LocalMacroCompiler WholeGraphMatchingEnergy RationalDirectionIntervals
open RationalSchmidtCoordinates UPMMacroPreparation

-- w/star(w) doubles the phase: using w/|w| instead would fail these cases.
example : phasePair (0, 0) = (1, 0) := by norm_num [phasePair]
example : phasePair (1, 1) = (0, 1) := by norm_num [phasePair]
example : phasePair (1, -1) = (0, -1) := by norm_num [phasePair]
example : phasePair (0, 1) = (-1, 0) := by norm_num [phasePair]
example : rootFuel 1 = 7 := by norm_num [rootFuel]
example : rootUpper 1 = 57 / 8 := by
  norm_num [rootUpper, rootFuel, Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket, rationalSqrtBracket]

-- A retained positive-gain edge need not have t<=1/3.
example : 0 < cardExcessGain (3 / 4 : ℝ) := by norm_num [cardExcessGain]
example (x y : Fin 3 → ℚ)
    (hg : 0 ≤ cardExcessGain (blochInner (exactDirection x) (exactDirection y))) :
    1 / 4 ≤ ‖wedge x y‖ := wedge_lower x y hg

-- Literal original phase, including the total zero convention.
example (z : GaussianRat) : gaussianRatComplex (phasePair z) = alignedPhase (gaussianRatComplex z) ∧
    ‖gaussianRatComplex (phasePair z)‖ = 1 := ⟨phasePair_correct z, phasePair_norm z⟩

-- Target coordinates, grid, argmin and operator-error certificates are absent.
example (x y : Fin 3 → ℚ) (ζ ρ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hx : ρ ^ 2 / 4 ≤ rationalNormSq x) (hy : ρ ^ 2 / 4 ≤ rationalNormSq y)
    (hg : 0 ≤ cardExcessGain (blochInner (exactDirection x) (exactDirection y))) :
    ‖phase ζ ρ x y‖ = 1 ∧
      ‖oneWordMatrix (codes ζ ρ x y) - phase ζ ρ x y • schmidtGate (targetPhase x y)‖ < (ζ : ℝ) ∧
      ((codes ζ ρ x y).length : ℚ) < 288 / ζ := compile_schmidt x y ζ ρ hζ hζ1 hρ hx hy hg

-- The true positive natural-weight filter discharges the gain margin on any
-- nonfallback tape. No optimizer correctness or coupling event is required.
example (T ρ ζ ω : ℚ) (hρ : 0 < ρ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hω : 0 < ω)
    (N K : ℕ) (hN : 0 < N) (b : ℕ) {n : ℕ} {E : Type*} [DecidableEq E]
    (src dst : E → Fin n) (Bhat : Matrix (Fin n) (Fin n) ℚ) (bits : Reg (3 * n * b))
    (hf : ActualGaussianProjection.fallbackNeeded T N K hN b Bhat bits ρ = false)
    (upper : E → ℚ) (jSolver : GeneralGraphStateRounding.GraphMatchingIndex src dst)
    (hupper : ∀ e, blochInner (ActualGaussianProjection.projectedBloch T N K hN b Bhat bits (src e))
      (ActualGaussianProjection.projectedBloch T N K hN b Bhat bits (dst e)) ≤ (upper e : ℝ))
    (e : E) (he : e ∈ (ConservativeMatchingRounding.positiveIntegerMatching src dst upper ω jSolver).val) :
    let x := ActualGaussianProjection.rationalProjection T N K hN b Bhat bits (src e)
    let y := ActualGaussianProjection.rationalProjection T N K hN b Bhat bits (dst e)
    ‖phase ζ ρ x y‖ = 1 ∧
      ‖oneWordMatrix (codes ζ ρ x y) - phase ζ ρ x y • schmidtGate
        (alignedPhase (spinorWedge
          (cartesianSpinor (ActualGaussianProjection.projectedBloch T N K hN b Bhat bits (src e)))
          (cartesianSpinor (ActualGaussianProjection.projectedBloch T N K hN b Bhat bits (dst e)))))‖ < (ζ : ℝ) ∧
      ((codes ζ ρ x y).length : ℚ) < 288 / ζ :=
  compile_selected_schmidt T ρ ζ ω hρ hζ hζ1 hω N K hN b src dst Bhat bits hf upper jSolver hupper e he

example {n : ℕ} (w : Fin n) (x y : Fin 3 → ℚ) (ζ ρ : ℚ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hx : ρ ^ 2 / 4 ≤ rationalNormSq x) (hy : ρ ^ 2 / 4 ≤ rationalNormSq y)
    (hg : 0 ≤ cardExcessGain (blochInner (exactDirection x) (exactDirection y)))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    (outerProduct (Run 1 (fixedCircuit (onWire w (codes ζ ρ x y))) ψ) -
      outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w (schmidtGate (targetPhase x y))) ψ)).traceNorm <
        2 * (ζ : ℝ) := compile_wire_density w x y ζ ρ hζ hζ1 hρ hx hy hg ψ hψ
