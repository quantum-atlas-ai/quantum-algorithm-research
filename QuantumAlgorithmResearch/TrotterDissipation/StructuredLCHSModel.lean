module

public import QuantumAlgorithmResearch.TrotterDissipation.PureOutputModel
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.Evolution
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Module.Equiv
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Algebra
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs

@[expose] public section

/-!
# Actual exponential target and exact successful-branch specification

The physical target is the actual matrix exponential, transported to a
continuous linear equivalence on Euclidean space. Its invertibility follows
from the existing matrix-exponential theorem, without a supplied norm, success,
or closed-form certificate. The separate polynomial equivalence uses only the
already proved algebraic inverse of `rescaledStep`.

The specification concerns a nonempty finite register and the original
anticommuting Hermitian family. Success uses one unknown input and an arbitrary
finite Kraus family. Attainability is stated for the actual canonical successful
operator; it does not supply a circuit or an efficient dilation.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.TrotterDissipation

open LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The existing polynomial, bundled using its already proved explicit inverse. -/
def rescaledTargetEquiv (P Q : Matrix I I ℂ) (a ω c s : ℝ)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hcs : c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 = 1) :
    EuclideanSpace ℂ I ≃L[ℂ] EuclideanSpace ℂ I := by
  let φ := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
  have hi := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep_inverse P Q a ω c s hP hQ hPQ hcs
  refine ContinuousLinearEquiv.equivOfInverse'
    (φ (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s))
    (φ (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c (-s))) ?_ ?_
  · simpa only [map_mul, map_one, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.one_def] using congrArg φ hi.2
  · simpa only [map_mul, map_one, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.one_def] using congrArg φ hi.1

/-- Actual evolution of the original generator, including common attenuation.
The generator equals `iωP - a(I-Q)` by scalar distributivity. -/
def physicalEvolution (P Q : Matrix I I ℂ) (a ω t : ℝ) : Matrix I I ℂ :=
  NormedSpace.exp
    (t • (-(a : ℂ) • (1 : Matrix I I ℂ) + Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω))

/-- The actual exponential as an equivalence, for arbitrary matrices and parameters. -/
def physicalEvolutionEquiv (P Q : Matrix I I ℂ) (a ω t : ℝ) :
    EuclideanSpace ℂ I ≃L[ℂ] EuclideanSpace ℂ I := by
  let φ := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
  have hu : IsUnit (physicalEvolution P Q a ω t) := Matrix.isUnit_exp _
  exact ContinuousLinearEquiv.ofUnit
    (Units.map φ.toRingEquiv.toMonoidHom hu.unit)

/-- Exact physical condition number, arbitrary-family upper bound, and canonical
attainment for the structured family. No success or norm hypothesis is supplied.
The first equality records the actual matrix exponential underlying the target. -/
def StructuredLCHSSpecification : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (P Q : Matrix I I ℂ) (a ω ν t : ℝ),
    P.IsHermitian → Q.IsHermitian →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    0 < a → a < ω → 0 < ν → ν ^ 2 = ω ^ 2 - a ^ 2 →
    let M := physicalEvolutionEquiv P Q a ω t
    let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (a * (Real.sin (ν * t) / ν))
    let κfam := (ω + a) / ν
    let Kcanonical := fun _ : Unit => optimalBranch M
    M.toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (physicalEvolution P Q a ω t) ∧
    ‖M.toContinuousLinearMap‖ = Real.exp (-a * t) * R ∧
    ‖M.symm.toContinuousLinearMap‖ = Real.exp (a * t) * R ∧
    conditionNumber M = R ^ 2 ∧
    (∀ (J : Type) [Fintype J]
        (K : J → EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (p : ℝ),
      TotalPureOutput M K → TraceContractive K → UniformSuccess K p →
        p ≤ (R⁻¹) ^ 4) ∧
    TotalPureOutput M Kcanonical ∧
    TraceContractive Kcanonical ∧
    UniformSuccess Kcanonical ((R⁻¹) ^ 4) ∧
    UniformSuccess Kcanonical ((κfam⁻¹) ^ 4) ∧
    optimalBranch M = (R⁻¹ : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν))

end QuantumAlgorithmResearch.TrotterDissipation
