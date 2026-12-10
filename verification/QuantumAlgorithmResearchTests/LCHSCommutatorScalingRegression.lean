import QuantumAlgorithmResearch.LCHSCommutatorScaling.Structure
import QuantumAlgorithmResearch.LCHSCommutatorScaling.ApproximateBudget
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Precision
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Amplification
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Dissipation
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Success
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Algebra
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Independent full-type expectations and noncommuting physical consumers. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.LCHSCommutatorScaling
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- G1: the scalar-square identity, without assuming commutation. -/
def G1 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω : ℝ),
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω =
      (((a ^ 2 - ω ^ 2 : ℝ) : ℂ)) • (1 : Matrix I I ℂ)

/-- G2: both inverse identities for the actual rescaled polynomial. -/
def G2 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω c s : ℝ),
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 = 1 →
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c (-s) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s = 1 ∧
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c (-s) = 1

/-- G3: the explicit full PREPARE/SELECT circuit, its corner, and macro counts.
The positive mass premise excludes an all-zero coefficient list; cancellation may
still give a zero operator. It is not a success promise. -/
def G3 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω c s : ℝ),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    0 < coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) →
    BlockEncoding (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s)
      (coefficientLCUUnitary (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q) 0)
      (prepareLift (I := I) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)))
      (prepareLift (I := I) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)))
      (coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s)) 0 ∧
    QueryCount (scaledLCUCircuit (I := I) (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) 0) = 1 ∧
    GateCount (scaledLCUCircuit (I := I) (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) 0) = 2

/-- G4: the shifted generator exponential, including the actual physical time. -/
def G4 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω ν t : ℝ),
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    ν ≠ 0 → ν ^ 2 = ω ^ 2 - a ^ 2 →
    NormedSpace.exp (t • Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω) =
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)

/-- G5: exact removal of the common physical attenuation; no norm guarantee is assumed. -/
def G5 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω t : ℝ),
    NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) + Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) =
      (Real.exp (-a * t) : ℂ) • NormedSpace.exp (t • Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)

/-- G6: the actual coherent data branch, preserved by state-dependent amplification. -/
def G6 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω c s : ℝ) (i₀ : I),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    B ∈ Matrix.unitaryGroup I ℂ →
    0 < coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) →
    let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s
    let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
    let α := coefficientMass coeff
    let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
    (staticLchsDataBranch 0
      (Run (preparedMark S) (staticLchsCompile coeff V B 0 i₀ 0) (Qatlib.Foundations.PureStateMath.Ket (0, i₀))) =
      ((α : ℂ)⁻¹) • (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ∧
    (∀ k : ℕ,
      let y := Run (preparedMark S) (staticLchsCompile coeff V B 0 i₀ k) (Qatlib.Foundations.PureStateMath.Ket (0, i₀))
      0 < Qatlib.Foundations.PureStateMath.MeasureProb y S →
      staticLchsOutputDensity (staticLchsDataBranch 0 y) =
        staticLchsOutputDensity (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀)))

/-- G7: the actual coefficient mass bounds both forward norm and inverse action. -/
def G7 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω c s : ℝ),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 = 1 →
    ‖Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s‖ ≤ coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) ∧
    ∀ v : Qatlib.Foundations.PureStateMath.QState I,
      ‖toEuclidean_fromVec v‖ ≤ coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) *
        ‖toEuclidean_fromVec (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s *ᵥ v)‖

/-- G8: a conservative time-independent upper bound for the actual LCU mass. -/
def G8 : Prop :=
  ∀ (a ω ν t : ℝ), 0 < ν →
    coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν * t))
      (Real.sin (ν * t) / ν)) ≤ 1 + (|ω| + |a|) / ν

/-- G9: uniform success of the actual zero-round circuit at physical time.
No output-norm or positive coefficient-mass promise is supplied. -/
def G9 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (i₀ : I),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    B ∈ Matrix.unitaryGroup I ℂ → 0 < ν → ν ^ 2 = ω ^ 2 - a ^ 2 →
    let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
    let D := 1 + (|ω| + |a|) / ν
    let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
    1 / D ^ 4 ≤
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (preparedMark S) (staticLchsCompile coeff V B 0 i₀ 0)
        (Qatlib.Foundations.PureStateMath.Ket (0, i₀))) S

def G10 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (i₀ : I),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    B ∈ Matrix.unitaryGroup I ℂ → 0 < ν → ν ^ 2 = ω ^ 2 - a ^ 2 →
    let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
    let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
    ∀ k : ℕ,
      let y := Run (preparedMark S) (staticLchsCompile coeff V B 0 i₀ k) (Qatlib.Foundations.PureStateMath.Ket (0, i₀))
      0 < Qatlib.Foundations.PureStateMath.MeasureProb y S →
      staticLchsOutputDensity (staticLchsDataBranch 0 y) =
        staticLchsOutputDensity
          (NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) +
            Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))


/-- G11: coefficient errors control the actual selected sum and its mass. -/
def G11 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ)
    (d e : Fin 3 → ℂ),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    ‖(∑ j, d j • Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q j) -
      (∑ j, e j • Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q j)‖ ≤ ∑ j, ‖d j - e j‖ ∧
    |coefficientMass d - coefficientMass e| ≤ ∑ j, ‖d j - e j‖

/-- G12: coefficient approximation yields the actual physical output and window success.
Neither positive approximate mass nor a solution-norm lower bound is assumed. -/
def G12 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (i₀ : I) (d : Fin 3 → ℂ) (δ : ℝ),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    B ∈ Matrix.unitaryGroup I ℂ → 0 < ν → ν ^ 2 = ω ^ 2 - a ^ 2 → 0 < δ →
    let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let D := 1 + (|ω| + |a|) / ν
    (∑ j, ‖d j - coeff j‖) ≤ δ → δ ≤ 1 / (2 * D) →
    let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
    let α := coefficientMass d
    let m := staticLchsWindow α (1 / D)
    let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
    0 < α ∧ α ≤ D + δ ∧
    (∀ k : ℕ,
      let y := Run (preparedMark S) (staticLchsCompile d V B 0 i₀ k) (Qatlib.Foundations.PureStateMath.Ket (0, i₀))
      0 < Qatlib.Foundations.PureStateMath.MeasureProb y S →
      Matrix.traceNorm (staticLchsOutputDensity (staticLchsDataBranch 0 y) -
        staticLchsOutputDensity
          (NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) +
            Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ 4 * δ * D) ∧
    (1 / 8 : ℝ) ≤ ∑ j : Fin m, staticLchsIterationWeight m j *
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (preparedMark S) (staticLchsCompile d V B 0 i₀ j.val)
        (Qatlib.Foundations.PureStateMath.Ket (0, i₀))) S

/-- G13: the exact rescaled circuit has a paid time-independent amplification window. -/
def G13 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (i₀ : I),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    B ∈ Matrix.unitaryGroup I ℂ → 0 < ν → ν ^ 2 = ω ^ 2 - a ^ 2 →
    let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
    let α := coefficientMass coeff
    let D := 1 + (|ω| + |a|) / ν
    let m := staticLchsWindow α (2 * α / D ^ 2)
    let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
    0 < m ∧ (m : ℝ) ≤ D ^ 2 + 1 ∧
    (1 / 8 : ℝ) ≤ ∑ j : Fin m, staticLchsIterationWeight m j *
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (preparedMark S) (staticLchsCompile coeff V B 0 i₀ j.val)
        (Qatlib.Foundations.PureStateMath.Ket (0, i₀))) S ∧
    ∀ j : Fin m,
      ((staticLchsWord j.val).count .inputF +
        (staticLchsWord j.val).count .inputB : ℝ) ≤ 2 * D ^ 2 + 3 ∧
      ((staticLchsWord j.val).count .selectF +
        (staticLchsWord j.val).count .selectB : ℝ) ≤ 2 * D ^ 2 + 3 ∧
      (staticLchsWord j.val).count .coefF = 2 * j.val + 1 ∧
      (staticLchsWord j.val).count .coefB = 2 * j.val + 1 ∧
      (staticLchsWord j.val).count .reflect = j.val ∧
      (staticLchsWord j.val).count .mark = j.val ∧
      (staticLchsWord j.val).length = 10 * j.val + 4

/-- G14: the actual physical exponential decays in operator norm for positive attenuation. -/
def G14 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω ν : ℝ),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    0 < ν → ν ^ 2 = ω ^ 2 - a ^ 2 →
    (∀ t : ℝ,
      ‖NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) +
        Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω))‖ ≤
        Real.exp (-a * t) * (1 + (|ω| + |a|) / ν)) ∧
    (0 < a → Filter.Tendsto
      (fun t : ℝ => NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) +
        Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω))) Filter.atTop (nhds 0))


example : G11 := @rescaled_coefficient_perturbation
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.rescaled_coefficient_perturbation

example : G12 := @rescaled_lcu_approximate_physical_output
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.rescaled_lcu_approximate_physical_output

example : G13 := @rescaled_lcu_amplification_budget
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.rescaled_lcu_amplification_budget

example : G14 := @physical_norm_decay_and_tendsto
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.physical_norm_decay_and_tendsto

/-- G15: the entire nonempty anticommuting family is dissipative, singular,
and genuinely noncommuting, rather than only the two-dimensional regression. -/
def G15 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (P Q : Matrix I I ℂ) (a ω : ℝ),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    0 < a → 0 < ω →
    let H := (ω : ℂ) • P
    let L := (a : ℂ) • ((1 : Matrix I I ℂ) - Q)
    L.PosSemidef ∧ (∃ v : Qatlib.Foundations.PureStateMath.QState I, v ≠ 0 ∧ L *ᵥ v = 0) ∧ H * L ≠ L * H

/-- G16: the same approximate circuit used in G12 has a paid bounded window. -/
def G16 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (_i₀ : I) (d : Fin 3 → ℂ) (δ : ℝ),
    P ∈ Matrix.unitaryGroup I ℂ → Q ∈ Matrix.unitaryGroup I ℂ →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    B ∈ Matrix.unitaryGroup I ℂ → 0 < ν → ν ^ 2 = ω ^ 2 - a ^ 2 → 0 < δ →
    let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let D := 1 + (|ω| + |a|) / ν
    (∑ j, ‖d j - coeff j‖) ≤ δ → δ ≤ 1 / (2 * D) →
    let α := coefficientMass d
    let m := staticLchsWindow α (1 / D)
    0 < m ∧ (m : ℝ) ≤ 2 * D * (D + δ) + 1 ∧
    ∀ j : Fin m,
      ((staticLchsWord j.val).count .inputF +
        (staticLchsWord j.val).count .inputB : ℝ) ≤ 4 * D * (D + δ) + 3 ∧
      ((staticLchsWord j.val).count .selectF +
        (staticLchsWord j.val).count .selectB : ℝ) ≤ 4 * D * (D + δ) + 3 ∧
      (staticLchsWord j.val).count .coefF = 2 * j.val + 1 ∧
      (staticLchsWord j.val).count .coefB = 2 * j.val + 1 ∧
      (staticLchsWord j.val).count .reflect = j.val ∧
      (staticLchsWord j.val).count .mark = j.val ∧
      (staticLchsWord j.val).length = 10 * j.val + 4


example : G15 := @anticommuting_loss_structure
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.anticommuting_loss_structure

example : G16 := @rescaled_lcu_approximate_access_budget
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.rescaled_lcu_approximate_access_budget

example : G1 := @Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator_square
#print axioms Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator_square

example : G2 := @Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep_inverse
#print axioms Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep_inverse

example : G3 := @rescaled_lcu_blockEncoding_and_counts
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.rescaled_lcu_blockEncoding_and_counts

example : G4 := @shifted_evolution_closed_form
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.shifted_evolution_closed_form

example : G5 := @physical_attenuation_factor
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.physical_attenuation_factor

example : G6 := @rescaled_lcu_actual_output
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.rescaled_lcu_actual_output

example : G7 := @rescaled_norm_and_inverse_bound
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.rescaled_norm_and_inverse_bound

example : G8 := @rescaled_time_mass_bound
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.rescaled_time_mass_bound

example : G9 := @rescaled_lcu_time_uniform_success
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.rescaled_lcu_time_uniform_success

example : G10 := @rescaled_lcu_physical_output
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.rescaled_lcu_physical_output

private theorem x_square : PauliX * PauliX = 1 := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]

private theorem xz_anticommute : PauliX * PauliZ = -(PauliZ * PauliX) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, PauliZ, Matrix.mul_apply, Fintype.sum_bool]

/-- The physical example is genuinely noncommuting. -/
example : PauliX * PauliZ ≠ PauliZ * PauliX := by
  intro h
  have he := congrFun (congrFun h false) true
  norm_num [PauliX, permMatrix, PauliZ, Matrix.mul_apply, Fintype.sum_bool] at he

/-- Positive coefficient mass alone permits complete destructive interference. -/
example : coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients 1 0 (-1) 1) = 2 := by
  norm_num [coefficientMass, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients, Fin.sum_univ_succ]

example : Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep (1 : Matrix Bool Bool ℂ) 1 1 0 (-1) 1 = 0 := by
  simp [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator]

/-- A noncommuting point on the parameter curve has both inverse identities. -/
example :
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ 3 5 0 (-(1/4)) *
        Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ 3 5 0 (1/4) = 1 ∧
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ 3 5 0 (1/4) *
        Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ 3 5 0 (-(1/4)) = 1 := by
  exact Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep_inverse PauliX PauliZ 3 5 0 (1/4)
    x_square pauliZ_mul_self xz_anticommute (by norm_num)

/-- For a=3, ω=5, ν=4 the actual circuit has success at least 1/81 at every time. -/
example (t : ℝ) :
    let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients 3 5 (Real.cos (4 * t)) (Real.sin (4 * t) / 4)
    let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries PauliX PauliZ
    let S := Finset.univ.filter (fun x : Fin 3 × Bool => x.1 = 0)
    (1 / 81 : ℝ) ≤ Qatlib.Foundations.PureStateMath.MeasureProb
      (Run (preparedMark S) (staticLchsCompile coeff V 1 0 false 0) (Qatlib.Foundations.PureStateMath.Ket (0, false))) S := by
  have h := rescaled_lcu_time_uniform_success Bool PauliX PauliZ 1 3 5 4 t false
    pauliX_unitary pauliZ_unitary x_square pauliZ_mul_self xz_anticommute
    (Matrix.unitaryGroup Bool ℂ).one_mem (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The physical exponential retains the common attenuation. -/
example (t : ℝ) :
    NormedSpace.exp (t • (-(3 : ℂ) • (1 : Matrix Bool Bool ℂ) +
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator PauliX PauliZ 3 5)) =
      (Real.exp (-3 * t) : ℂ) •
        Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ 3 5 (Real.cos (4 * t)) (Real.sin (4 * t) / 4) := by
  exact physical_evolution_closed_form Bool PauliX PauliZ 3 5 4 t
    x_square pauliZ_mul_self xz_anticommute (by norm_num) (by norm_num)

/-- Zero time keeps only the identity coefficient; no phase oracle is needed for zeros. -/
example : Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients 3 5 (Real.cos (4 * 0)) (Real.sin (4 * 0) / 4) = ![1, 0, 0] := by
  simp [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients]

/-- PSD loss with a nonzero kernel is witnessed in the same physical example. -/
private theorem loss_diagonal :
    (3 : ℂ) • (1 - PauliZ) = Matrix.diagonal (fun b : Bool => if b then (6 : ℂ) else 0) := by
  ext i j
  cases i <;> cases j <;> norm_num [PauliZ, Matrix.one_apply]

example : ((3 : ℂ) • (1 - PauliZ)).PosSemidef := by
  rw [loss_diagonal, Matrix.posSemidef_diagonal_iff]
  intro i
  cases i <;> norm_num

example : ((3 : ℂ) • (1 - PauliZ)) *ᵥ Qatlib.Foundations.PureStateMath.Ket false = 0 := by
  rw [loss_diagonal]
  ext i
  cases i <;> norm_num [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]

example : (Qatlib.Foundations.PureStateMath.Ket false : Qatlib.Foundations.PureStateMath.QState Bool) ≠ 0 := by
  intro h
  have he := congrFun h false
  norm_num [Qatlib.Foundations.PureStateMath.Ket] at he


/-- A genuinely perturbed zero-time coefficient table has controlled physical output. -/
example (k : ℕ) :
    let d : Fin 3 → ℂ := ![1, Complex.I / 100, 0]
    let S := Finset.univ.filter (fun x : Fin 3 × Bool => x.1 = 0)
    let y := Run (preparedMark S)
      (staticLchsCompile d (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries PauliX PauliZ) 1 0 false k)
      (Qatlib.Foundations.PureStateMath.Ket (0, false))
    0 < Qatlib.Foundations.PureStateMath.MeasureProb y S →
    Matrix.traceNorm (staticLchsOutputDensity (staticLchsDataBranch 0 y) -
      staticLchsOutputDensity (Qatlib.Foundations.PureStateMath.Ket false : Qatlib.Foundations.PureStateMath.QState Bool)) ≤ 3 / 25 := by
  have h := rescaled_lcu_approximate_physical_output Bool PauliX PauliZ 1
    3 5 4 0 false (![1, Complex.I / 100, 0]) (1/100)
    pauliX_unitary pauliZ_unitary x_square pauliZ_mul_self xz_anticommute
    (Matrix.unitaryGroup Bool ℂ).one_mem (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients, Fin.sum_univ_succ, norm_div]) (by norm_num)
  have hk := h.2.2.1 k
  norm_num at hk
  simpa using hk

/-- The physical operator vanishes although its loss operator has a nonzero kernel. -/
example (t : ℝ) :
    ‖NormedSpace.exp (t • (-(3 : ℂ) • (1 : Matrix Bool Bool ℂ) +
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator PauliX PauliZ 3 5))‖ ≤ 3 * Real.exp (-3 * t) := by
  have h := physical_evolution_norm_bound Bool PauliX PauliZ 3 5 4 t
    pauliX_unitary pauliZ_unitary x_square pauliZ_mul_self xz_anticommute
    (by norm_num) (by norm_num)
  norm_num at h
  simpa [mul_comm] using h

example : Filter.Tendsto
    (fun t : ℝ => NormedSpace.exp (t • (-(3 : ℂ) • (1 : Matrix Bool Bool ℂ) +
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator PauliX PauliZ 3 5))) Filter.atTop (nhds 0) :=
  physical_evolution_tendsto_zero Bool PauliX PauliZ 3 5 4
    pauliX_unitary pauliZ_unitary x_square pauliZ_mul_self xz_anticommute
    (by norm_num) (by norm_num) (by norm_num)

/-- Empty data spaces are allowed by the decay bound, without a fake nonzero input. -/
example (t : ℝ) :
    ‖NormedSpace.exp (t • (-(3 : ℂ) • (1 : Matrix (Fin 0) (Fin 0) ℂ) +
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator 1 1 3 5))‖ ≤ Real.exp (-3 * t) * 3 := by
  have h := physical_evolution_norm_bound (Fin 0) 1 1 3 5 4 t
    (Matrix.unitaryGroup (Fin 0) ℂ).one_mem (Matrix.unitaryGroup (Fin 0) ℂ).one_mem
    (by simp) (by simp) (Subsingleton.elim _ _) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h


/-- An explicit nonzero coefficient perturbation also consumes the same paid window. -/
example :
    let d : Fin 3 → ℂ := ![1, Complex.I / 100, 0]
    let m := staticLchsWindow (coefficientMass d) (1/3)
    0 < m ∧ (m : ℝ) ≤ 953/50 ∧
    ∀ j : Fin m,
      ((staticLchsWord j.val).count .inputF +
        (staticLchsWord j.val).count .inputB : ℝ) ≤ 978/25 ∧
      ((staticLchsWord j.val).count .selectF +
        (staticLchsWord j.val).count .selectB : ℝ) ≤ 978/25 ∧
      (staticLchsWord j.val).count .coefF = 2*j.val+1 ∧
      (staticLchsWord j.val).count .coefB = 2*j.val+1 ∧
      (staticLchsWord j.val).count .reflect = j.val ∧
      (staticLchsWord j.val).count .mark = j.val ∧
      (staticLchsWord j.val).length = 10*j.val+4 := by
  have h := rescaled_lcu_approximate_access_budget Bool PauliX PauliZ 1
    3 5 4 0 false (![1, Complex.I / 100, 0]) (1/100)
    pauliX_unitary pauliZ_unitary x_square pauliZ_mul_self xz_anticommute
    (Matrix.unitaryGroup Bool ℂ).one_mem (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients, Fin.sum_univ_succ, norm_div]) (by norm_num)
  dsimp only at h
  rw [show (1 + (|5| + |3|) / 4 : ℝ) = 3 by norm_num] at h
  norm_num at h ⊢
  exact h

/-- All three physical properties come from the uniform structure theorem. -/
example :
    ((3 : ℂ) • ((1 : Matrix Bool Bool ℂ) - PauliZ)).PosSemidef ∧
    (∃ v : Qatlib.Foundations.PureStateMath.QState Bool, v ≠ 0 ∧ ((3 : ℂ) • (1 - PauliZ)) *ᵥ v = 0) ∧
    ((5 : ℂ) • PauliX) * ((3 : ℂ) • (1 - PauliZ)) ≠
      ((3 : ℂ) • (1 - PauliZ)) * ((5 : ℂ) • PauliX) :=
  anticommuting_loss_structure Bool PauliX PauliZ 3 5
    pauliX_unitary pauliZ_unitary x_square pauliZ_mul_self xz_anticommute
    (by norm_num) (by norm_num)

end Qatlib.Tests.LCHSCommutatorScaling
