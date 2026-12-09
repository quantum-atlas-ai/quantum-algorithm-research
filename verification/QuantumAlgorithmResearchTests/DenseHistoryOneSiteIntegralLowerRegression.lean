import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosEstimatorLower
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! A lower bound from correctness on the two actual original integrals.
There is no supplied answer formula, separation law, or decision promise. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryOneSiteIntegralLowerRegression

open MeasureTheory Matrix
open QuantumAlgorithmResearch.DenseHistory
open OneSiteHalmosReadout
open scoped Classical Interval Matrix.Norms.L2Operator

example (a h T : ℝ) (hh : 0<h) :
    (∫ t in (0:ℝ)..T,
      (Matrix.trace (((HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a h) t)ᴴ*
        QuantumAlgorithmResearch.DenseHistory.pauliY*
          HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a h) t)*
          ketDensity (Qatlib.Foundations.PureStateMath.Ket false))).re)=(Real.cos (2*h*T)-1)/(2*h) :=
  OneSiteHalmosIntegral.integral_closed a h T hh

example (R : Type*) [Fintype R] [DecidableEq R] (a ε T : ℝ)
    (C : Circuit (Workspace R)) (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (d : Workspace R → ℝ)
    (ha : 1 ≤ a) (hε : 0<ε) (hε1 : ε ≤ 1/16) (hT : 1 ≤ T)
    (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (hfail0 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a 0) C ψ)
      (Finset.univ.filter (fun z => ε < |d z-
        ∫ t in (0:ℝ)..T,
          (Matrix.trace (((HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a 0) t)ᴴ*
            QuantumAlgorithmResearch.DenseHistory.pauliY*
              HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a 0) t)*
              ketDensity (Qatlib.Foundations.PureStateMath.Ket false))).re|)) ≤ (1:ℝ)/3)
    (hfail1 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (hardFrequency ε T)) C ψ)
      (Finset.univ.filter (fun z => ε < |d z-
        ∫ t in (0:ℝ)..T,
          (Matrix.trace (((HamiltonianEvolution
            (OneSiteHalmosOracle.hamiltonian a (hardFrequency ε T)) t)ᴴ*
              QuantumAlgorithmResearch.DenseHistory.pauliY*HamiltonianEvolution
                (OneSiteHalmosOracle.hamiltonian a (hardFrequency ε T)) t)*
                  ketDensity (Qatlib.Foundations.PureStateMath.Ket false))).re|)) ≤ (1:ℝ)/3) :
    a*T^2/(96*ε) ≤ (QueryCount C:ℝ) :=
  OneSiteHalmosEstimatorLower.integral_estimator_queries R a ε T C ψ d
    ha hε hε1 hT hC hψ hfail0 hfail1

end QuantumAlgorithmResearchTests.DenseHistoryOneSiteIntegralLowerRegression
