import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosGappedLower
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! Two original integrals, with the same canonical promised gap and
normalization, force queries in the same actual supplied-oracle program. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryOneSiteFixedGapLowerRegression

open Matrix MeasureTheory
open QuantumAlgorithmResearch.DenseHistory
open OneSiteHalmosReadout OneSiteHalmosGappedParameters
open scoped Classical Interval Matrix.Norms.L2Operator

example (a ω T : ℝ) (hω : 0<ω) :
    (∫ t in (0:ℝ)..T,
      (Matrix.trace (((HamiltonianEvolution (OneSiteHalmosOracle.hamiltonian a (ω/2)) t)ᴴ*
        ketDensity (Qatlib.Foundations.PureStateMath.Ket false)*HamiltonianEvolution
          (OneSiteHalmosOracle.hamiltonian a (ω/2)) t)*ketDensity (Qatlib.Foundations.PureStateMath.Ket false))).re)=
      T/2+Real.sin (ω*T)/(2*ω) :=
  OneSiteHalmosProjectorIntegral.integral_closed a ω T hω

example (a Δ T eps : ℝ) (hΔ : 0<Δ) (heps : 0<eps) (ha : 4*Δ ≤ a)
    (hT : 8 ≤ Δ*T) (hacc : eps ≤ 1/(64*Δ)) :
    let r : Regime a Δ T eps := ⟨hΔ,heps,ha,hT,hacc⟩
    FilteredEvolution.ObservableBohrGap
      (OneSiteHalmosOracle.hamiltonian a (omega0 Δ T/2))
      (OneSiteHalmosGappedLower.hermitian0 r) OneSiteHalmosProjectorIntegral.P0 Δ ∧
    FilteredEvolution.ObservableBohrGap
      (OneSiteHalmosOracle.hamiltonian a (omega1 Δ T eps/2))
      (OneSiteHalmosGappedLower.hermitian1 r) OneSiteHalmosProjectorIntegral.P0 Δ := by
  let r : Regime a Δ T eps := ⟨hΔ,heps,ha,hT,hacc⟩
  exact ⟨OneSiteHalmosGappedLower.actual_gap0 r,OneSiteHalmosGappedLower.actual_gap1 r⟩

example (R : Type*) [Fintype R] [DecidableEq R] (a Δ T eps : ℝ)
    (C : Circuit (Workspace R)) (ψ : Qatlib.Foundations.PureStateMath.QState (Workspace R)) (d : Workspace R → ℝ)
    (hΔ : 0<Δ) (heps : 0<eps) (ha : 4*Δ ≤ a) (hT : 8 ≤ Δ*T)
    (hacc : eps ≤ 1/(64*Δ)) (hC : IsUnitaryCircuit C) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (hfail0 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega0 Δ T/2)) C ψ)
      (Finset.univ.filter (fun z => eps<
        |d z-OneSiteHalmosProjectorIntegral.integral a (omega0 Δ T) T|)) ≤ (1:ℝ)/3)
    (hfail1 : Qatlib.Foundations.PureStateMath.MeasureProb (Run (suppliedQuery R a (omega1 Δ T eps/2)) C ψ)
      (Finset.univ.filter (fun z => eps<
        |d z-OneSiteHalmosProjectorIntegral.integral a (omega1 Δ T eps) T|)) ≤ (1:ℝ)/3) :
    a*T/(384*Δ*eps) ≤ (QueryCount C:ℝ) :=
  OneSiteHalmosGappedLower.estimator_queries R a Δ T eps C ψ d
    hΔ heps ha hT hacc hC hψ hfail0 hfail1

end QuantumAlgorithmResearchTests.DenseHistoryOneSiteFixedGapLowerRegression
