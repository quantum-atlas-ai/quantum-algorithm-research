module

public import QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalCommonSource

import Qatlib.Concepts.FreshCopyExec.QpeConsumers.NumericalControlledCopy
import Qatlib.Concepts.HspRecovery.SieveLaw.MixedSelectivePerturbation
import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteDistributionVariation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalKnownOperations
open QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalSourceQueries
open QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalCommonSource
open scoped BigOperators Classical ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- The two declared unitary query directions give one source ledger.
A charged known-operation receipt and a query-free terminal diagnostic
yield simultaneous bounds on that ledger and on the original known calls. -/
theorem simultaneous_unitary_source_cost {V : Type*} [Fintype V] [DecidableEq V] {D R : ℕ}
    (S : ℝ → Fin R) (P : Program D R) (A : KnownOperationSupports V P)
    (ρ : Operator D) (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    (U₀ U₁ : Bool → Operator D)
    (hU₀ : ∀ d, U₀ d ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hU₁ : ∀ d, U₁ d ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (H W : V → Operator D) (hH : ∀ j, H j ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hUH : ∀ j d, U₀ d * H j = H j * U₀ d)
    (hW : ∀ j, (H j)ᴴ * W j * H j = W j)
    (hlocal : ∀ j, CoordinateLocality (unitaryChannel (H j) (hH j)) j P A)
    (b : ℕ) (hb₀ : 0 < b) (hb : ∀ p s, s ∈ supportsOnPath P A p → s.card ≤ b)
    (σ C knownGap queryGap : ℝ) (hσ : 0 < σ) (hC : 0 < C)
    (hnear : ∀ d, ‖U₁ d - U₀ d‖ ≤ 4 * σ)
    (m : V → ℝ) (hm : ∀ j, -C ≤ m j ∧ m j ≤ C) (success : Finset (Path P))
    (hspectral : ∀ j (X : Operator D), X.PosSemidef →
      -C * (Matrix.trace X).re ≤ (Matrix.trace (W j * X)).re ∧
      (Matrix.trace (W j * X)).re ≤ C * (Matrix.trace X).re)
    (F : Path P → Program D R) (hF : ∀ p q, (pathCharge (F p) q).1 = 0)
    (event : Finset (Path (bind P F)))
    (hQuery : queryGap ≤
      (∑ p ∈ event, (Matrix.trace
        (pathMap (fun d => unitaryChannel (U₁ d) (hU₁ d)) S (bind P F) p ρ)).re) -
       ∑ p ∈ event, (Matrix.trace
        (pathMap (fun d => unitaryChannel (U₀ d) (hU₀ d)) S (bind P F) p ρ)).re)
    (hKnown : ∀ j,
      let baseline := fun d => unitaryChannel (U₀ d) (hU₀ d)
      let variant := fun d => (unitaryChannel (H j) (hH j)).comp (baseline d)
      let centered (X : Operator D) := (Matrix.trace (W j * X)).re - m j * (Matrix.trace X).re
      knownGap ≤ (∑ p ∈ success, centered (pathMap variant S P p ρ)) -
        ∑ p ∈ success, centered (pathMap baseline S P p ρ)) :
    let baseline := fun d => unitaryChannel (U₀ d) (hU₀ d)
    ((Fintype.card V : ℝ) * knownGap / (2 * C * (b : ℝ)) ≤
      expectedKnownOperationsFor baseline S P A ρ) ∧
    (queryGap / (4 * σ) ≤ expectedSourceQueries baseline S P ρ) ∧
    (Fintype.card V : ℝ) * knownGap / (2 * C * (b : ℝ)) + queryGap / (4 * σ) ≤
      expectedCommonSourceCost baseline S P A ρ := by
  classical
  let O₀ (d : Bool) := unitaryChannel (U₀ d) (hU₀ d)
  let O₁ (d : Bool) := unitaryChannel (U₁ d) (hU₁ d)
  let Q (j : V) := unitaryChannel (H j) (hH j)
  let O (j : V) (d : Bool) := (Q j).comp (O₀ d)
  let observe (j : V) (p : Path P) (X : Operator D) :=
    if p ∈ success then (Matrix.trace (W j * X)).re - m j * (Matrix.trace X).re else 0
  have hcomm (j : V) (d : Bool) (X : Operator D) :
      (O₀ d).map ((Q j).map X) = (Q j).map ((O₀ d).map X) := by
    have hc : (conjBranch (U₀ d)).comp (conjBranch (H j)) =
        (conjBranch (H j)).comp (conjBranch (U₀ d)) := by
      rw [conjBranch_comp, conjBranch_comp, hUH j d]
    exact DFunLike.congr_fun hc X
  have htraceW (j : V) (X : Operator D) :
      Matrix.trace (W j * (Q j).map X) = Matrix.trace (W j * X) := by
    change Matrix.trace (W j * (H j * X * (H j)ᴴ)) = _
    calc
      _ = Matrix.trace ((W j * H j) * (X * (H j)ᴴ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((H j)ᴴ * (W j * H j)) * X) := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle' (W j * H j) X (H j)ᴴ
      _ = _ := by rw [← Matrix.mul_assoc (H j)ᴴ (W j) (H j), hW j]
  have hinv (j : V) (p : Path P) (X : Operator D) :
      observe j p ((Q j).map X) = observe j p X := by
    simp only [observe, htraceW, (Q j).tracePreserving X]
  have hbds (j : V) (p : Path P) (X : Operator D) (hX : X.PosSemidef) :
      (-C - m j) * (Matrix.trace X).re ≤ observe j p X ∧
        observe j p X ≤ (C - m j) * (Matrix.trace X).re := by
    by_cases hp : p ∈ success
    · simp only [observe, ite_eq_left hp, sub_mul]
      exact ⟨sub_le_sub_right (hspectral j X hX).1 _, sub_le_sub_right (hspectral j X hX).2 _⟩
    · simp only [observe, ite_eq_right hp]
      have hmass : 0 ≤ (Matrix.trace X).re := (RCLike.nonneg_iff.mp hX.trace_nonneg).1
      exact ⟨mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm j).1) hmass,
        mul_nonneg (sub_nonneg.mpr (hm j).2) hmass⟩
  have hsum (L : Bool → QuantumChannel D D) (j : V) :
      (∑ p : Path P, observe j p (pathMap L S P p ρ)) =
        ∑ p ∈ success, ((Matrix.trace (W j * pathMap L S P p ρ)).re -
          m j * (Matrix.trace (pathMap L S P p ρ)).re) := by
    have hf : Finset.univ.filter (fun p : Path P => p ∈ success) = success := by
      ext p
      simp
    simp only [observe]
    rw [← Finset.sum_filter, hf]
  have hgiven (j : V) : knownGap ≤
      (∑ p : Path P, observe j p (pathMap (O j) S P p ρ)) -
      ∑ p : Path P, observe j p (pathMap O₀ S P p ρ) := by
    simpa only [hsum] using hKnown j
  have hstep (d : Bool) (X : Operator D) (hX : X.PosSemidef) :
      Matrix.traceNorm ((O₁ d).map X - (O₀ d).map X) / 2 ≤
        (4 * σ) * (Matrix.trace X).re := by
    have he := Qatlib.Concepts.FreshCopyExec.QpeConsumers.numeric_conjugation_error
      (U₁ d) (U₀ d) X (hU₁ d) (hU₀ d)
    rw [Qatlib.Concepts.HspRecovery.SieveLaw.posSemidef_traceNorm_eq_re hX] at he
    have hmass : 0 ≤ (Matrix.trace X).re := (RCLike.nonneg_iff.mp hX.trace_nonneg).1
    change Matrix.traceNorm (U₁ d * X * (U₁ d)ᴴ - U₀ d * X * (U₀ d)ᴴ) / 2 ≤ _
    calc
      _ ≤ (2 * ‖U₁ d - U₀ d‖ * (Matrix.trace X).re) / 2 :=
        div_le_div_of_nonneg_right he (by norm_num)
      _ = ‖U₁ d - U₀ d‖ * (Matrix.trace X).re := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hnear d) hmass
  have hrecord : queryGap ≤ recordDistance O₁ O₀ S (bind P F) ρ ρ := by
    have ht := Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteDistributionVariation.event_distance
      (pathLaw O₁ S (bind P F) ρ hρ htrace) (pathLaw O₀ S (bind P F) ρ hρ htrace) event
    exact hQuery.trans ((le_abs_self _).trans ht)
  exact common_source_resource_lower Q O₀ O₁ O (fun _ _ _ => rfl) hcomm S P A ρ hρ htrace
    b hb₀ hb hlocal observe hinv (fun j => -C - m j) (fun j => C - m j)
    (2 * C) knownGap queryGap (4 * σ) (by positivity) (fun _ => by ring) (by positivity)
    (fun j p => (hbds j p _ ((pathMap_cp O₀ S P p).positive hρ)).1)
    (fun j p => (hbds j p _ ((pathMap_cp (O j) S P p).positive hρ)).2)
    hgiven hstep F hF hrecord

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
