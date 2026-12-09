module

public import QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalKnownOperations
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalSourceQueries
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.OutputReadout

import Mathlib.Tactic.Positivity

@[expose] public section

/-!

# Simultaneous resource bounds on one source execution
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalKnownOperations
open QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalSourceQueries
open scoped BigOperators Classical ComplexOrder

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalCommonSource

/-- The expected sum of paid known calls and source calls on the same
baseline paths, with no oracle-independent bound substituted for either
path count. -/
noncomputable def expectedCommonSourceCost {V : Type*} {D R : ℕ}
    (O₀ : Bool → QuantumChannel D D) (S : ℝ → Fin R)
    (P : Program D R) (A : KnownOperationSupports V P) (ρ : Operator D) : ℝ :=
  ∑ p : Path P, (((supportsOnPath P A p).length + (pathCharge P p).1 : ℕ) : ℝ) *
    (Matrix.trace (pathMap O₀ S P p ρ)).re

/-- An appended query-free terminal instrument leaves the expected source
count unchanged, including when its choice depends on the original path. -/
theorem expectedSourceQueries_bind_query_free {D R : ℕ}
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R)
    (P : Program D R) (F : Path P → Program D R)
    (hF : ∀ p q, (pathCharge (F p) q).1 = 0) (ρ : Operator D) :
    expectedSourceQueries O S (bind P F) ρ = expectedSourceQueries O S P ρ := by
  classical
  unfold expectedSourceQueries
  let weight (r : Path (bind P F)) :=
    ((pathCharge (bind P F) r).1 : ℝ) *
      (Matrix.trace (pathMap O S (bind P F) r ρ)).re
  change (∑ r : Path (bind P F), weight r) = _
  calc
    _ = ∑ pq : (p : Path P) × Path (F p), weight (joinPath P F pq.1 pq.2) :=
      (Equiv.sum_comp (bindPathEquiv P F) weight).symm
    _ = ∑ p : Path P, ∑ q : Path (F p), ((pathCharge P p).1 : ℝ) *
        (Matrix.trace (pathMap O S (F p) q (pathMap O S P p ρ))).re := by
      simp only [Fintype.sum_sigma, weight, pathCharge_bind, hF, add_zero, pathMap_bind,
        LinearMap.comp_apply]
    _ = _ := by simp only [← Finset.mul_sum, path_mass_total]

/-- A terminal diagnostic distinguishes a nearby source, and commuting
local modifications force paid known calls, both on one baseline run.
The query-free diagnostic is outside the charged known-operation ledger. -/
theorem common_source_resource_lower {V : Type*} [Fintype V] [DecidableEq V] {D R : ℕ}
    (Q : V → QuantumChannel D D) (O₀ O₁ : Bool → QuantumChannel D D)
    (O : V → Bool → QuantumChannel D D)
    (hsource : ∀ j mode X, (O j mode).map X = (Q j).map ((O₀ mode).map X))
    (hcomm : ∀ j mode X, (O₀ mode).map ((Q j).map X) = (Q j).map ((O₀ mode).map X))
    (S : ℝ → Fin R) (P : Program D R) (A : KnownOperationSupports V P)
    (ρ : Operator D) (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    (b : ℕ) (hb₀ : 0 < b) (hb : ∀ p s, s ∈ supportsOnPath P A p → s.card ≤ b)
    (hlocal : ∀ j, CoordinateLocality (Q j) j P A)
    (observe : V → Path P → Operator D → ℝ)
    (hinv : ∀ j p X, observe j p ((Q j).map X) = observe j p X)
    (α β : V → ℝ) (width knownGap queryGap δ : ℝ)
    (hwidth : 0 < width) (hspan : ∀ j, β j - α j = width) (hδ : 0 < δ)
    (hbase : ∀ j p, α j * (Matrix.trace (pathMap O₀ S P p ρ)).re ≤
      observe j p (pathMap O₀ S P p ρ))
    (halt : ∀ j p, observe j p (pathMap (O j) S P p ρ) ≤
      β j * (Matrix.trace (pathMap (O j) S P p ρ)).re)
    (hknownGap : ∀ j, knownGap ≤
      (∑ p : Path P, observe j p (pathMap (O j) S P p ρ)) -
      ∑ p : Path P, observe j p (pathMap O₀ S P p ρ))
    (hqueryStep : ∀ mode (X : Operator D), X.PosSemidef →
      Matrix.traceNorm ((O₁ mode).map X - (O₀ mode).map X) / 2 ≤
        δ * (Matrix.trace X).re)
    (F : Path P → Program D R) (hF : ∀ p q, (pathCharge (F p) q).1 = 0)
    (hqueryGap : queryGap ≤ recordDistance O₁ O₀ S (bind P F) ρ ρ) :
    ((Fintype.card V : ℝ) * knownGap / (width * (b : ℝ)) ≤
      expectedKnownOperationsFor O₀ S P A ρ) ∧
    (queryGap / δ ≤ expectedSourceQueries O₀ S P ρ) ∧
    (Fintype.card V : ℝ) * knownGap / (width * (b : ℝ)) + queryGap / δ ≤
      expectedCommonSourceCost O₀ S P A ρ := by
  have hg := expectedKnownOperations_of_readout_gap_for Q O₀ O hsource hcomm
    S P A ρ hρ htrace b hb hlocal observe hinv α β width knownGap hwidth.le hspan
    hbase halt hknownGap
  have hG : (Fintype.card V : ℝ) * knownGap / (width * (b : ℝ)) ≤
      expectedKnownOperationsFor O₀ S P A ρ := by
    apply (div_le_iff₀ (by positivity : 0 < width * (b : ℝ))).mpr
    simpa only [mul_comm (expectedKnownOperationsFor O₀ S P A ρ)] using hg
  have hQ : queryGap / δ ≤ expectedSourceQueries O₀ S P ρ := by
    apply (div_le_iff₀ hδ).mpr
    have h := hqueryGap.trans
      (recordDistance_le_expectedSourceQueries O₁ O₀ S δ hqueryStep (bind P F) ρ hρ)
    rw [expectedSourceQueries_bind_query_free O₀ S P F hF ρ] at h
    simpa only [mul_comm (expectedSourceQueries O₀ S P ρ)] using h
  refine ⟨hG, hQ, ?_⟩
  have hcost : expectedCommonSourceCost O₀ S P A ρ =
      expectedKnownOperationsFor O₀ S P A ρ + expectedSourceQueries O₀ S P ρ := by
    simp only [expectedCommonSourceCost, expectedKnownOperationsFor, expectedSourceQueries,
      Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [hcost]
  exact add_le_add hG hQ

end QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalCommonSource
