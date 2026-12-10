module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerPair
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.BudgetTruncation
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.OutputReadout
public import Qatlib.Concepts.FreshCopyExec.QpeConsumers.NumericalControlledCopy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Query cutoff for an actual forward-and-adjoint instrument protocol -/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

open Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator BigOperators
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.FreshCopyExec.QpeConsumers

/-- A query tag selects the forward unitary or the adjoint on the full workspace. -/
noncomputable def prepQueryChannel {D : ℕ} (U : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    Bool → QuantumChannel D D
  | false => unitaryChannel U hU
  | true => unitaryChannel Uᴴ (conjTranspose_mem_unitaryGroup hU)

/-- A single forward or inverse replacement has the same trace-norm estimate, even on a
subnormalized input created by the preceding measurement. -/
theorem prepQueryChannel_error {D : ℕ} (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (mode : Bool) (ρ : Operator D) (hρ : ρ.PosSemidef) :
    Matrix.traceNorm ((prepQueryChannel U hU mode).map ρ -
      (prepQueryChannel V hV mode).map ρ) / 2 ≤ ‖U - V‖ * (Matrix.trace ρ).re := by
  have hnorm : Matrix.traceNorm ρ = (Matrix.trace ρ).re := by
    simpa using congrArg Complex.re hρ.traceNorm_eq_trace
  cases mode with
  | false =>
    have h := numeric_conjugation_error U V ρ hU hV
    rw [hnorm] at h
    change Matrix.traceNorm (U * ρ * Uᴴ - V * ρ * Vᴴ) / 2 ≤ _
    linarith
  | true =>
    have h := numeric_conjugation_error Uᴴ Vᴴ ρ
      (conjTranspose_mem_unitaryGroup hU) (conjTranspose_mem_unitaryGroup hV)
    rw [hnorm, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose] at h
    change Matrix.traceNorm (Uᴴ * ρ * Uᴴᴴ - Vᴴ * ρ * Vᴴᴴ) / 2 ≤ _
    linarith

/-- Probability-weighted terminal score of the actual finite instrument branches. -/
noncomputable def prepProtocolScore {D R : ℕ} (O : Bool → QuantumChannel D D)
    (S : ℝ → Fin R) (P : Program D R) (ρ : Operator D) (f : Path P → ℝ) : ℝ :=
  ∑ p, (Matrix.trace (pathMap O S P p ρ)).re * f p

/-- The unconditional expected query count charges each forward and inverse call along the
path that executed it, including paths stopped before any query. -/
noncomputable def prepProtocolQueries {D R : ℕ} (O : Bool → QuantumChannel D D)
    (S : ℝ → Fin R) (P : Program D R) (ρ : Operator D) : ℝ :=
  prepProtocolScore O S P ρ (fun p => (pathCharge P p).1)

/-- Terminal scores in the unit interval change by at most half the full record
variation because the two executions have equal total mass. -/
theorem prepProtocolScore_distance {D R : ℕ} (O V : Bool → QuantumChannel D D)
    (S : ℝ → Fin R) (P : Program D R) (ρ : Operator D) (f : Path P → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) :
    |prepProtocolScore O S P ρ f - prepProtocolScore V S P ρ f| ≤
      recordDistance O V S P ρ ρ := by
  let a (p : Path P) := (Matrix.trace (pathMap O S P p ρ)).re
  let b (p : Path P) := (Matrix.trace (pathMap V S P p ρ)).re
  have hz : ∑ p, (a p - b p) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [a, b, path_mass_total, sub_self]
  have hs : prepProtocolScore O S P ρ f - prepProtocolScore V S P ρ f =
      ∑ p, (a p - b p) * (f p - 1/2) := by
    symm
    calc
      _ = (∑ p, (a p - b p) * f p) - (∑ p, (a p - b p)) * (1/2) := by
        simp only [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = _ := by
        rw [hz, zero_mul, sub_zero]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rfl
  rw [hs]
  calc
    _ ≤ ∑ p, |(a p - b p) * (f p - 1/2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, |a p - b p| * (1/2) := by
      apply Finset.sum_le_sum
      intro p _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
        constructor <;> linarith [(hf p).1, (hf p).2])) (abs_nonneg _)
    _ = recordDistance O V S P ρ ρ := by
      rw [← Finset.sum_mul]
      simp only [recordDistance, a, b]
      ring

/-- The finite-program hybrid consumes the local matrix replacement estimate, with both
directions chosen by the same query-independent protocol. -/
theorem prepProtocolScore_hybrid {D R : ℕ} (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (S : ℝ → Fin R) (P : Program D R) (ρ : Operator D) (hρ : ρ.PosSemidef)
    (htrace : (Matrix.trace ρ).re = 1) (f : Path P → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) :
    |prepProtocolScore (prepQueryChannel U hU) S P ρ f -
      prepProtocolScore (prepQueryChannel V hV) S P ρ f| ≤ ‖U - V‖ * queryDepth P := by
  let singleton : FinDist Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  have h := adaptive_query_hybrid singleton (fun _ => prepQueryChannel U hU)
    (prepQueryChannel V hV) S ‖U - V‖ (norm_nonneg _) (by
      intro mode τ hτ
      simpa [singleton] using prepQueryChannel_error U V hU hV mode τ hτ)
    P ρ hρ
  exact (prepProtocolScore_distance _ _ S P ρ f hf).trans (by simpa [singleton, htrace] using h)

/-- Query cutoff keeps the original score on retained paths and outputs zero on a cut
path. The removed mass is at most the actual expectation divided by cap plus one. -/
theorem prepProtocolScore_truncate {D R : ℕ} (O : Bool → QuantumChannel D D)
    (S : ℝ → Fin R) (P : Program D R) (ρ : Operator D) (hρ : ρ.PosSemidef)
    (htrace : (Matrix.trace ρ).re = 1) (f : Path P → ℝ) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    (cap slots : ℕ) (hs : ∀ p : Path P, (pathCharge P p).2 ≤ slots) :
    let cut := prepProtocolScore O S (truncateProgram P cap slots) ρ
      (fun p => ((finishPath P cap slots p).map f).getD 0)
    cut ≤ prepProtocolScore O S P ρ f ∧
      prepProtocolScore O S P ρ f - cut ≤ prepProtocolQueries O S P ρ / ((cap : ℝ) + 1) := by
  dsimp only
  unfold prepProtocolScore
  rw [truncate_weight_sum O S P cap slots ρ (fun p => (p.map f).getD 0)]
  let μ := pathLaw O S P ρ hρ htrace
  have he (p : Path P) : ((budgetOutcome P cap slots p).map f).getD 0 =
      if (pathCharge P p).1 ≤ cap then f p else 0 := by
    by_cases hp : (pathCharge P p).1 ≤ cap <;>
      simp [budgetOutcome, withinBudget, hs p, hp]
  simp_rw [he]
  have hden : 0 < (cap : ℝ) + 1 := by positivity
  constructor
  · apply Finset.sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_left _ (μ.nonneg p)
    split_ifs
    · exact le_rfl
    · exact (hf p).1
  · have htail := nat_cost_tail μ (fun p => (pathCharge P p).1) cap
    rw [Finset.sum_filter] at htail
    have hceil : (∑ p, if cap < (pathCharge P p).1 then μ.prob p else 0) ≤
        prepProtocolQueries O S P ρ / ((cap : ℝ) + 1) := by
      apply (le_div_iff₀ hden).mpr
      simpa [Nat.cast_add, mul_comm, prepProtocolQueries, prepProtocolScore, FinDist.expect, μ,
        pathLaw] using htail
    apply le_trans _ hceil
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p _
    change μ.prob p * f p -
      μ.prob p * (if (pathCharge P p).1 ≤ cap then f p else 0) ≤ _
    by_cases hb : (pathCharge P p).1 ≤ cap
    · simp [hb, Nat.not_lt_of_ge hb]
    · simpa [hb, Nat.lt_of_not_ge hb] using
        mul_le_mul_of_nonneg_left (hf p).2 (μ.nonneg p)

/-- Seed the aborted runs with score zero. The resulting directional prefix inequality needs
only the leading oracle's Markov tail, including at cap zero. -/
theorem prepProtocolPrefixOneTail {D R : ℕ} (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (S : ℝ → Fin R) (P : Program D R) (ρ : Operator D) (hρ : ρ.PosSemidef)
    (htrace : (Matrix.trace ρ).re = 1) (f : Path P → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) (cap slots : ℕ)
    (hs : ∀ p : Path P, (pathCharge P p).2 ≤ slots) :
    let O := prepQueryChannel U hU
    let O' := prepQueryChannel V hV
    prepProtocolScore O S P ρ f - prepProtocolScore O' S P ρ f ≤
      ‖U - V‖ * (cap : ℝ) +
        prepProtocolQueries O S P ρ / ((cap : ℝ) + 1) := by
  let cut := truncateProgram P cap slots
  let g (p : Path cut) := ((finishPath P cap slots p).map f).getD 0
  have hg (p : Path cut) : 0 ≤ g p ∧ g p ≤ 1 := by
    unfold g
    cases finishPath P cap slots p with
    | none => exact ⟨le_rfl, zero_le_one⟩
    | some q => exact hf q
  have h₁ := (prepProtocolScore_truncate (prepQueryChannel U hU) S P ρ hρ htrace f hf
    cap slots hs).2
  have h₂ := (prepProtocolScore_truncate (prepQueryChannel V hV) S P ρ hρ htrace f hf
    cap slots hs).1
  have hc : (queryDepth cut : ℝ) ≤ cap := by exact_mod_cast truncate_depth_le P cap slots
  have hh := (le_abs_self _).trans (prepProtocolScore_hybrid U V hU hV S cut ρ hρ htrace g hg)
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  dsimp only at h₁ h₂ ⊢
  change prepProtocolScore _ S P ρ f - prepProtocolScore _ S cut ρ g ≤ _ at h₁
  change prepProtocolScore _ S cut ρ g ≤ prepProtocolScore _ S P ρ f at h₂
  linarith [hh']

/-- The two-tail prefix inequality follows from the executable one-tail bound. -/
theorem prepProtocolPrefix {D R : ℕ} (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (S : ℝ → Fin R) (P : Program D R) (ρ : Operator D) (hρ : ρ.PosSemidef)
    (htrace : (Matrix.trace ρ).re = 1) (f : Path P → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) (cap slots : ℕ)
    (hs : ∀ p : Path P, (pathCharge P p).2 ≤ slots) :
    let O := prepQueryChannel U hU
    let O' := prepQueryChannel V hV
    prepProtocolScore O S P ρ f - prepProtocolScore O' S P ρ f ≤
      ‖U - V‖ * (cap : ℝ) +
        (prepProtocolQueries O S P ρ + prepProtocolQueries O' S P ρ) / ((cap : ℝ) + 1) := by
  have hq : 0 ≤ prepProtocolQueries (prepQueryChannel V hV) S P ρ := by
    apply Finset.sum_nonneg
    intro p _
    exact mul_nonneg ((pathLaw _ S P ρ hρ htrace).nonneg p) (Nat.cast_nonneg _)
  have hden : 0 ≤ (cap : ℝ) + 1 := by positivity
  exact (prepProtocolPrefixOneTail U V hU hV S P ρ hρ htrace f hf cap slots hs).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (le_add_of_nonneg_right hq) hden))

/-- For positive directional score separation, the oracle on the leading side alone
incurs a condition-number expected query cost. -/
theorem prepProtocolExpectedLowerOneTail {D R : ℕ} (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    {χ gap Q : ℝ} (hχ : 0 < χ) (hgap : 0 < gap) (hd : ‖U - V‖ ≤ 2 / χ)
    (S : ℝ → Fin R) (P : Program D R) (ρ : Operator D) (hρ : ρ.PosSemidef)
    (htrace : (Matrix.trace ρ).re = 1) (f : Path P → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    (hgood : gap ≤ prepProtocolScore (prepQueryChannel U hU) S P ρ f -
      prepProtocolScore (prepQueryChannel V hV) S P ρ f)
    (hQU : prepProtocolQueries (prepQueryChannel U hU) S P ρ ≤ Q) :
    gap ^ 2 * χ / 8 ≤ Q := by
  let slots := Finset.univ.sup (fun p : Path P => (pathCharge P p).2)
  have h := g14OracleLower (queries := Q / 2) hχ hgap (fun cap => by
    have hp := prepProtocolPrefixOneTail U V hU hV S P ρ hρ htrace f hf cap slots
      (fun p => Finset.le_sup (f := fun p : Path P => (pathCharge P p).2) (Finset.mem_univ p))
    dsimp only at hp
    have he : (2 : ℝ) * (Q / 2) = Q := by ring
    rw [he]
    exact (hgood.trans hp).trans
      (add_le_add (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right hQU (by positivity))))
  linarith

/-- A legal finite instrument protocol with the specified measurable gap needs the
condition-number query lower bound once the actual hard pair has distance at most `2/χ`. -/
theorem prepProtocolExpectedLower {D R : ℕ} (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    {χ gap Q : ℝ} (hχ : 0 < χ) (hgap : 0 < gap) (hd : ‖U - V‖ ≤ 2 / χ)
    (S : ℝ → Fin R) (P : Program D R) (ρ : Operator D) (hρ : ρ.PosSemidef)
    (htrace : (Matrix.trace ρ).re = 1) (f : Path P → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    (hgood : gap ≤ prepProtocolScore (prepQueryChannel U hU) S P ρ f -
      prepProtocolScore (prepQueryChannel V hV) S P ρ f)
    (hQU : prepProtocolQueries (prepQueryChannel U hU) S P ρ ≤ Q)
    (_hQV : prepProtocolQueries (prepQueryChannel V hV) S P ρ ≤ Q) :
    gap ^ 2 * χ / 16 ≤ Q := by
  have h := prepProtocolExpectedLowerOneTail U V hU hV hχ hgap hd S P ρ hρ htrace f hf hgood hQU
  have hpos : 0 ≤ gap ^ 2 * χ := by positivity
  linarith

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower
