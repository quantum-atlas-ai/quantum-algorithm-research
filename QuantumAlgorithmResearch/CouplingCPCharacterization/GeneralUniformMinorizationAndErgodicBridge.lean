import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDoeblinCouplingCharacterization
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Classical Doeblin minorization, grand-seed coalescence, and multi-step ergodic bridges

This module provides three concrete, easy-to-verify classical minorization mechanisms
that discharge the one-step (`r = 1`) and multi-step (`r`-step) Doeblin survival
hypotheses of `GeneralDoeblinCouplingCharacterization`:
1. **Classical Doeblin measure & single target-state minorization**:
   - Lower-bounding `S.coupling z₀ z₀ x y ≥ γ` at a single state `z₀ : Ω` (which may
     depend on `(x, y)` or be uniform) implies `SourcePair.survival S 1 x y ≤ 1 - γ`.
   - More generally, lower-bounding `S.coupling z z x y ≥ γ * ν z` for any normalized
     measure `∑ z, ν z = 1` implies `SourcePair.survival S 1 x y ≤ 1 - γ`.
2. **Grand-representation seed coalescence (`GrandRepresentation S κ`)**:
   - For any `G : GrandRepresentation S κ`, the one-step diagonal coalescence mass
     `∑ a, S.coupling a a x y` equals the total probability of seeds `r : Fin κ` that
     collide `x` and `y` (`G.image r x = G.image r y`), and `SourcePair.survival S 1 x y`
     equals the total probability of seeds that keep `G.image r x ≠ G.image r y`.
   - Any coalescing seed subset `R : Finset (Fin κ)` (`∀ r ∈ R, G.image r x = G.image r y`)
     with mass `∑ r ∈ R, G.probability r ≥ γ` certifies both `CompletelyPositive (weightedMap S π)`
     (automatically via `grand_channel_endpoint`) and quantitative `(1 / 2)^K` mixing
     in `quantitativeMixingSteps N_ε B_c K` steps.
3. **Multi-step (`r`-step) coalescence increments & telescoping ergodic bridge**:
   - Defines `stepCoalescenceIncrement S t x y := survival S t x y - survival S (t + 1) x y ≥ 0`.
   - Telescopes `1 - SourcePair.survival S r x y = ∑ t ∈ Finset.range r, stepCoalescenceIncrement S t x y`
     for all `x ≠ y`, so cumulative `r`-step coalescence `≥ γ` (or a single active step
     `t₀ < r` with increment `≥ γ`) yields `multiStepQuantitativeMixingSteps r N_ε B_c K`
     arbitrary-density mixing.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Classical Doeblin measure & target-state minorization -/

/-- A single target state `z₀` with `γ ≤ S.coupling z₀ z₀ x y` lower-bounds the full
one-step diagonal coalescence mass `∑ a, S.coupling a a x y`. -/
theorem coalescence_mass_ge_of_target_state (S : CouplingSource Ω)
    {γ : ℝ} {x y : Ω} (z₀ : Ω) (hz₀ : γ ≤ S.coupling z₀ z₀ x y) :
    γ ≤ ∑ a : Ω, S.coupling a a x y :=
  hz₀.trans (Finset.single_le_sum (fun a _ => S.nonneg a a x y) (Finset.mem_univ z₀))

/-- Pair-dependent target-state minorization: if every distinct pair `(x, y)` has some
target state `z₀` with `γ ≤ S.coupling z₀ z₀ x y`, then `SourcePair.survival S 1 x y ≤ 1 - γ`. -/
theorem survival_one_le_of_exists_target_state_minorization (S : CouplingSource Ω)
    {γ : ℝ} (htarget : ∀ x y : Ω, x ≠ y → ∃ z₀ : Ω, γ ≤ S.coupling z₀ z₀ x y)
    (x y : Ω) (hxy : x ≠ y) :
    SourcePair.survival S 1 x y ≤ 1 - γ := by
  apply survival_one_le_one_sub_of_coalescence_lower_bound S _ x y hxy
  intro u v huv
  obtain ⟨z₀, hz₀⟩ := htarget u v huv
  exact coalescence_mass_ge_of_target_state S z₀ hz₀

/-- Uniform target-state minorization: if a fixed state `z₀ : Ω` satisfies
`γ ≤ S.coupling z₀ z₀ x y` for all `x ≠ y`, then `SourcePair.survival S 1 x y ≤ 1 - γ`. -/
theorem survival_one_le_of_target_state_minorization (S : CouplingSource Ω)
    {γ : ℝ} (z₀ : Ω) (htarget : ∀ x y : Ω, x ≠ y → γ ≤ S.coupling z₀ z₀ x y)
    (x y : Ω) (hxy : x ≠ y) :
    SourcePair.survival S 1 x y ≤ 1 - γ :=
  survival_one_le_of_exists_target_state_minorization S
    (fun u v huv => ⟨z₀, htarget u v huv⟩) x y hxy

/-- Classical Doeblin minorization by a normalized measure `ν` (`∑ z, ν z = 1`):
if `γ * ν z ≤ S.coupling z z x y` for all `z` and `x ≠ y`, then
`SourcePair.survival S 1 x y ≤ 1 - γ`. -/
theorem survival_one_le_of_doeblin_measure (S : CouplingSource Ω)
    (ν : Ω → ℝ) (hν_sum : ∑ z : Ω, ν z = 1) {γ : ℝ}
    (hminor : ∀ z x y : Ω, x ≠ y → γ * ν z ≤ S.coupling z z x y)
    (x y : Ω) (hxy : x ≠ y) :
    SourcePair.survival S 1 x y ≤ 1 - γ := by
  apply survival_one_le_one_sub_of_coalescence_lower_bound S _ x y hxy
  intro u v huv
  calc
    γ = ∑ z : Ω, γ * ν z := by
      rw [← Finset.mul_sum, hν_sum, mul_one]
    _ ≤ ∑ z : Ω, S.coupling z z u v :=
      Finset.sum_le_sum (fun z _ => hminor z u v huv)

/-! ## 2. Grand-representation seed coalescence (`GrandRepresentation S κ`) -/

/-- For any grand representation `G : GrandRepresentation S κ`, the one-step diagonal
coalescence mass `∑ a, S.coupling a a x y` equals the total probability of seeds `r`
that map `x` and `y` to the same output (`G.image r x = G.image r y`). -/
theorem GrandRepresentation.coalescence_mass_eq {S : CouplingSource Ω} {κ : ℕ}
    (G : GrandRepresentation S κ) (x y : Ω) :
    ∑ a : Ω, S.coupling a a x y =
      ∑ r : Fin κ, if G.image r x = G.image r y then G.probability r else 0 := by
  simp_rw [G.coupling_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hxy : G.image r x = G.image r y
  · have hiff (a : Ω) : (G.image r x = a ∧ G.image r y = a) ↔ G.image r x = a := by
      rw [← hxy, and_self]
    simp only [hiff, Finset.sum_ite_eq, Finset.mem_univ, if_true, if_pos hxy]
  · have hfalse (a : Ω) : ¬(G.image r x = a ∧ G.image r y = a) := by
      rintro ⟨h1, h2⟩
      exact hxy (h1.trans h2.symm)
    simp only [hfalse, if_false, Finset.sum_const_zero, if_neg hxy]

/-- Exact one-step pair survival of a grand coupling in terms of coalescing seeds. -/
theorem GrandRepresentation.survival_one_eq {S : CouplingSource Ω} {κ : ℕ}
    (G : GrandRepresentation S κ) (x y : Ω) :
    SourcePair.survival S 1 x y =
      1 - ∑ r : Fin κ, if G.image r x = G.image r y then G.probability r else 0 := by
  rw [survival_one_eq_one_sub_coalescence_mass, G.coalescence_mass_eq]

/-- Exact one-step pair survival of a grand coupling as the total probability of
non-coalescing seeds (`G.image r x ≠ G.image r y`). -/
theorem GrandRepresentation.survival_one_eq_sum_ne {S : CouplingSource Ω} {κ : ℕ}
    (G : GrandRepresentation S κ) (x y : Ω) :
    SourcePair.survival S 1 x y =
      ∑ r : Fin κ, if G.image r x = G.image r y then 0 else G.probability r := by
  rw [G.survival_one_eq, ← G.normalized, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> ring

/-- Any finite subset of coalescing seeds `R : Finset (Fin κ)` (`∀ r ∈ R, G.image r x = G.image r y`)
with total seed probability `≥ γ` lower-bounds the one-step coalescence mass by `γ`. -/
theorem GrandRepresentation.coalescence_mass_ge_of_seed_finset
    {S : CouplingSource Ω} {κ : ℕ} (G : GrandRepresentation S κ)
    {x y : Ω} (R : Finset (Fin κ))
    (hcoal : ∀ r ∈ R, G.image r x = G.image r y)
    {γ : ℝ} (hγ : γ ≤ ∑ r ∈ R, G.probability r) :
    γ ≤ ∑ a : Ω, S.coupling a a x y := by
  rw [G.coalescence_mass_eq]
  calc
    γ ≤ ∑ r ∈ R, G.probability r := hγ
    _ = ∑ r ∈ R, if G.image r x = G.image r y then G.probability r else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [if_pos (hcoal r hr)]
    _ ≤ ∑ r : Fin κ, if G.image r x = G.image r y then G.probability r else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
      intro r _ _
      split_ifs
      · exact G.nonneg r
      · exact le_refl 0

/-- Any finite subset of coalescing seeds `R : Finset (Fin κ)` with total seed
probability `≥ γ` bounds one-step pair survival by `1 - γ`. -/
theorem GrandRepresentation.survival_one_le_of_seed_finset
    {S : CouplingSource Ω} {κ : ℕ} (G : GrandRepresentation S κ)
    {x y : Ω} (R : Finset (Fin κ))
    (hcoal : ∀ r ∈ R, G.image r x = G.image r y)
    {γ : ℝ} (hγ : γ ≤ ∑ r ∈ R, G.probability r) :
    SourcePair.survival S 1 x y ≤ 1 - γ := by
  rw [survival_one_eq_one_sub_coalescence_mass]
  linarith [G.coalescence_mass_ge_of_seed_finset R hcoal hγ]

/-- A single coalescing seed `r₀` with `G.image r₀ x = G.image r₀ y` and
`γ ≤ G.probability r₀` bounds one-step pair survival by `1 - γ`. -/
theorem GrandRepresentation.survival_one_le_of_exists_coalescing_seed
    {S : CouplingSource Ω} {κ : ℕ} (G : GrandRepresentation S κ)
    {x y : Ω} {γ : ℝ}
    (hseed : ∃ r₀ : Fin κ, G.image r₀ x = G.image r₀ y ∧ γ ≤ G.probability r₀) :
    SourcePair.survival S 1 x y ≤ 1 - γ := by
  rcases hseed with ⟨r₀, hr₀_eq, hr₀_le⟩
  exact G.survival_one_le_of_seed_finset {r₀}
    (fun r hr => by simpa [Finset.mem_singleton.mp hr] using hr₀_eq)
    (by simpa using hr₀_le)

/-- End-to-end quantitative step complexity from a grand representation `G`:
automatically discharges complete positivity via `grand_channel_endpoint` and derives
`(1 / 2)^K` / `(1 / 2)^(K + 1)` arbitrary-density trace-distance convergence from
pair-dependent coalescing seed sets `R` of probability at least `γ`. -/
theorem GrandRepresentation.quantitative_step_complexity_of_seed_finset
    {n κ : ℕ} {S : CouplingSource (Fin n)} (G : GrandRepresentation S κ)
    (π : StationaryLaw S) {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hseeds : ∀ x y : Fin n, x ≠ y →
      ∃ R : Finset (Fin κ),
        (∀ r ∈ R, G.image r x = G.image r y) ∧ γ ≤ ∑ r ∈ R, G.probability r)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (K : ℕ) (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    CompletelyPositive (weightedMap S π) ∧
    Matrix.traceNorm
        (((weightedLift S π)^[quantitativeMixingSteps N_ε B_c K]) A -
          sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm
        (((weightedLift S π)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A -
          sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) := by
  have hCP : CompletelyPositive (weightedMap S π) :=
    (grand_channel_endpoint G π).2.2.1
  have hstep1 : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ := by
    intro x y hxy
    rcases hseeds x y hxy with ⟨R, hcoal, hγ⟩
    exact G.survival_one_le_of_seed_finset R hcoal hγ
  exact ⟨hCP,
    density_trace_distance_at_quantitativeMixingSteps S π hCP
      hγ0 hγ1 hstep1 hN hC0 hCB hmass K A hA htr⟩

/-! ## 3. Multi-step (`r`-step) coalescence increments & ergodic bridge -/

/-- Non-negative one-step survival drop (coalescence increment) between step `t`
and step `t + 1`. -/
noncomputable def stepCoalescenceIncrement (S : CouplingSource Ω) (t : ℕ) (x y : Ω) : ℝ :=
  SourcePair.survival S t x y - SourcePair.survival S (t + 1) x y

/-- Every step coalescence increment is non-negative (`survival` is antitone). -/
theorem stepCoalescenceIncrement_nonneg (S : CouplingSource Ω) (t : ℕ) (x y : Ω) :
    0 ≤ stepCoalescenceIncrement S t x y :=
  sub_nonneg.mpr (survival_add_le S t 1 x y)

/-- At `t = 0`, for any distinct pair `x ≠ y`, the first coalescence increment equals
the one-step diagonal coalescence mass `∑ a, S.coupling a a x y`. -/
theorem stepCoalescenceIncrement_zero_of_ne (S : CouplingSource Ω)
    {x y : Ω} (hxy : x ≠ y) :
    stepCoalescenceIncrement S 0 x y = ∑ a : Ω, S.coupling a a x y := by
  dsimp [stepCoalescenceIncrement]
  have h0 : SourcePair.survival S 0 x y = 1 := by
    simp [SourcePair.survival, hxy]
  rw [h0, survival_one_eq_one_sub_coalescence_mass]
  ring

/-- Telescoping identity for `SourcePair.survival S 0 x y - SourcePair.survival S r x y`
as the sum of `stepCoalescenceIncrement` over `t ∈ Finset.range r`. -/
theorem survival_zero_sub_survival_eq_sum_stepCoalescenceIncrement
    (S : CouplingSource Ω) (r : ℕ) (x y : Ω) :
    SourcePair.survival S 0 x y - SourcePair.survival S r x y =
      ∑ t ∈ Finset.range r, stepCoalescenceIncrement S t x y := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih, stepCoalescenceIncrement]
    ring

/-- For `x ≠ y`, the cumulative `r`-step coalescence probability `1 - survival S r x y`
equals `∑ t ∈ Finset.range r, stepCoalescenceIncrement S t x y`. -/
theorem one_sub_survival_eq_sum_stepCoalescenceIncrement_of_ne
    (S : CouplingSource Ω) (r : ℕ) {x y : Ω} (hxy : x ≠ y) :
    1 - SourcePair.survival S r x y =
      ∑ t ∈ Finset.range r, stepCoalescenceIncrement S t x y := by
  have h0 : SourcePair.survival S 0 x y = 1 := by
    simp [SourcePair.survival, hxy]
  rw [← h0, survival_zero_sub_survival_eq_sum_stepCoalescenceIncrement]

/-- Lower-bounding cumulative `r`-step coalescence increments by `γ` yields the
`r`-step Doeblin survival bound `SourcePair.survival S r x y ≤ 1 - γ`. -/
theorem survival_le_one_sub_of_sum_stepCoalescenceIncrement_ge
    (S : CouplingSource Ω) (r : ℕ) {γ : ℝ} {x y : Ω} (hxy : x ≠ y)
    (hsum : γ ≤ ∑ t ∈ Finset.range r, stepCoalescenceIncrement S t x y) :
    SourcePair.survival S r x y ≤ 1 - γ := by
  have heq := one_sub_survival_eq_sum_stepCoalescenceIncrement_of_ne S r hxy
  linarith

/-- If at least one step `t₀ < r` achieves coalescence increment `≥ γ`, then
`r`-step survival is at most `1 - γ`. -/
theorem survival_le_one_sub_of_exists_stepCoalescenceIncrement_ge
    (S : CouplingSource Ω) (r : ℕ) {γ : ℝ} {x y : Ω} (hxy : x ≠ y)
    (hex : ∃ t₀ ∈ Finset.range r, γ ≤ stepCoalescenceIncrement S t₀ x y) :
    SourcePair.survival S r x y ≤ 1 - γ := by
  rcases hex with ⟨t₀, ht₀, hle⟩
  apply survival_le_one_sub_of_sum_stepCoalescenceIncrement_ge S r hxy
  exact hle.trans
    (Finset.single_le_sum (fun t _ => stepCoalescenceIncrement_nonneg S t x y) ht₀)

/-- Multi-step quantitative mixing from cumulative `r`-step coalescence increments:
whenever `∑ t ∈ Finset.range r, stepCoalescenceIncrement S t x y ≥ γ` for all `x ≠ y`,
`multiStepQuantitativeMixingSteps r N_ε B_c K` steps drive every initial density `A`
within half trace distance `(1 / 2)^K` of `sourceTarget π`. -/
theorem multiStep_quantitative_mixing_of_cumulative_coalescence {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    {r : ℕ} {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hcum : ∀ x y : Fin n, x ≠ y →
      γ ≤ ∑ t ∈ Finset.range r, stepCoalescenceIncrement S t x y)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (K : ℕ) (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm
        (((weightedLift S π)^[multiStepQuantitativeMixingSteps r N_ε B_c K]) A -
          sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm
        (((weightedLift S π)^[multiStepQuantitativeMixingSteps r N_ε B_c (K + 1)]) A -
          sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) :=
  density_trace_distance_at_multiStepQuantitativeMixingSteps S π hCP hγ0 hγ1
    (fun x y hxy =>
      survival_le_one_sub_of_sum_stepCoalescenceIncrement_ge S r hxy (hcum x y hxy))
    hN hC0 hCB hmass K A hA htr

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralUniformMinorizationAndErgodicBridge

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (coalescence_mass_ge_of_target_state
   survival_one_le_of_exists_target_state_minorization
   survival_one_le_of_target_state_minorization
   survival_one_le_of_doeblin_measure
   GrandRepresentation.coalescence_mass_eq
   GrandRepresentation.survival_one_eq
   GrandRepresentation.survival_one_eq_sum_ne
   GrandRepresentation.coalescence_mass_ge_of_seed_finset
   GrandRepresentation.survival_one_le_of_seed_finset
   GrandRepresentation.survival_one_le_of_exists_coalescing_seed
   GrandRepresentation.quantitative_step_complexity_of_seed_finset
   stepCoalescenceIncrement
   stepCoalescenceIncrement_nonneg
   stepCoalescenceIncrement_zero_of_ne
   survival_zero_sub_survival_eq_sum_stepCoalescenceIncrement
   one_sub_survival_eq_sum_stepCoalescenceIncrement_of_ne
   survival_le_one_sub_of_sum_stepCoalescenceIncrement_ge
   survival_le_one_sub_of_exists_stepCoalescenceIncrement_ge
   multiStep_quantitative_mixing_of_cumulative_coalescence)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralUniformMinorizationAndErgodicBridge

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (coalescence_mass_ge_of_target_state
   survival_one_le_of_exists_target_state_minorization
   survival_one_le_of_target_state_minorization
   survival_one_le_of_doeblin_measure
   GrandRepresentation.coalescence_mass_eq
   GrandRepresentation.survival_one_eq
   GrandRepresentation.survival_one_eq_sum_ne
   GrandRepresentation.coalescence_mass_ge_of_seed_finset
   GrandRepresentation.survival_one_le_of_seed_finset
   GrandRepresentation.survival_one_le_of_exists_coalescing_seed
   GrandRepresentation.quantitative_step_complexity_of_seed_finset
   stepCoalescenceIncrement
   stepCoalescenceIncrement_nonneg
   stepCoalescenceIncrement_zero_of_ne
   survival_zero_sub_survival_eq_sum_stepCoalescenceIncrement
   one_sub_survival_eq_sum_stepCoalescenceIncrement_of_ne
   survival_le_one_sub_of_sum_stepCoalescenceIncrement_ge
   survival_le_one_sub_of_exists_stepCoalescenceIncrement_ge
   multiStep_quantitative_mixing_of_cumulative_coalescence)

end QuantumAlgorithmResearch.CouplingCPCharacterization
