import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GeneralGraphStateRounding
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.BipartiteBirkhoffAndRoundingPerturbation
import Mathlib.Data.Rat.Floor
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

/-!
# Conservative rational weights and physical matching rounding

The rational upper endpoint of a certified Bloch-inner-product interval gives
the computable natural weight `floor (max ((175 - 224 * upper) / 2500) 0 / omega)`.
An external integer matching solver supplies only optimality of the sum of
these natural weights. Filtering its output to strictly positive weights
preserves that objective, and every retained edge is proved to enter the
entangled branch of the existing physical pair filter.

The resulting actual `globalUPMDensity` loses at most the comparison
matching's cardinality times `56 / 625 * xi + omega`. The hybrid loss is at
most `22 / 25` times the number of graph edges times the same error.
This module concerns unweighted simple graphs, as does the rational
matching diagnostic. It neither implements blossom nor proves its runtime,
and it assumes the certified interval enclosure produced by the arithmetic
stage. The complete finite matching family is a specification, not a proposed
enumeration algorithm.
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open EndToEndQuantumApproximation IndependentMatchingBridge GeneralGraphStateRounding
open BipartiteBirkhoffAndRoundingPerturbation

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConservativeMatchingRounding

/-- The exact rational arithmetic weight used by the conservative matcher.
No real-number floor or numerical comparison is needed to compute it. -/
def conservativeGainWeight (upper omega : ℚ) : ℕ :=
  ⌊max ((175 - 224 * upper) / 2500) 0 / omega⌋₊

/-- The computable rational weight has exactly the intended real gain semantics. -/
theorem conservativeGainWeight_eq_realFloor (upper omega : ℚ) :
    conservativeGainWeight upper omega =
      ⌊cardPositiveGain (upper : ℝ) / (omega : ℝ)⌋₊ := by
  have hcast : ((max ((175 - 224 * upper) / 2500) 0 / omega : ℚ) : ℝ) =
      cardPositiveGain (upper : ℝ) / (omega : ℝ) := by
    push_cast
    unfold cardPositiveGain cardExcessGain
    congr 2
    ring
  rw [← hcast, ← Int.floor_toNat, Rat.floor_cast, Int.floor_toNat]
  rfl

/-- A certified interval and downward integer rounding give a one-sided gain
approximation. The upper error is valid even when the gain changes sign. -/
theorem conservativeGainWeight_bounds
    (t : ℝ) (lower upper omega : ℚ) (xi : ℝ)
    (hω : 0 < omega) (hlo : (lower : ℝ) ≤ t) (hhi : t ≤ (upper : ℝ))
    (hwidth : (upper : ℝ) - (lower : ℝ) ≤ xi) :
    (omega : ℝ) * conservativeGainWeight upper omega ≤ cardPositiveGain t ∧
      cardPositiveGain t ≤ (omega : ℝ) * conservativeGainWeight upper omega +
        ((56 / 625 : ℝ) * xi + (omega : ℝ)) := by
  have hωr : (0 : ℝ) < (omega : ℝ) := by exact_mod_cast hω
  have hgain : cardPositiveGain (upper : ℝ) ≤ cardPositiveGain t := by
    unfold cardPositiveGain
    apply max_le_max_right
    unfold cardExcessGain
    linarith
  have hnonneg : 0 ≤ cardPositiveGain (upper : ℝ) := le_max_right _ _
  have hfloor := Nat.floor_le (div_nonneg hnonneg hωr.le)
  have hceil := Nat.lt_floor_add_one (cardPositiveGain (upper : ℝ) / (omega : ℝ))
  rw [← conservativeGainWeight_eq_realFloor upper omega] at hfloor hceil
  have hdown : (omega : ℝ) * conservativeGainWeight upper omega ≤
      cardPositiveGain (upper : ℝ) := by
    have h := (le_div_iff₀ hωr).mp hfloor
    nlinarith
  have hup : cardPositiveGain (upper : ℝ) <
      (omega : ℝ) * conservativeGainWeight upper omega + (omega : ℝ) := by
    have h := (div_lt_iff₀ hωr).mp hceil
    nlinarith
  have hlip :=
    ((blochCardFunctions_lipschitz_and_foldrMaxIndex_perturbation (J := Unit)).1
      t (upper : ℝ)).2.2
  rw [abs_of_nonpos (sub_nonpos.mpr hhi)] at hlip
  have hd := (le_abs_self (cardPositiveGain t - cardPositiveGain (upper : ℝ))).trans hlip
  exact ⟨hdown.trans hgain, by linarith⟩

/-- Positive integer weight implies strictly positive true excess, so the
actual two-qubit filter will retain the matched entangled state. -/
theorem conservativeGainWeight_pos_excess
    (t : ℝ) (upper omega : ℚ) (hω : 0 < omega)
    (hhi : t ≤ (upper : ℝ)) (ha : 0 < conservativeGainWeight upper omega) :
    0 < cardExcessGain t := by
  have hωr : (0 : ℝ) < (omega : ℝ) := by exact_mod_cast hω
  have har : (0 : ℝ) < conservativeGainWeight upper omega := by exact_mod_cast ha
  have hdown := (conservativeGainWeight_bounds (upper : ℝ) upper upper omega 0 hω
    le_rfl le_rfl (by simp)).1
  have hmono : cardPositiveGain (upper : ℝ) ≤ cardPositiveGain t := by
    unfold cardPositiveGain
    apply max_le_max_right
    unfold cardExcessGain
    linarith
  have hp : 0 < cardPositiveGain t := ((mul_pos hωr har).trans_le hdown).trans_le hmono
  exact (lt_max_iff.mp hp).resolve_right (lt_irrefl 0)

/-- Integer objective comparison suffices for the true gain comparison.
The loss counts the competitor's edges, not all edges in both matchings. -/
theorem gain_sum_le_of_integer_comparison
    {E : Type*} (t : E → ℝ) (lower upper : E → ℚ) (omega : ℚ) (xi : ℝ)
    (hω : 0 < omega) (hlo : ∀ e, (lower e : ℝ) ≤ t e)
    (hhi : ∀ e, t e ≤ (upper e : ℝ))
    (hwidth : ∀ e, (upper e : ℝ) - (lower e : ℝ) ≤ xi)
    (M S : Finset E)
    (hopt : (∑ e ∈ M, conservativeGainWeight (upper e) omega) ≤
      ∑ e ∈ S, conservativeGainWeight (upper e) omega) :
    (∑ e ∈ M, cardPositiveGain (t e)) -
        (M.card : ℝ) * ((56 / 625 : ℝ) * xi + (omega : ℝ)) ≤
      ∑ e ∈ S, cardPositiveGain (t e) := by
  have hωr : (0 : ℝ) ≤ (omega : ℝ) := by exact_mod_cast hω.le
  have hbound := fun e => conservativeGainWeight_bounds
    (t e) (lower e) (upper e) omega xi hω (hlo e) (hhi e) (hwidth e)
  have hM : (∑ e ∈ M, cardPositiveGain (t e)) ≤
      (omega : ℝ) * (∑ e ∈ M, conservativeGainWeight (upper e) omega : ℕ) +
        (M.card : ℝ) * ((56 / 625 : ℝ) * xi + (omega : ℝ)) := by
    calc
      _ ≤ ∑ e ∈ M, ((omega : ℝ) * conservativeGainWeight (upper e) omega +
          ((56 / 625 : ℝ) * xi + (omega : ℝ))) :=
        Finset.sum_le_sum fun e _ => (hbound e).2
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]; ring
  have hS : (omega : ℝ) * (∑ e ∈ S, conservativeGainWeight (upper e) omega : ℕ) ≤
      ∑ e ∈ S, cardPositiveGain (t e) := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => (hbound e).1
  have hoptR : ((∑ e ∈ M, conservativeGainWeight (upper e) omega : ℕ) : ℝ) ≤
      (∑ e ∈ S, conservativeGainWeight (upper e) omega : ℕ) := by exact_mod_cast hopt
  have hscaled := mul_le_mul_of_nonneg_left hoptR hωr
  linarith

/-- Drop zero-weight edges from the solver's independent edge set. Independence
is inherited, so this is already an index for the existing physical candidates. -/
def positiveIntegerMatching {E V : Type*} [DecidableEq E]
    (src dst : E → V) (upper : E → ℚ) (omega : ℚ)
    (j : GraphMatchingIndex src dst) : GraphMatchingIndex src dst :=
  ⟨j.val.filter (fun e => 0 < conservativeGainWeight (upper e) omega), by
    intro e he f hf hef
    exact j.property e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hef⟩

/-- Positive-weight filtering does not change the exact natural-number objective. -/
theorem positiveIntegerMatching_weight
    {E V : Type*} [DecidableEq E] (src dst : E → V)
    (upper : E → ℚ) (omega : ℚ) (j : GraphMatchingIndex src dst) :
    (∑ e ∈ (positiveIntegerMatching src dst upper omega j).val,
      conservativeGainWeight (upper e) omega) =
        ∑ e ∈ j.val, conservativeGainWeight (upper e) omega := by
  simp only [positiveIntegerMatching, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs with he
  · rfl
  · exact (Nat.eq_zero_of_not_pos he).symm

/-- A solver may receive only the strictly positive-weight subgraph, exactly
as in the rational matching diagnostic. Its integer optimum still dominates
all graph matchings, because deleting zero-weight edges preserves the score. -/
theorem integer_optimal_of_positive_edges_optimal
    {E V : Type*} [DecidableEq E] (src dst : E → V)
    (upper : E → ℚ) (omega : ℚ) (jSolver : GraphMatchingIndex src dst)
    (hopt : ∀ j : GraphMatchingIndex src dst,
      (∀ e ∈ j.val, 0 < conservativeGainWeight (upper e) omega) →
        (∑ e ∈ j.val, conservativeGainWeight (upper e) omega) ≤
          ∑ e ∈ jSolver.val, conservativeGainWeight (upper e) omega) :
    ∀ j : GraphMatchingIndex src dst,
      (∑ e ∈ j.val, conservativeGainWeight (upper e) omega) ≤
        ∑ e ∈ jSolver.val, conservativeGainWeight (upper e) omega := by
  intro j
  have h := hopt (positiveIntegerMatching src dst upper omega j)
    (fun _ he => (Finset.mem_filter.mp he).2)
  rwa [positiveIntegerMatching_weight] at h

private theorem unweighted_blochWeight_graphCandidate
    {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (src dst : E → V)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (vBloch : V → Fin 3 → ℝ) (j : GraphMatchingIndex src dst) :
    blochUPMMatchingWeight (fun _ : E => 1) src dst vBloch
      (graphMatchingCandidate src dst j) =
        ∑ e ∈ j.val, cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e))) := by
  unfold blochUPMMatchingWeight graphMatchingCandidate
  rw [← edgeSetMatching_weight src dst hsimple
    (fun e => cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e))))]
  apply Finset.sum_congr rfl
  intro e _
  ring

section Graph

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
variable (hsimple : ∀ e f,
  (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
variable (vBloch : V → Fin 3 → ℝ)
variable (hv : ∀ v : V, ∑ k : Fin 3, (vBloch v k) ^ 2 = 1)
variable (lower upper : E → ℚ) (omega : ℚ) (xi : ℝ) (hω : 0 < omega)
variable (hlo : ∀ e, (lower e : ℝ) ≤ blochInner (vBloch (src e)) (vBloch (dst e)))
variable (hhi : ∀ e, blochInner (vBloch (src e)) (vBloch (dst e)) ≤ (upper e : ℝ))
variable (hwidth : ∀ e, (upper e : ℝ) - (lower e : ℝ) ≤ xi)
variable (jSolver : GraphMatchingIndex src dst)
variable (hopt : ∀ j : GraphMatchingIndex src dst,
  (∑ e ∈ j.val, conservativeGainWeight (upper e) omega) ≤
    ∑ e ∈ jSolver.val, conservativeGainWeight (upper e) omega)

include hne hsimple hv hω hhi in
omit [Fintype E] in
/-- Every retained edge has the actual entangled two-qubit reduced state.
Strict positivity is derived from the rational rule, not assumed of the
physical filter or hidden in a desired energy inequality. -/
theorem conservativeMatching_selected_pair (e : E)
    (he : (src e, dst e) ∈ graphMatchingCandidate src dst
      (positiveIntegerMatching src dst upper omega jSolver)) :
    twoQubitReducedState (src e) (dst e)
      (globalUPMDensity vBloch (graphMatchingCandidate src dst
        (positiveIntegerMatching src dst upper omega jSolver))) =
      outerProduct (matchedPairState (vBloch (src e)) (vBloch (dst e))) := by
  have hm := (mem_edgeSetMatching_iff src dst hsimple
    (positiveIntegerMatching src dst upper omega jSolver).val e).mp he
  have ha : 0 < conservativeGainWeight (upper e) omega := (Finset.mem_filter.mp hm).2
  have hp := conservativeGainWeight_pos_excess
    (blochInner (vBloch (src e)) (vBloch (dst e))) (upper e) omega hω (hhi e) ha
  rw [twoQubitReducedState_globalUPMDensity_of_mem vBloch hv _
    (graphMatchingCandidate_isValid src dst hne _) (src e) (dst e) he]
  simp only [filteredPairDensity, if_pos hp.le]

include hsimple hω hlo hhi hwidth hopt in
omit [Fintype V] in
/-- The actual positive-filtered matching is close to every valid graph
matching in true statement gain, with the competitor-cardinality loss. -/
theorem conservativeMatching_blochWeight_bound (j : GraphMatchingIndex src dst) :
    blochUPMMatchingWeight (fun _ : E => 1) src dst vBloch
        (graphMatchingCandidate src dst j) -
      (j.val.card : ℝ) * ((56 / 625 : ℝ) * xi + (omega : ℝ)) ≤
    blochUPMMatchingWeight (fun _ : E => 1) src dst vBloch
      (graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega jSolver)) := by
  rw [unweighted_blochWeight_graphCandidate src dst hsimple,
    unweighted_blochWeight_graphCandidate src dst hsimple]
  apply gain_sum_le_of_integer_comparison
    (fun e => blochInner (vBloch (src e)) (vBloch (dst e))) lower upper omega xi
    hω hlo hhi hwidth
  rw [positiveIntegerMatching_weight]
  exact hopt j

include hne hsimple hv hω hlo hhi hwidth hopt in
/-- Conservative integer matching controls the Hamiltonian energy of the
actual physical UPM density, not merely an abstract matching objective. -/
theorem conservativeMatching_upm_energy_bound :
    let jSelected := positiveIntegerMatching src dst upper omega jSolver
    let rho := globalUPMDensity vBloch (graphMatchingCandidate src dst jSelected)
    rho.PosSemidef ∧ Matrix.trace rho = 1 ∧
      ∀ j : GraphMatchingIndex src dst,
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
          globalUPMDensity vBloch (graphMatchingCandidate src dst j))).re -
          (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * rho)).re ≤
            (j.val.card : ℝ) * ((56 / 625 : ℝ) * xi + (omega : ℝ)) := by
  intro jSelected rho
  refine ⟨globalUPMDensity_posSemidef vBloch hv _,
    globalUPMDensity_trace_one vBloch hv _
      (graphMatchingCandidate_isValid src dst hne _), ?_⟩
  intro j
  have hj := conservativeMatching_blochWeight_bound src dst hsimple vBloch
    lower upper omega xi hω hlo hhi hwidth jSolver hopt j
  have henergy := fun k : GraphMatchingIndex src dst =>
    globalGraphHamiltonian_upm_energy_decomposition (fun _ : E => 1) src dst hne
      vBloch hv (graphMatchingCandidate src dst k)
      (graphMatchingCandidate_isValid src dst hne k)
      (reverse_not_mem_edgeSetMatching src dst hne hsimple k.val)
  change _ - (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
    globalUPMDensity vBloch (graphMatchingCandidate src dst jSelected))).re ≤ _
  rw [henergy j, henergy jSelected]
  change _ + blochUPMMatchingWeight (fun _ : E => 1) src dst vBloch
      (graphMatchingCandidate src dst j) -
    (_ + blochUPMMatchingWeight (fun _ : E => 1) src dst vBloch
      (graphMatchingCandidate src dst jSelected)) ≤ _
  dsimp [jSelected] at *
  linarith

include hne hsimple hv hω hlo hhi hwidth hopt in
/-- The same real Bloch sample and the same exact singlet selector can be
combined with the conservative integer UPM solver. G132 gives physicality
and a true hybrid-energy loss of at most `(22/25) * m * (56/625*xi + omega)`.
The external premise remains only natural-weight matching optimality. -/
theorem conservativeMatching_hybrid_energy_bound (hxi : 0 ≤ xi) :
    let cand := graphMatchingCandidate src dst
    let j₀ := emptyGraphMatchingIndex src dst
    let jExact := selectMaxBlochMatchingIndex (fun _ : E => 1) src dst cand j₀ vBloch
    let jSing := selectMaxSingletIndex (fun _ : E => 1) src dst cand j₀
    let jSelected := positiveIntegerMatching src dst upper omega jSolver
    let rhoExact := globalHybridDensity vBloch (cand jExact) (cand jSing)
    let rhoSelected := globalHybridDensity vBloch (cand jSelected) (cand jSing)
    (rhoExact.PosSemidef ∧ Matrix.trace rhoExact = 1) ∧
      (rhoSelected.PosSemidef ∧ Matrix.trace rhoSelected = 1) ∧
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * rhoExact)).re -
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * rhoSelected)).re ≤
          (22 / 25 : ℝ) * ((56 / 625 : ℝ) * xi + (omega : ℝ)) * Fintype.card E := by
  intro cand j₀ jExact jSing jSelected rhoExact rhoSelected
  have herr : 0 ≤ (56 / 625 : ℝ) * xi + (omega : ℝ) := by
    have hωr : (0 : ℝ) ≤ (omega : ℝ) := by exact_mod_cast hω.le
    positivity
  have happrox : ∀ j : GraphMatchingIndex src dst,
      blochUPMMatchingWeight (fun _ : E => 1) src dst vBloch (cand j) -
        ((56 / 625 : ℝ) * xi + (omega : ℝ)) * (∑ _e : E, (1 : ℝ)) ≤
      blochUPMMatchingWeight (fun _ : E => 1) src dst vBloch (cand jSelected) := by
    intro j
    have hj := conservativeMatching_blochWeight_bound src dst hsimple vBloch
      lower upper omega xi hω hlo hhi hwidth jSolver hopt j
    have hcard : (j.val.card : ℝ) ≤ Fintype.card E := by
      exact_mod_cast Finset.card_le_univ j.val
    have hmul := mul_le_mul_of_nonneg_right hcard herr
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    dsimp [cand, jSelected]
    nlinarith
  have h := globalHybridDensity_blochAndMatching_perturbation_bound
    (fun _ : E => 1) (fun _ => by norm_num) src dst hne cand j₀
    (graphMatchingCandidate_isValid src dst hne)
    (fun j => reverse_not_mem_edgeSetMatching src dst hne hsimple j.val)
    vBloch vBloch hv hv 0 ((56 / 625 : ℝ) * xi + (omega : ℝ))
    (fun _ => by simp) jSelected happrox
  refine ⟨h.2.1, h.2.2.1, ?_⟩
  simpa only [mul_zero, zero_add, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] using h.2.2.2

end Graph

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConservativeMatchingRounding
