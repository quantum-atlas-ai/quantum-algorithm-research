import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConservativeMatchingRounding
set_option backward.isDefEq.respectTransparency false
/-!
# Explicit-loss consumers for approximate integer matchings

The comparison `k * weight(j) ≤ (k+1) * weight(solver)` replaces exact
integer optimality only in these new consumers. Unit Bloch directions imply
a positive gain cap of 399/2500, so the additional loss is at most
`399/(2500*(k+1))` per graph edge. The same positive filter, UPM density,
Hamiltonian and hybrid selector are used as in ConservativeMatchingRounding.

This module does not prove that a local-exchange solver satisfies the ratio
comparison, implement either matching solver, or prove machine costs. The
existing exact-optimality APIs and complete graph-input contract are unchanged.
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open EndToEndQuantumApproximation IndependentMatchingBridge GeneralGraphStateRounding
open BipartiteBirkhoffAndRoundingPerturbation ConservativeMatchingRounding

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ApproximateMatchingRounding

/-- Unit Bloch vectors give the actual gain cap, without an external
bounded-weight certificate. -/
theorem positiveGain_le_of_unit (u v : Fin 3 → ℝ)
    (hu : ∑ i : Fin 3, (u i) ^ 2 = 1) (hv : ∑ i : Fin 3, (v i) ^ 2 = 1) :
    cardPositiveGain (blochInner u v) ≤ (399 / 2500 : ℝ) := by
  have hlo : -1 ≤ blochInner u v := by
    unfold blochInner
    simp only [Fin.sum_univ_three] at hu hv ⊢
    have h : 0 ≤ (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 + (u 2 + v 2) ^ 2 :=
      by positivity
    nlinarith
  unfold cardPositiveGain
  apply max_le
  · unfold cardExcessGain
    linarith
  · norm_num

/-- Scaled integer-objective slack becomes exactly the same true-gain slack.
Only the competitor pays rational interval and downward-rounding error. -/
theorem gain_sum_le_of_scaled_comparison
    {E : Type*} (t : E → ℝ) (lower upper : E → ℚ) (omega : ℚ) (xi slack : ℝ)
    (hω : 0 < omega) (hlo : ∀ e, (lower e : ℝ) ≤ t e)
    (hhi : ∀ e, t e ≤ (upper e : ℝ))
    (hwidth : ∀ e, (upper e : ℝ) - (lower e : ℝ) ≤ xi)
    (M S : Finset E)
    (hcompare : (omega : ℝ) * (∑ e ∈ M, conservativeGainWeight (upper e) omega : ℕ) ≤
      (omega : ℝ) * (∑ e ∈ S, conservativeGainWeight (upper e) omega : ℕ) + slack) :
    (∑ e ∈ M, cardPositiveGain (t e)) -
      (M.card : ℝ) * ((56 / 625 : ℝ) * xi + (omega : ℝ)) - slack ≤
        ∑ e ∈ S, cardPositiveGain (t e) := by
  have hb := fun e => conservativeGainWeight_bounds
    (t e) (lower e) (upper e) omega xi hω (hlo e) (hhi e) (hwidth e)
  have hM : (∑ e ∈ M, cardPositiveGain (t e)) ≤
      (omega : ℝ) * (∑ e ∈ M, conservativeGainWeight (upper e) omega : ℕ) +
        (M.card : ℝ) * ((56 / 625 : ℝ) * xi + (omega : ℝ)) := by
    calc
      _ ≤ ∑ e ∈ M, ((omega : ℝ) * conservativeGainWeight (upper e) omega +
          ((56 / 625 : ℝ) * xi + (omega : ℝ))) :=
        Finset.sum_le_sum fun e _ => (hb e).2
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]; ring
  have hS : (omega : ℝ) * (∑ e ∈ S, conservativeGainWeight (upper e) omega : ℕ) ≤
      ∑ e ∈ S, cardPositiveGain (t e) := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => (hb e).1
  linarith

/-- A natural integer ratio comparison yields a true gain comparison with
explicit bounded-gain loss. No exact optimizer is selected in the proof. -/
theorem gain_sum_le_of_integer_ratio
    {E : Type*} [Fintype E] (t : E → ℝ) (lower upper : E → ℚ)
    (omega : ℚ) (xi G : ℝ) (k : ℕ)
    (hω : 0 < omega) (hG : 0 ≤ G) (hgain : ∀ e, cardPositiveGain (t e) ≤ G)
    (hlo : ∀ e, (lower e : ℝ) ≤ t e) (hhi : ∀ e, t e ≤ (upper e : ℝ))
    (hwidth : ∀ e, (upper e : ℝ) - (lower e : ℝ) ≤ xi)
    (M S : Finset E)
    (hcompare : k * (∑ e ∈ M, conservativeGainWeight (upper e) omega) ≤
      (k + 1) * (∑ e ∈ S, conservativeGainWeight (upper e) omega)) :
    (∑ e ∈ M, cardPositiveGain (t e)) -
      (M.card : ℝ) * ((56 / 625 : ℝ) * xi + (omega : ℝ)) -
      G * Fintype.card E / ((k : ℝ) + 1) ≤ ∑ e ∈ S, cardPositiveGain (t e) := by
  have hωr : (0 : ℝ) < (omega : ℝ) := by exact_mod_cast hω
  have hcap : (omega : ℝ) * (∑ e ∈ M, conservativeGainWeight (upper e) omega : ℕ) ≤
      G * Fintype.card E := by
    have hcard : (M.card : ℝ) ≤ Fintype.card E := by
      exact_mod_cast Finset.card_le_univ M
    calc
      _ ≤ ∑ e ∈ M, cardPositiveGain (t e) := by
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun e _ =>
          (conservativeGainWeight_bounds (t e) (lower e) (upper e) omega xi
            hω (hlo e) (hhi e) (hwidth e)).1
      _ ≤ ∑ _e ∈ M, G := Finset.sum_le_sum fun e _ => hgain e
      _ = (M.card : ℝ) * G := by simp
      _ ≤ G * Fintype.card E := by nlinarith
  have hratio : (k : ℝ) * (∑ e ∈ M, conservativeGainWeight (upper e) omega : ℕ) ≤
      ((k : ℝ) + 1) * (∑ e ∈ S, conservativeGainWeight (upper e) omega : ℕ) :=
    by exact_mod_cast hcompare
  have hscaled := mul_le_mul_of_nonneg_left hratio hωr.le
  have hden : 0 < (k : ℝ) + 1 := by positivity
  apply gain_sum_le_of_scaled_comparison t lower upper omega xi
    (G * Fintype.card E / ((k : ℝ) + 1)) hω hlo hhi hwidth M S
  have hdef :
      (omega : ℝ) * (∑ e ∈ M, conservativeGainWeight (upper e) omega : ℕ) -
        (omega : ℝ) * (∑ e ∈ S, conservativeGainWeight (upper e) omega : ℕ) ≤
      G * Fintype.card E / ((k : ℝ) + 1) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith
  linarith

private theorem blochWeight_eq_sum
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
variable (hv : ∀ v : V, ∑ i : Fin 3, (vBloch v i) ^ 2 = 1)
variable (lower upper : E → ℚ) (omega : ℚ) (xi : ℝ) (k : ℕ) (hω : 0 < omega)
variable (hlo : ∀ e, (lower e : ℝ) ≤ blochInner (vBloch (src e)) (vBloch (dst e)))
variable (hhi : ∀ e, blochInner (vBloch (src e)) (vBloch (dst e)) ≤ (upper e : ℝ))
variable (hwidth : ∀ e, (upper e : ℝ) - (lower e : ℝ) ≤ xi)
variable (jSolver : GraphMatchingIndex src dst)
variable (hcompare : ∀ j : GraphMatchingIndex src dst,
  k * (∑ e ∈ j.val, conservativeGainWeight (upper e) omega) ≤
    (k + 1) * (∑ e ∈ jSolver.val, conservativeGainWeight (upper e) omega))

include hsimple hv hω hlo hhi hwidth hcompare in
omit [Fintype V] in
/-- Same actual positive-filtered matching and true gain as the exact API,
with the additional ratio loss made explicit. -/
theorem ratioMatching_blochWeight_bound (j : GraphMatchingIndex src dst) :
    blochUPMMatchingWeight (fun _ : E => 1) src dst vBloch
        (graphMatchingCandidate src dst j) -
      (j.val.card : ℝ) * ((56 / 625 : ℝ) * xi + (omega : ℝ)) -
      (399 / 2500 : ℝ) * Fintype.card E / ((k : ℝ) + 1) ≤
    blochUPMMatchingWeight (fun _ : E => 1) src dst vBloch
      (graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega jSolver)) := by
  rw [blochWeight_eq_sum src dst hsimple, blochWeight_eq_sum src dst hsimple]
  apply gain_sum_le_of_integer_ratio
    (fun e => blochInner (vBloch (src e)) (vBloch (dst e))) lower upper omega xi
    (399 / 2500) k hω (by norm_num)
    (fun e => positiveGain_le_of_unit _ _ (hv (src e)) (hv (dst e))) hlo hhi hwidth
  rw [positiveIntegerMatching_weight]
  exact hcompare j

include hne hsimple hv hω hlo hhi hwidth hcompare in
/-- Physical UPM Hamiltonian consumer for the ratio comparison, including
positivity and unit trace of the same selected density. -/
theorem ratioMatching_upm_energy_bound :
    let jSelected := positiveIntegerMatching src dst upper omega jSolver
    let rho := globalUPMDensity vBloch (graphMatchingCandidate src dst jSelected)
    rho.PosSemidef ∧ Matrix.trace rho = 1 ∧
      ∀ j : GraphMatchingIndex src dst,
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
          globalUPMDensity vBloch (graphMatchingCandidate src dst j))).re -
          (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * rho)).re ≤
        (j.val.card : ℝ) * ((56 / 625 : ℝ) * xi + (omega : ℝ)) +
          (399 / 2500 : ℝ) * Fintype.card E / ((k : ℝ) + 1) := by
  intro jSelected rho
  refine ⟨globalUPMDensity_posSemidef vBloch hv _,
    globalUPMDensity_trace_one vBloch hv _
      (graphMatchingCandidate_isValid src dst hne _), ?_⟩
  intro j
  have hj := ratioMatching_blochWeight_bound src dst hsimple vBloch hv
    lower upper omega xi k hω hlo hhi hwidth jSolver hcompare j
  have henergy := fun q : GraphMatchingIndex src dst =>
    globalGraphHamiltonian_upm_energy_decomposition (fun _ : E => 1) src dst hne
      vBloch hv (graphMatchingCandidate src dst q)
      (graphMatchingCandidate_isValid src dst hne q)
      (reverse_not_mem_edgeSetMatching src dst hne hsimple q.val)
  change _ - (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
    globalUPMDensity vBloch (graphMatchingCandidate src dst jSelected))).re ≤ _
  rw [henergy j, henergy jSelected]
  change _ + blochUPMMatchingWeight (fun _ : E => 1) src dst vBloch
      (graphMatchingCandidate src dst j) -
    (_ + blochUPMMatchingWeight (fun _ : E => 1) src dst vBloch
      (graphMatchingCandidate src dst jSelected)) ≤ _
  dsimp [jSelected] at *
  linarith

include hne hsimple hv hω hlo hhi hwidth hcompare in
/-- The same hybrid selector and Hamiltonian, with the ratio loss paid only
on its 22/25 UPM branch. The singlet selector is unchanged. -/
theorem ratioMatching_hybrid_energy_bound (hxi : 0 ≤ xi) :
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
      (22 / 25 : ℝ) * (((56 / 625 : ℝ) * xi + (omega : ℝ)) +
        (399 / 2500 : ℝ) / ((k : ℝ) + 1)) * Fintype.card E := by
  intro cand j₀ jExact jSing jSelected rhoExact rhoSelected
  have herr : 0 ≤ (56 / 625 : ℝ) * xi + (omega : ℝ) := by
    have hωr : (0 : ℝ) ≤ (omega : ℝ) := by exact_mod_cast hω.le
    positivity
  have happrox : ∀ j : GraphMatchingIndex src dst,
      blochUPMMatchingWeight (fun _ : E => 1) src dst vBloch (cand j) -
        (((56 / 625 : ℝ) * xi + (omega : ℝ)) +
          (399 / 2500 : ℝ) / ((k : ℝ) + 1)) * (∑ _e : E, (1 : ℝ)) ≤
      blochUPMMatchingWeight (fun _ : E => 1) src dst vBloch (cand jSelected) := by
    intro j
    have hj := ratioMatching_blochWeight_bound src dst hsimple vBloch hv
      lower upper omega xi k hω hlo hhi hwidth jSolver hcompare j
    have hcard : (j.val.card : ℝ) ≤ Fintype.card E := by
      exact_mod_cast Finset.card_le_univ j.val
    have hmul := mul_le_mul_of_nonneg_right hcard herr
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    dsimp [cand, jSelected]
    simp only [div_eq_mul_inv] at hj ⊢
    nlinarith
  have h := globalHybridDensity_blochAndMatching_perturbation_bound
    (fun _ : E => 1) (fun _ => by norm_num) src dst hne cand j₀
    (graphMatchingCandidate_isValid src dst hne)
    (fun j => reverse_not_mem_edgeSetMatching src dst hne hsimple j.val)
    vBloch vBloch hv hv 0 (((56 / 625 : ℝ) * xi + (omega : ℝ)) +
      (399 / 2500 : ℝ) / ((k : ℝ) + 1))
    (fun _ => by simp) jSelected happrox
  refine ⟨h.2.1, h.2.2.1, ?_⟩
  simpa only [mul_zero, zero_add, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] using h.2.2.2

end Graph

/-- Original paper matching-stage allowance, including conservative rounding
and the new ratio loss. The precision requirement remains explicit. -/
theorem paper_matching_loss_lt (beta : ℝ) (k : ℕ) (hbeta : 0 < beta)
    (hprecision : 1 ≤ beta * ((k : ℝ) + 1)) :
    2 * (22 / 25 : ℝ) * ((56 / 625 : ℝ) * (beta / 100) + beta / 100 +
      (399 / 2500 : ℝ) / ((k : ℝ) + 1)) < beta := by
  have hden : 0 < (k : ℝ) + 1 := by positivity
  have hslack : (399 / 2500 : ℝ) / ((k : ℝ) + 1) ≤ (399 / 2500 : ℝ) * beta := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  linarith
/-- The original explicit exchange-parameter choice discharges the analytic
precision premise; no precision certificate is supplied to this corollary. -/
theorem paper_matching_loss_lt_ceil (beta : ℝ) (hbeta : 0 < beta) :
    2 * (22 / 25 : ℝ) * ((56 / 625 : ℝ) * (beta / 100) + beta / 100 +
      (399 / 2500 : ℝ) / ((⌈1 / beta⌉₊ : ℝ) + 1)) < beta := by
  apply paper_matching_loss_lt beta ⌈1 / beta⌉₊ hbeta
  have h := (div_le_iff₀ hbeta).mp (Nat.le_ceil (1 / beta))
  nlinarith

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ApproximateMatchingRounding
