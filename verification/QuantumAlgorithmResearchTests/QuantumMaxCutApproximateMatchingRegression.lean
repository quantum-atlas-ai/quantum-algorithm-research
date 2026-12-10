import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualApproximateMatching
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open EndToEndQuantumApproximation IndependentMatchingBridge GeneralGraphStateRounding
open BipartiteBirkhoffAndRoundingPerturbation ConservativeMatchingRounding
open ApproximateMatchingRounding ActualApproximateMatching
open ActualGaussianProjection ActualProjectionIntervals RationalGramFactor

-- Literal ratio-to-true-gain comparison: no exact integer optimizer, no
-- chosen optimum, and no desired gain or energy inequality as a premise.
example {E : Type*} [Fintype E] (t : E → ℝ) (lower upper : E → ℚ)
    (omega : ℚ) (xi G : ℝ) (k : ℕ)
    (hω : 0 < omega) (hG : 0 ≤ G) (hgain : ∀ e, cardPositiveGain (t e) ≤ G)
    (hlo : ∀ e, (lower e : ℝ) ≤ t e) (hhi : ∀ e, t e ≤ (upper e : ℝ))
    (hwidth : ∀ e, (upper e : ℝ) - (lower e : ℝ) ≤ xi)
    (M S : Finset E)
    (hcompare : k * (∑ e ∈ M, conservativeGainWeight (upper e) omega) ≤
      (k + 1) * (∑ e ∈ S, conservativeGainWeight (upper e) omega)) :
    (∑ e ∈ M, cardPositiveGain (t e)) -
      (M.card : ℝ) * ((56 / 625 : ℝ) * xi + (omega : ℝ)) -
      G * Fintype.card E / ((k : ℝ) + 1) ≤ ∑ e ∈ S, cardPositiveGain (t e) :=
  gain_sum_le_of_integer_ratio t lower upper omega xi G k hω hG hgain hlo hhi hwidth M S hcompare

-- Unit directions derive the gain cap; the generic physical consumer does
-- not receive a bounded-gain certificate or a Hamiltonian comparison.
example {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (vBloch : V → Fin 3 → ℝ) (hv : ∀ v, ∑ i : Fin 3, (vBloch v i) ^ 2 = 1)
    (lower upper : E → ℚ) (omega : ℚ) (xi : ℝ) (k : ℕ) (hω : 0 < omega)
    (hlo : ∀ e, (lower e : ℝ) ≤ blochInner (vBloch (src e)) (vBloch (dst e)))
    (hhi : ∀ e, blochInner (vBloch (src e)) (vBloch (dst e)) ≤ (upper e : ℝ))
    (hwidth : ∀ e, (upper e : ℝ) - (lower e : ℝ) ≤ xi)
    (jSolver : GraphMatchingIndex src dst)
    (hcompare : ∀ j : GraphMatchingIndex src dst,
      k * (∑ e ∈ j.val, conservativeGainWeight (upper e) omega) ≤
        (k + 1) * (∑ e ∈ jSolver.val, conservativeGainWeight (upper e) omega))
    (hxi : 0 ≤ xi) :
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
        (399 / 2500 : ℝ) / ((k : ℝ) + 1)) * Fintype.card E :=
  ratioMatching_hybrid_energy_bound src dst hne hsimple vBloch hv lower upper omega xi k
    hω hlo hhi hwidth jSolver hcompare hxi

-- Full executed projection consumer. The actual factor, interval generation
-- and accepted fallback supply unit directions and enclosures. Only the
-- integer ratio remains external; singlet selection is still a specification.
example {n : ℕ} (Cq : Matrix (Fin n) (Fin n) ℚ) (beta kappa : ℚ) (L k : ℕ)
    (hn : 2 ≤ n) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
    (hkappa : 0 < kappa) (hkappa1 : kappa ≤ 1)
    (hC : (Cq.map (algebraMap ℚ ℝ)).PosSemidef) (hdiag : ∀ v, Cq v v = 1)
    (hfloor : (Cq.map (algebraMap ℚ ℝ) - (beta : ℝ) • 1).PosSemidef)
    (hL : 4 * (n : ℝ) ^ 2 / ((beta : ℝ) * (kappa : ℝ)) ≤ (L : ℝ))
    (hk : (n : ℝ) / (2 : ℝ) ^ k ≤ (kappa : ℝ) / (4 * (n : ℝ)))
    (T rho xi : ℚ) (hT : 0 < T) (hrho : 0 < rho) (hxi : 0 < xi)
    (N K : ℕ) (hN : 0 < N) (b : ℕ) (bits : Reg (3 * n * b)) (s : ℕ)
    (hprecision : projectionRange n T / (2 : ℚ) ^ s ≤ xi * rho / 8)
    (hfallback : fallbackNeeded T N K hN b (rationalFactor Cq L k) bits rho = false)
    {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (omega : ℚ) (ell : ℕ) (homega : 0 < omega) (jSolver : GraphMatchingIndex src dst)
    (hcompare : ∀ j : GraphMatchingIndex src dst,
      ell * (∑ e ∈ j.val, conservativeGainWeight
        (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2 omega) ≤
      (ell + 1) * (∑ e ∈ jSolver.val, conservativeGainWeight
        (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2 omega)) :
    let vBloch := projectedBloch T N K hN b (rationalFactor Cq L k) bits
    let cand := graphMatchingCandidate src dst
    let j₀ := emptyGraphMatchingIndex src dst
    let jExact := selectMaxBlochMatchingIndex (fun _ : E => 1) src dst cand j₀ vBloch
    let jSing := selectMaxSingletIndex (fun _ : E => 1) src dst cand j₀
    let upper := fun e =>
      (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2
    let jSelected := positiveIntegerMatching src dst upper omega jSolver
    let rhoExact := globalHybridDensity vBloch (cand jExact) (cand jSing)
    let rhoSelected := globalHybridDensity vBloch (cand jSelected) (cand jSing)
    (rhoExact.PosSemidef ∧ Matrix.trace rhoExact = 1) ∧
      (rhoSelected.PosSemidef ∧ Matrix.trace rhoSelected = 1) ∧
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * rhoExact)).re -
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * rhoSelected)).re ≤
      (22 / 25 : ℝ) * (((56 / 625 : ℝ) * (xi : ℝ) + (omega : ℝ)) +
        (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) * Fintype.card E :=
  rationalFactor_ratioMatching_hybrid_energy_bound Cq beta kappa L k hn hbeta hbeta1
    hkappa hkappa1 hC hdiag hfloor hL hk T rho xi hT hrho hxi N K hN b bits s
    hprecision hfallback src dst hne hsimple omega ell homega jSolver hcompare

-- Actual rational integer weights can satisfy a ratio and fail exact
-- optimality: the explicit-loss consumer must not silently recover hopt.
example :
    let upper : Fin 3 → ℚ := ![-1 / 2, -1, -1 / 2]
    let competitor : Finset (Fin 3) := {0, 2}
    let selected : Finset (Fin 3) := {1}
    (∑ e ∈ competitor, conservativeGainWeight (upper e) (1 / 100)) ≤
      2 * (∑ e ∈ selected, conservativeGainWeight (upper e) (1 / 100)) ∧
    ¬ (∑ e ∈ competitor, conservativeGainWeight (upper e) (1 / 100)) ≤
      ∑ e ∈ selected, conservativeGainWeight (upper e) (1 / 100) := by
  decide +kernel

example : cardPositiveGain (-1) = (399 / 2500 : ℝ) := by
  norm_num [cardPositiveGain, cardExcessGain]

example (beta : ℝ) (k : ℕ) (hbeta : 0 < beta)
    (hprecision : 1 ≤ beta * ((k : ℝ) + 1)) :
    2 * (22 / 25 : ℝ) * ((56 / 625 : ℝ) * (beta / 100) + beta / 100 +
      (399 / 2500 : ℝ) / ((k : ℝ) + 1)) < beta :=
  paper_matching_loss_lt beta k hbeta hprecision

-- Original fixed beta and exchange parameter satisfy the paid analytic
-- loss allowance; this is not a runtime claim at this enormous parameter.
example :
    2 * (22 / 25 : ℝ) * ((56 / 625 : ℝ) * ((1 / 10000000) / 100) +
      (1 / 10000000) / 100 + (399 / 2500 : ℝ) / ((10000000 : ℝ) + 1)) <
        (1 / 10000000 : ℝ) := by
  exact paper_matching_loss_lt _ 10000000 (by norm_num) (by norm_num)


example (beta : ℝ) (hbeta : 0 < beta) :
    2 * (22 / 25 : ℝ) * ((56 / 625 : ℝ) * (beta / 100) + beta / 100 +
      (399 / 2500 : ℝ) / ((⌈1 / beta⌉₊ : ℝ) + 1)) < beta :=
  paper_matching_loss_lt_ceil beta hbeta
