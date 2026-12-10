import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConstructiveMatchingRatio
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualApproximateMatching
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectionMatching
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# Executed projection with the actual bounded-exchange matching

The actual conservative solver now supplies the integer quality comparison
internally. Unit directions and interval enclosures still come from the same
executed rational factor/projection and accepted fallback. These consumers
remove the externally supplied matching and ratio hypotheses from the previous
UPM/hybrid energy bounds. Feasible SDP data, singlet selection, the full fair-bit
and finite-gate loss chain, and actual machine costs remain separate obligations.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConstructiveApproximateMatching
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals RationalGramFactor
open ActualProjectionMatching ApproximateMatchingRounding
open BoundedMatchingSearch ConstructiveMatchingRatio

noncomputable section

section Factor

variable {n : ℕ} (Cq : Matrix (Fin n) (Fin n) ℚ) (beta kappa : ℚ) (L k : ℕ)
variable (hn : 2 ≤ n) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
variable (hkappa : 0 < kappa) (hkappa1 : kappa ≤ 1)
variable (hC : (Cq.map (algebraMap ℚ ℝ)).PosSemidef) (hdiag : ∀ v, Cq v v = 1)
variable (hfloor : (Cq.map (algebraMap ℚ ℝ) - (beta : ℝ) • 1).PosSemidef)
variable (hL : 4 * (n : ℝ) ^ 2 / ((beta : ℝ) * (kappa : ℝ)) ≤ (L : ℝ))
variable (hk : (n : ℝ) / (2 : ℝ) ^ k ≤ (kappa : ℝ) / (4 * (n : ℝ)))
variable (T rho xi : ℚ) (hT : 0 < T) (hrho : 0 < rho) (hxi : 0 < xi)
variable (N K : ℕ) (hN : 0 < N) (b : ℕ) (bits : Reg (3 * n * b)) (s : ℕ)
variable (hprecision : projectionRange n T / (2 : ℚ) ^ s ≤ xi * rho / 8)
variable (hfallback : fallbackNeeded T N K hN b (rationalFactor Cq L k) bits rho = false)

variable {m : ℕ}
variable (src dst : Fin m → Fin n) (hne : ∀ e, src e ≠ dst e)
variable (hsimple : ∀ e f,
  (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
variable (omega : ℚ) (ell : ℕ) (homega : 0 < omega)

include hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk hT hrho hxi
  hprecision hfallback hne hsimple homega in
/-- Executed rational intervals and the actual computed matcher imply the
same physical UPM energy. No matching, ratio, or cover certificate is input. -/
theorem rationalFactor_computedMatching_upm_energy_bound :
    let vBloch := projectedBloch T N K hN b (rationalFactor Cq L k) bits
    let upper := fun e =>
      (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2
    let jSolver := solveConservative src dst upper omega ell
    let jSelected := positiveIntegerMatching src dst upper omega jSolver
    let output := globalUPMDensity vBloch (graphMatchingCandidate src dst jSelected)
    output.PosSemidef ∧ Matrix.trace output = 1 ∧
      ∀ j : GraphMatchingIndex src dst,
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst *
          globalUPMDensity vBloch (graphMatchingCandidate src dst j))).re -
          (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * output)).re ≤
            (j.val.card : ℝ) * ((56 / 625 : ℝ) * (xi : ℝ) + (omega : ℝ)) +
              (399 / 2500 : ℝ) * Fintype.card (Fin m) / ((ell : ℝ) + 1) := by
  have hi (e : Fin m) := rationalFactor_projectionInterval_sound Cq beta kappa L k
    hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk T rho xi hT hrho hxi
    N K hN b bits s hprecision hfallback (src e) (dst e)
  exact ratioMatching_upm_energy_bound src dst hne hsimple
    (projectedBloch T N K hN b (rationalFactor Cq L k) bits)
    (projectedBloch_unit T N K hN b (rationalFactor Cq L k) bits)
    (fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).1)
    (fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2)
    omega (xi : ℝ) ell homega (fun e => (hi e).1) (fun e => (hi e).2.1)
    (fun e => by exact_mod_cast (hi e).2.2) (solveConservative src dst
      (fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2) omega ell)
    (conservative_ratio src dst
      (fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2) omega ell)

include hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk hT hrho hxi
  hprecision hfallback hne hsimple homega in
/-- The computed matcher controls the actual hybrid state with the existing
singlet selector. The exact Bloch selector is only a proof-side reference. -/
theorem rationalFactor_computedMatching_hybrid_energy_bound :
    let vBloch := projectedBloch T N K hN b (rationalFactor Cq L k) bits
    let cand := graphMatchingCandidate src dst
    let j₀ := emptyGraphMatchingIndex src dst
    let jExact := BipartiteBirkhoffAndRoundingPerturbation.selectMaxBlochMatchingIndex
      (fun _ : Fin m => 1) src dst cand j₀ vBloch
    let jSing := EndToEndQuantumApproximation.selectMaxSingletIndex
      (fun _ : Fin m => 1) src dst cand j₀
    let upper := fun e =>
      (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2
    let jSolver := solveConservative src dst upper omega ell
    let jSelected := positiveIntegerMatching src dst upper omega jSolver
    let rhoExact := globalHybridDensity vBloch (cand jExact) (cand jSing)
    let rhoSelected := globalHybridDensity vBloch (cand jSelected) (cand jSing)
    (rhoExact.PosSemidef ∧ Matrix.trace rhoExact = 1) ∧
      (rhoSelected.PosSemidef ∧ Matrix.trace rhoSelected = 1) ∧
      (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * rhoExact)).re -
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * rhoSelected)).re ≤
          (22 / 25 : ℝ) * (((56 / 625 : ℝ) * (xi : ℝ) + (omega : ℝ)) +
            (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) * Fintype.card (Fin m) := by
  have hi (e : Fin m) := rationalFactor_projectionInterval_sound Cq beta kappa L k
    hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk T rho xi hT hrho hxi
    N K hN b bits s hprecision hfallback (src e) (dst e)
  exact ratioMatching_hybrid_energy_bound src dst hne hsimple
    (projectedBloch T N K hN b (rationalFactor Cq L k) bits)
    (projectedBloch_unit T N K hN b (rationalFactor Cq L k) bits)
    (fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).1)
    (fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2)
    omega (xi : ℝ) ell homega (fun e => (hi e).1) (fun e => (hi e).2.1)
    (fun e => by exact_mod_cast (hi e).2.2) (solveConservative src dst
      (fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2) omega ell)
    (conservative_ratio src dst
      (fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2) omega ell) (by exact_mod_cast hxi.le)

end Factor
end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConstructiveApproximateMatching
