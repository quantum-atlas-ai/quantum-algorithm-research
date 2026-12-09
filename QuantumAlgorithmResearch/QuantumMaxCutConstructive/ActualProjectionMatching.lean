import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectionIntervals
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConservativeMatchingRounding
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# Actual rational projection intervals feed physical integer matching

The rational factor and table projection produce the intervals used to form
the natural matching weights. Neither interval containment nor width is an
input certificate. The accepted fallback branch supplies the positive norm
range. The remaining matching premise is optimality for these exact natural
weights; a polynomial matching machine is not implemented here.
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectionMatching

open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals RationalGramFactor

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

include hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk hT hrho hxi
  hprecision hfallback in
/-- The actual factor supplies the column bound, and the actual table and
fallback supply both norm bounds of the executed interval computation. -/
theorem rationalFactor_projectionInterval_sound (u v : Fin n) :
    ((projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s u v).1 : ℝ) ≤
        blochInner (projectedBloch T N K hN b (rationalFactor Cq L k) bits u)
          (projectedBloch T N K hN b (rationalFactor Cq L k) bits v) ∧
      blochInner (projectedBloch T N K hN b (rationalFactor Cq L k) bits u)
          (projectedBloch T N K hN b (rationalFactor Cq L k) bits v) ≤
        ((projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s u v).2 : ℝ) ∧
      (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s u v).2 -
        (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s u v).1 ≤ xi := by
  exact projectionInterval_sound T rho xi hT hrho hxi N K hN b (by omega)
    (rationalFactor Cq L k)
    (rationalFactor_col_norm Cq beta kappa L k hn hbeta hbeta1 hkappa hkappa1
      hC hdiag hfloor hL hk) bits s hprecision hfallback u v

variable {E : Type*} [Fintype E] [DecidableEq E]
variable (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
variable (hsimple : ∀ e f,
  (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
variable (omega : ℚ) (homega : 0 < omega) (jSolver : GraphMatchingIndex src dst)
variable (hopt : ∀ j : GraphMatchingIndex src dst,
  (∑ e ∈ j.val, conservativeGainWeight
    (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2 omega) ≤
  ∑ e ∈ jSolver.val, conservativeGainWeight
    (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2 omega)

include hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk hT hrho hxi
  hprecision hfallback hne hsimple homega hopt in
/-- Actual rational intervals and integer optimality imply a statement about
the Hamiltonian energy of the same physical UPM state. No desired energy,
interval or factor-accuracy premise is supplied. -/
theorem rationalFactor_matching_upm_energy_bound :
    let vBloch := projectedBloch T N K hN b (rationalFactor Cq L k) bits
    let upper := fun e =>
      (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2
    let jSelected := positiveIntegerMatching src dst upper omega jSolver
    let output := globalUPMDensity vBloch (graphMatchingCandidate src dst jSelected)
    output.PosSemidef ∧ Matrix.trace output = 1 ∧
      ∀ j : GraphMatchingIndex src dst,
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
          globalUPMDensity vBloch (graphMatchingCandidate src dst j))).re -
          (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * output)).re ≤
            (j.val.card : ℝ) * ((56 / 625 : ℝ) * (xi : ℝ) + (omega : ℝ)) := by
  have hi (e : E) := rationalFactor_projectionInterval_sound Cq beta kappa L k
    hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk T rho xi hT hrho hxi
    N K hN b bits s hprecision hfallback (src e) (dst e)
  exact conservativeMatching_upm_energy_bound src dst hne hsimple
    (projectedBloch T N K hN b (rationalFactor Cq L k) bits)
    (projectedBloch_unit T N K hN b (rationalFactor Cq L k) bits)
    (fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).1)
    (fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2)
    omega (xi : ℝ) homega (fun e => (hi e).1) (fun e => (hi e).2.1)
    (fun e => by exact_mod_cast (hi e).2.2) jSolver hopt

include hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk hT hrho hxi
  hprecision hfallback hne hsimple homega hopt in
/-- The same executed intervals also control the actual hybrid state with
the existing singlet selector. The exact Bloch selector is only a reference. -/
theorem rationalFactor_matching_hybrid_energy_bound :
    let vBloch := projectedBloch T N K hN b (rationalFactor Cq L k) bits
    let cand := graphMatchingCandidate src dst
    let j₀ := emptyGraphMatchingIndex src dst
    let jExact := BipartiteBirkhoffAndRoundingPerturbation.selectMaxBlochMatchingIndex
      (fun _ : E => 1) src dst cand j₀ vBloch
    let jSing := EndToEndQuantumApproximation.selectMaxSingletIndex
      (fun _ : E => 1) src dst cand j₀
    let upper := fun e =>
      (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2
    let jSelected := positiveIntegerMatching src dst upper omega jSolver
    let rhoExact := globalHybridDensity vBloch (cand jExact) (cand jSing)
    let rhoSelected := globalHybridDensity vBloch (cand jSelected) (cand jSing)
    (rhoExact.PosSemidef ∧ Matrix.trace rhoExact = 1) ∧
      (rhoSelected.PosSemidef ∧ Matrix.trace rhoSelected = 1) ∧
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * rhoExact)).re -
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * rhoSelected)).re ≤
          (22 / 25 : ℝ) * ((56 / 625 : ℝ) * (xi : ℝ) + (omega : ℝ)) * Fintype.card E := by
  have hi (e : E) := rationalFactor_projectionInterval_sound Cq beta kappa L k
    hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk T rho xi hT hrho hxi
    N K hN b bits s hprecision hfallback (src e) (dst e)
  exact conservativeMatching_hybrid_energy_bound src dst hne hsimple
    (projectedBloch T N K hN b (rationalFactor Cq L k) bits)
    (projectedBloch_unit T N K hN b (rationalFactor Cq L k) bits)
    (fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).1)
    (fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2)
    omega (xi : ℝ) homega (fun e => (hi e).1) (fun e => (hi e).2.1)
    (fun e => by exact_mod_cast (hi e).2.2) jSolver hopt (by exact_mod_cast hxi.le)

end Factor

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectionMatching
