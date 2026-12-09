import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectionMatching
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor

private def fixtureFactor : Matrix (Fin 1) (Fin 1) ℚ := 1
private def fixtureTape : Reg 3 := fun _ => false

private theorem fixture_col (v : Fin 1) : ‖rationalGramCol fixtureFactor v‖ ≤ 2 := by
  have hv : v = 0 := Subsingleton.elim _ _
  have hs : ‖rationalGramCol fixtureFactor v‖ ^ 2 = 1 := by
    rw [hv, EuclideanSpace.real_norm_sq_eq]
    norm_num [rationalGramCol, fixtureFactor, Fin.sum_univ_succ, Matrix.one_apply]
  nlinarith [norm_nonneg (rationalGramCol fixtureFactor v)]

-- The upper support estimate covers every tape, not just a coupling event.
example (bits : Reg 3) :
    ‖projectedVector 2 2 0 (by decide) 1 fixtureFactor bits 0‖ ≤ (8 : ℝ) := by
  have h := projectedVector_norm_le_range 2 (by norm_num) 2 0 (by decide) 1
    (by decide) fixtureFactor fixture_col bits 0
  norm_num [projectionRange] at h
  exact h

-- The actual squared-norm test supplies the inclusive lower threshold.
example : (1 : ℚ) ^ 2 / 4 ≤ projectionNormSq 2 2 0 (by decide) 1 fixtureFactor fixtureTape 0 :=
  (projectionNormSq_bounds 2 1 (by norm_num) 2 0 (by decide) 1 (by decide)
    fixtureFactor fixture_col fixtureTape (by decide +kernel) 0).1

-- The actual projected vectors have squared norm three, so both bracket
-- inputs are non-square rationals; the outward interval still clips at 1.
example : (projectionInterval 2 2 0 (by decide) 1 fixtureFactor fixtureTape (1/2) 7 0 0).2 = 1 := by
  decide +kernel
example :
    ((projectionInterval 2 2 0 (by decide) 1 fixtureFactor fixtureTape (1/2) 7 0 0).1 : ℝ) ≤
      blochInner (projectedBloch 2 2 0 (by decide) 1 fixtureFactor fixtureTape 0)
        (projectedBloch 2 2 0 (by decide) 1 fixtureFactor fixtureTape 0) :=
  (projectionInterval_sound 2 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
    2 0 (by decide) 1 (by decide) fixtureFactor fixture_col fixtureTape 7
    (by norm_num [projectionRange]) (by decide +kernel) 0 0).1

-- Zero truncation is covered by the all-tape support theorem. It produces
-- zero projections and therefore fails any strictly positive fallback radius.
example (bits : Reg 3) (a : Fin 3) :
    sampleRows 0 2 0 (by decide) 1 1 bits a 0 = 0 := by
  have h := sampleRows_mem_Icc 0 (by norm_num) 2 0 (by decide) 1 1 bits a 0
  linarith
example : fallbackNeeded 0 2 0 (by decide) 1 fixtureFactor fixtureTape 1 = true := by
  decide +kernel

section PhysicalContract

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

-- Literal physical energy contract. No factor error, interval enclosure,
-- state normalization or desired energy loss is present among the inputs.
example :
    let vBloch := projectedBloch T N K hN b (rationalFactor Cq L k) bits
    let upper := fun e =>
      (projectionInterval T N K hN b (rationalFactor Cq L k) bits xi s (src e) (dst e)).2
    let selected := positiveIntegerMatching src dst upper omega jSolver
    let output := globalUPMDensity vBloch (graphMatchingCandidate src dst selected)
    output.PosSemidef ∧ Matrix.trace output = 1 ∧
      ∀ j : GraphMatchingIndex src dst,
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
          globalUPMDensity vBloch (graphMatchingCandidate src dst j))).re -
          (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * output)).re ≤
            (j.val.card : ℝ) * ((56 / 625 : ℝ) * (xi : ℝ) + (omega : ℝ)) :=
  rationalFactor_matching_upm_energy_bound Cq beta kappa L k hn hbeta hbeta1
    hkappa hkappa1 hC hdiag hfloor hL hk T rho xi hT hrho hxi N K hN b bits s
    hprecision hfallback src dst hne hsimple omega homega jSolver hopt

end PhysicalContract
