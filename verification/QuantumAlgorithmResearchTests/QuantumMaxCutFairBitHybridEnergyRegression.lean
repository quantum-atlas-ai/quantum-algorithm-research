import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFairBitHybridEnergy
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
open scoped BigOperators ComplexOrder
open MeasureTheory ProbabilityTheory
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open StarBoundsAndGramRounding BipartiteBirkhoffAndRoundingPerturbation
open CommonGaussianBitCoupling ActualGaussianSmallBall UniformGaussianBins
open ActualProjectedHybridEnergy ActualRationalRounding MatchingRelaxationRounding
open EndToEndQuantumApproximation FiniteSamplingEnergy ActualFairBitHybridEnergy

-- Full finite expectation consumer. Neither a coupling, a supplied error,
-- physicality, a fallback conclusion nor a desired expectation occurs in
-- the hypotheses. Matching optimality is needed only on accepted tapes.
example
    {n : ℕ} (hn : 2 ≤ n) {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (Cq : Matrix (Fin n) (Fin n) ℚ) (x : E → ℝ)
    (hfeasible : MatchingRelaxationFeasible src dst (Cq.map (algebraMap ℚ ℝ)) x)
    (beta kappa T delta : ℚ) (N K b L k s : ℕ) (hN : 0 < N)
    (hbeta : 0 < beta) (hbeta_max : beta ≤ 1 / 10000)
    (hkappa : 0 < kappa) (hkappa1 : kappa ≤ 1)
    (hfloor : (Cq.map (algebraMap ℚ ℝ) - (beta : ℝ) • 1).PosSemidef)
    (hL : 4 * (n : ℝ) ^ 2 / ((beta : ℝ) * (kappa : ℝ)) ≤ (L : ℝ))
    (hk : (n : ℝ) / (2 : ℝ) ^ k ≤ (kappa : ℝ) / (4 * (n : ℝ)))
    (hT : 2 ≤ T) (hTlarge : 10 * (n : ℝ) / (beta : ℝ) ≤ (T : ℝ))
    (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (hdelta : (1 / 2 : ℚ) ^ K ≤ delta)
    (hwidth : uniformWidth T N ≤ (beta : ℝ) / (100 * (n : ℝ) * (T : ℝ)))
    (hdelta_upper : (delta : ℝ) ≤ (beta : ℝ) / (1000 * (n : ℝ) * (T : ℝ)))
    (hbits : (N : ℝ) / 2 ^ b ≤ (beta : ℝ) / (100 * (n : ℝ)))
    (hkappaT : (kappa : ℝ) * (T : ℝ) ≤
      (beta : ℝ) * (r05Radius n beta : ℝ) / (1000 * (n : ℝ)))
    (hwidth_projection : uniformWidth T N ≤
      (beta : ℝ) * (r05Radius n beta : ℝ) / (10000 * (n : ℝ)))
    (hprecision : projectionRange n T / (2 : ℚ) ^ s ≤ (beta / 100) * r05Radius n beta / 8)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst)
    (hopt : ∀ bits, fallbackNeeded T N K hN b (rationalFactor Cq L k) bits (r05Radius n beta) = false →
      ∀ j : GraphMatchingIndex src dst,
        (∑ e ∈ j.val, conservativeGainWeight
          (projectionInterval T N K hN b (rationalFactor Cq L k) bits (beta / 100) s
            (src e) (dst e)).2 (beta / 100)) ≤
        ∑ e ∈ (jSolver bits).val, conservativeGainWeight
          (projectionInterval T N K hN b (rationalFactor Cq L k) bits (beta / 100) s
            (src e) (dst e)).2 (beta / 100)) :
    let target := fun bits => finiteHybridTargetDensity src dst T (r05Radius n beta)
      (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) (jSolver bits) bits
    (∀ bits, (target bits).PosSemidef ∧ Matrix.trace (target bits) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        (148207 / 1562500 : ℝ) * (beta : ℝ) * Fintype.card E ≤
      (2 ^ (3 * n * b) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b),
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * target bits)).re :=
  fair_bits_r05_target_energy hn src dst hne hsimple Cq x hfeasible beta kappa T delta
    N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge hK hdelta
    hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision jSolver hopt

-- The selector identity includes the same score and tie rule, rather than
-- merely comparing the energies of unspecified maximizers.
example {V E I J : Type*} [DecidableEq V] [Fintype E] [Fintype I] [Fintype J]
    (w : E → ℝ) (src dst : E → V) (cand : J → List (V × V)) (j₀ : J)
    (g : V → EuclideanSpace ℝ I) (Z : Fin 3 → EuclideanSpace ℝ I) :
    selectMaxBlochMatchingIndex w src dst cand j₀ (gramRoundedBloch g Z) =
      selectMaxMatchingIndex w src dst cand j₀ g Z :=
  selectMaxBlochMatchingIndex_gram w src dst cand j₀ g Z

private def noEdges : Fin 0 → Fin 1 := Fin.elim0
private def factor : Matrix (Fin 1) (Fin 1) ℚ := 1
private def oneTape : Reg 3 := fun _ => false

-- The actual fallback is retained in the target and returns the original
-- maximally mixed product density. No equality decision on real matrices
-- or external physicality certificate is used.
example : finiteHybridTargetDensity noEdges noEdges 2 1 (1/2) (1/2)
    1 0 (by decide) 1 7 factor (emptyGraphMatchingIndex noEdges noEdges) oneTape =
      globalSingletDensity [] := by
  have hf : fallbackNeeded 2 1 0 (by decide) 1 factor oneTape 1 = true := by decide +kernel
  simp only [finiteHybridTargetDensity, hf, ↓reduceIte]

-- Physicality is all-path and also covers the dimension-zero target, where
-- the complete main tape is empty and the graph has no possible edge.
example :
    (finiteHybridTargetDensity (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0
      0 1 0 0 1 0 (by decide) 0 0 0
      (emptyGraphMatchingIndex _ _) (fun _ => false)).PosSemidef ∧
    Matrix.trace (finiteHybridTargetDensity (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0
      0 1 0 0 1 0 (by decide) 0 0 0
      (emptyGraphMatchingIndex _ _) (fun _ => false)) = 1 :=
  finiteHybridTargetDensity_physical _ _ (fun e => Fin.elim0 e)
    0 1 0 0 1 0 (by decide) 0 0 0 _ _
