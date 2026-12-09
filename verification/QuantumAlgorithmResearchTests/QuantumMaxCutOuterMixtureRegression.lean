import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualHybridOuterMixture
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualFairBitHybridEnergy
open EndToEndQuantumApproximation FiniteSamplingEnergy DyadicHybridMixture
open MatchingRelaxationRounding ActualRationalRounding RationalGramFactor
open StarBoundsAndGramRounding UniformGaussianBins ActualHybridOuterMixture

-- Actual counted decoder: zero bits deterministically choose singlet after
-- visiting an empty first bucket; one bit visits one or two real buckets.
example : mixCounted 0 (fun i => Fin.elim0 i) = (false, 2) := by decide +kernel
example : mixCounted 1 ![false] = (true, 1) := by decide +kernel
example : mixCounted 1 ![true] = (false, 2) := by decide +kernel
example : upmMass 0 = 0 := by decide +kernel
example : upmMass 2 = 3/4 := by decide +kernel
example : (Finset.univ.filter (fun bits : Reg 2 => (mixCounted 2 bits).1 = true)).card = 3 := by
  decide +kernel

-- The real source law carries the coin charge separately from the scan.
example (a : ℕ) (z : (Bool × ℕ) × ℕ) (hz : z ∈ (mixProgram a).support) :
    z.1.2 ≤ 2 ∧ z.2 = a := mixProgram_paths a z hz

-- Exact density comes from actual Boolean fibers, including a=0.
example {I : Type*} (a : ℕ) (u v : Matrix I I ℂ) :
    fairBitAverageDensity a (branchDensity a u v) =
      (upmMass a : ℝ) • u + (1-(upmMass a : ℝ)) • v :=
  fairBitAverageDensity_branch_eq a u v
example {I : Type*} (u v : Matrix I I ℂ) :
    fairBitAverageDensity 0 (branchDensity 0 u v) = v := by
  rw [fairBitAverageDensity_branch_eq]
  have h : upmMass 0 = 0 := by decide +kernel
  simp only [h, Rat.cast_zero, zero_smul, sub_zero, one_smul, zero_add]

private def noEdges : Fin 0 → Fin 1 := Fin.elim0
private def factor : Matrix (Fin 1) (Fin 1) ℚ := 1
private def oneTape : Reg 3 := fun _ => false

-- The real main fallback is independent of every auxiliary tape; no failed
-- path is dropped or replaced by a successful-path conditional law.
example (a : ℕ) (aux : Reg a) :
    outerTargetDensity noEdges noEdges 2 1 (1/2) (1/2) 1 0 (by decide) 1 7 factor
      (emptyGraphMatchingIndex noEdges noEdges) oneTape a aux = globalSingletDensity [] := by
  have hf : fallbackNeeded 2 1 0 (by decide) 1 factor oneTape 1 = true := by decide +kernel
  simp only [outerTargetDensity, hf, ↓reduceIte]

-- Full actual two-tape contract. No main mean, conditional loss,
-- coupling or physicality conclusion is an assumed certificate.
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
            (src e) (dst e)).2 (beta / 100))
    (a : ℕ) :
    let out := fun tapes : Reg (3 * n * b) × Reg a =>
      outerTargetDensity src dst T (r05Radius n beta) (beta / 100) (beta / 100)
        N K hN b s (rationalFactor Cq L k) (jSolver tapes.1) tapes.1 a tapes.2
    (∀ tapes, (out tapes).PosSemidef ∧ Matrix.trace (out tapes) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        ((148207 / 1562500 : ℝ) * (beta : ℝ) + 1 / (2 ^ a : ℝ)) * Fintype.card E ≤
      (2 ^ (3 * n * b + a) : ℝ)⁻¹ * ∑ tapes : Reg (3 * n * b) × Reg a,
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * out tapes)).re :=
  fair_bits_r05_outer_energy hn src dst hne hsimple Cq x hfeasible beta kappa T delta
    N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge hK hdelta
    hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision jSolver hopt a
