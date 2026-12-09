import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ComputedMatchingGateEnergy
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open StarBoundsAndGramRounding BipartiteBirkhoffAndRoundingPerturbation
open CommonGaussianBitCoupling ActualGaussianSmallBall UniformGaussianBins
open ActualProjectedHybridEnergy ActualRationalRounding MatchingRelaxationRounding
open EndToEndQuantumApproximation FiniteSamplingEnergy
open ActualFairBitHybridEnergy ActualHybridOuterMixture ActualSingletonHybridEnergy ActualAllCoinHybridEnergy
open MatchedSingletonPreparation DyadicSingletonPreparation DyadicHybridMixture
open BoundedMatchingSearch ConstructiveMatchingRatio ApproximateMatchingRounding

open ComputedMatchingFairBits ActualPureHybridTarget FixedGateExecution FiniteAlgorithmContract

-- Exact executable selector: the interval's upper endpoint, original
-- conservative weight and actual bounded solver are definitionally the output.
example {n m : ℕ} (src dst : Fin m → Fin n) (T xi omega : ℚ)
    (N K : ℕ) (hN : 0 < N) (b s : ℕ) (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (ell : ℕ) (bits : Reg (3 * n * b)) :
    tapeMatching src dst T xi omega N K hN b s Bhat ell bits =
      solveConservative src dst
        (fun e => (projectionInterval T N K hN b Bhat bits xi s (src e) (dst e)).2) omega ell := rfl

-- Complete literal main-tape and decoded-word contracts: no matcher,
-- optimum, ratio, Gaussian coupling or numerical compiler certificate input.

example
    {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (src dst : Fin m → Fin n) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (Cq : Matrix (Fin n) (Fin n) ℚ) (x : Fin m → ℝ)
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
    (ell : ℕ) :
    let target := fun bits => finiteHybridTargetDensity src dst T (r05Radius n beta)
      (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ((tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell) bits) bits
    (∀ bits, (target bits).PosSemidef ∧ Matrix.trace (target bits) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        ((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) * Fintype.card (Fin m) ≤
      (2 ^ (3 * n * b) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b),
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * target bits)).re :=
  ComputedMatchingFairBits.fair_bits_r05_target_energy hn src dst hne hsimple Cq x hfeasible beta kappa T delta N K b L k s hN
    hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge hK hdelta hwidth
    hdelta_upper hbits hkappaT hwidth_projection hprecision ell

example
    {n m : ℕ} (hn : 2 ≤ n)
    (src dst : Fin m → Fin n) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (Cq : Matrix (Fin n) (Fin n) ℚ) (x : Fin m → ℝ)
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
    (ell : ℕ)
    (a d : ℕ) (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    let word := fun bits => decodedWord n (RawAllCoinFixedWord.allCoinOutput src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      ζ N K hN b s (rationalFactor Cq L k) (fun main => solveConservative src dst
        (fun e => (projectionInterval T N K hN b (rationalFactor Cq L k) main (beta / 100) s
          (src e) (dst e)).2) (beta / 100) ell) a d bits)
    (∀ bits, (executeDensity (word bits)).PosSemidef ∧ Matrix.trace (executeDensity (word bits)) = 1 ∧
      QueryCount (fixedCircuit (word bits)) = 0 ∧ GateCount (fixedCircuit (word bits)) = (word bits).length) ∧
    idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
      (((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) + 1 / (2 ^ a : ℝ) +
        2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) + 6 * (n : ℝ) * ζ) * m ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * executeDensity (word bits))).re :=
  ComputedMatchingGateEnergy.fair_bits_r05_raw_word_energy hn src dst hne hsimple Cq x hfeasible beta kappa T delta N K b L k s hN
    hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge hK hdelta hwidth
    hdelta_upper hbits hkappaT hwidth_projection hprecision ell a d ζ hζ hζ1

-- A literal empty finite input reduces through the computed selector.
example : (tapeMatching (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0 2 1 1
    1 0 (by decide) 0 0 (fun _ _ => 0) 3 (fun _ => false)).val = ∅ := by decide +kernel

-- Arithmetic budget is strict, including all coin blocks and gate error.
example (beta : ℝ) (a d n : ℕ) (zeta : ℝ) (hbeta : 0 < beta)
    (houter : 1 / (2 ^ a : ℝ) ≤ beta / 100)
    (hsingle : 2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) ≤ beta / 100)
    (hgate : 6 * (n : ℝ) * zeta ≤ 3 * beta / 50) :
    (148207 / 1562500 : ℝ) * beta +
      (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((⌈1 / beta⌉₊ : ℝ) + 1) +
      1 / (2 ^ a : ℝ) + 2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) +
      6 * (n : ℝ) * zeta < beta / 3 :=
  ComputedMatchingGateEnergy.total_loss_lt_ceil beta a d n zeta hbeta houter hsingle hgate

example : (148207 / 1562500 : ℝ) * (1 / 10000000) +
    (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((10000000 : ℝ) + 1) +
    1 / (2 ^ 30 : ℝ) + 2 * (2 : ℝ) * (1 / (2 ^ 32 : ℝ)) +
    6 * (2 : ℝ) * ((1 / 10000000) / (100 * 2)) < (1 / 10000000 : ℝ) / 3 := by
  norm_num
