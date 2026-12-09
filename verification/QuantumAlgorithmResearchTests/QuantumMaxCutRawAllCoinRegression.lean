import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RawAllCoinFixedWord
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution FiniteAlgorithmContract RawAllCoinFixedWord
open ActualGaussianProjection ActualProjectionIntervals GeneralGraphStateRounding
open ActualPureHybridTarget

-- Fallback takes precedence over the outer bit and does not evaluate a grid,
-- even with unusable UPM numerical parameters. The last source bit is retained.
example : emit (n := 1) (fun _ _ => 0) 0 0 [] [] 0 (fun _ => false)
    (fun _ => true) true true = [.inl (.x, 0)] := by decide +kernel
example : emit (n := 1) (fun _ _ => 0) 0 0 [] [] 0 (fun _ => false)
    (fun _ => true) false false = [.inl (.x, 0)] := by decide +kernel

-- Actual full original tape, including rejected main seeds and both outer
-- branches; no Codes/Phases, local errors or global fidelity premises.
example {n m : ℕ} (src dst : Fin m → Fin n)
    (T ρ ξ ω ζ : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (hne : ∀ e, src e ≠ dst e) (hn : 1 ≤ n)
    (hT : 0 < T) (hρ : 0 < ρ) (hξ : 0 < ξ) (hω : 0 < ω) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hcol : ∀ v, ‖rationalGramCol Bhat v‖ ≤ 2)
    (hp : projectionRange n T / (2 : ℚ) ^ s ≤ ξ * ρ / 8)
    (bits : Reg (3 * n * b + a + n * d + n)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ‖toEuclidean_fromVec (executeState (allCoinWord src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits) -
        c • allCoinVector src dst T ρ ξ ω N K hN b s Bhat jSolver a d bits)‖ ≤ 3 * (n : ℝ) * (ζ : ℝ) :=
  allCoin_word_error src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d
    hne hn hT hρ hξ hω hζ hζ1 hcol hp bits

-- Successful canonical decoding returns the same emitted word, not a new
-- program with only a claimed output distribution.
example {n m : ℕ} (src dst : Fin m → Fin n)
    (T ρ ξ ω ζ : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d + n)) :
    decodedWord n (allCoinOutput src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits) =
      allCoinWord src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits :=
  decoded_allCoinOutput src dst T ρ ξ ω ζ N K hN b s Bhat jSolver a d bits

open PhysicalGlobalState MatchingAugmentedSDP WholeGraphMatchingEnergy FiniteSamplingEnergy
open BlockProductPure MatchedSingletonPreparation DyadicSingletonPreparation
open GeneralGraphStateRounding IndependentMatchingBridge ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open ActualBasisPreparation ActualHybridOuterMixture ActualSingletonHybridEnergy ActualAllCoinHybridEnergy
open ActualFairBitHybridEnergy GaussianPairModel EndToEndQuantumApproximation DyadicHybridMixture
open MatchingRelaxationRounding ActualRationalRounding StarBoundsAndGramRounding UniformGaussianBins

open FixedGateExecution UPMDensityError ActualPureHybridTarget


-- Literal decoded-output energy consumer on the same four-block fair source.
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
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst)
    (hopt : ∀ bits, fallbackNeeded T N K hN b (rationalFactor Cq L k) bits (r05Radius n beta) = false →
      ∀ j : GraphMatchingIndex src dst,
        (∑ e ∈ j.val, conservativeGainWeight
          (projectionInterval T N K hN b (rationalFactor Cq L k) bits (beta / 100) s
            (src e) (dst e)).2 (beta / 100)) ≤
        ∑ e ∈ (jSolver bits).val, conservativeGainWeight
          (projectionInterval T N K hN b (rationalFactor Cq L k) bits (beta / 100) s
            (src e) (dst e)).2 (beta / 100))
    (a d : ℕ) (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    let word := fun bits => decodedWord n (allCoinOutput src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      ζ N K hN b s (rationalFactor Cq L k) jSolver a d bits)
    (∀ bits, (executeDensity (word bits)).PosSemidef ∧ Matrix.trace (executeDensity (word bits)) = 1 ∧
      QueryCount (fixedCircuit (word bits)) = 0 ∧ GateCount (fixedCircuit (word bits)) = (word bits).length) ∧
    idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
      ((148207 / 1562500 : ℝ) * (beta : ℝ) + 1 / (2 ^ a : ℝ) +
        2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) + 6 * (n : ℝ) * ζ) * m ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * executeDensity (word bits))).re :=
  fair_bits_r05_raw_word_energy hn src dst hne hsimple Cq x hfeasible beta kappa T delta N K b L k s hN
    hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge hK hdelta hwidth hdelta_upper hbits
    hkappaT hwidth_projection hprecision jSolver hopt a d ζ hζ hζ1
