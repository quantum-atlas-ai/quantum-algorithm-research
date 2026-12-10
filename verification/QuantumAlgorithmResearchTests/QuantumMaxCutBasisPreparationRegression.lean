import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualAllCoinHybridEnergy
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
open Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

set_option autoImplicit false
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState MatchingAugmentedSDP FiniteSamplingEnergy ActualBasisPreparation
open GaussianPairModel WholeGraphMatchingEnergy GeneralGraphStateRounding IndependentMatchingBridge
open ActualGaussianProjection ActualProjectionIntervals DyadicHybridMixture ConservativeMatchingRounding
open ActualFairBitHybridEnergy ActualHybridOuterMixture ActualSingletonHybridEnergy
open EndToEndQuantumApproximation MatchingRelaxationRounding ActualRationalRounding
open RationalGramFactor StarBoundsAndGramRounding UniformGaussianBins ActualAllCoinHybridEnergy

-- Actual source convention and every computational-basis label, including
-- the zero-qubit source. No supplied maximally-mixed law is assumed.
example : labelEquiv 2 ![false, true] = ![0, 1] := by decide +kernel
example (n : ℕ) : fairBitAverageDensity n basisPath =
    (maximallyMixedProductState : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := average_basisPath n
example (bits : Reg 0) : (basisPath bits).PosSemidef ∧ Matrix.trace (basisPath bits) = 1 :=
  basisPath_physical bits

-- This unmatched vertex keeps its actual basis label. The singlet-pair
-- vector has zero amplitude when that third coordinate is wrong.
example : singletVector ([(0, 1)] : List (Fin 3 × Fin 3)) ![0, 0, 0] ![0, 1, 1] = 0 := by
  exact singletVector_support _ _ 2 (by decide +kernel) _ (by decide +kernel)

-- Explicit pure amplitudes and trace one on every tape are conclusions of
-- the valid matching, including nonperfect matchings and zero-weight paths.
example {n : ℕ} (M : List (Fin n × Fin n)) (hM : IsValidMatching M) (bits : Reg n) :
    singletPath M bits = outerProduct (singletVector M (labelEquiv n bits)) ∧
      Matrix.trace (singletPath M bits) = 1 :=
  ⟨singletPath_eq_outerProduct M hM bits, (singletPath_physical M hM bits).2⟩
example {n : ℕ} (M : List (Fin n × Fin n)) :
    fairBitAverageDensity n (singletPath M) = globalSingletDensity M := average_singletPath M

-- Exact conditional matrix identity, stronger than an assumed energy-loss
-- certificate; it holds also on failed main tapes and zero-length blocks.
example {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (prior : Reg (3 * n * b + a + n * d)) :
    fairBitAverageDensity n
      (allCoinTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d prior) =
      flatTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d prior :=
  average_allCoinTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d prior

-- The original all-coin allocation, in order: main, outer, singleton,
-- basis. Appending the basis block preserves the actual previous bits.
example (p n : ℕ) (bits : Reg (p + n)) :
    (pairEquiv p n).symm (pairEquiv p n bits) = bits := (pairEquiv p n).symm_apply_apply bits

-- Complete original-Hamiltonian contract over one flat source; all four
-- blocks and every failed tape occur in the literal finite mean.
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
    (a d : ℕ) :
    let out := allCoinFlatTarget src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      N K hN b s (rationalFactor Cq L k) jSolver a d
    (∀ bits, (out bits).PosSemidef ∧ Matrix.trace (out bits) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        ((148207 / 1562500 : ℝ) * (beta : ℝ) + 1 / (2 ^ a : ℝ) +
          2 * (n : ℝ) * (1 / (2 ^ d : ℝ))) * Fintype.card E ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * out bits)).re :=
  fair_bits_r05_all_coin_energy hn src dst hne hsimple Cq x hfeasible beta kappa T delta
    N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge hK hdelta
    hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision jSolver hopt a d
