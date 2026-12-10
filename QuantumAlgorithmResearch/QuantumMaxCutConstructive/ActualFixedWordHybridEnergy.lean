import QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMDensityError
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Same-tape fixed-word energy from the actual pure target

The existing full actual-source target theorem supplies normalization and its
energy mean. Fixed-word execution supplies physicality and gate/query counts.
Only a projective amplitude bound for the unresolved compiler is added;
finite-word construction, numerical certification and machine costs remain open.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFixedWordHybridEnergy
open PhysicalGlobalState MatchingAugmentedSDP WholeGraphMatchingEnergy FiniteSamplingEnergy
open BlockProductPure MatchedSingletonPreparation DyadicSingletonPreparation
open GeneralGraphStateRounding IndependentMatchingBridge ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open ActualBasisPreparation ActualHybridOuterMixture ActualSingletonHybridEnergy ActualAllCoinHybridEnergy
open ActualFairBitHybridEnergy GaussianPairModel EndToEndQuantumApproximation DyadicHybridMixture
open MatchingRelaxationRounding ActualRationalRounding StarBoundsAndGramRounding UniformGaussianBins

open FixedGateExecution UPMDensityError ActualPureHybridTarget

noncomputable section

theorem fair_bits_r05_fixed_word_energy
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
    (a d : ℕ)
    (program : Reg (3 * n * b + a + n * d + n) → List (LocalGate n))
    (phase : Reg (3 * n * b + a + n * d + n) → ℂ)
    (hphase : ∀ bits, ‖phase bits‖ = 1) (ε : ℝ)
    (hε : ∀ bits,
      ‖toEuclidean_fromVec (executeState (program bits) - phase bits •
        allCoinVector src dst T (r05Radius n beta) (beta / 100) (beta / 100)
          N K hN b s (rationalFactor Cq L k) jSolver a d bits)‖ ≤ ε) :
    (∀ bits, (executeDensity (program bits)).PosSemidef ∧
      Matrix.trace (executeDensity (program bits)) = 1 ∧
      QueryCount (fixedCircuit (program bits)) = 0 ∧
      GateCount (fixedCircuit (program bits)) = (program bits).length) ∧
    idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
      ((148207 / 1562500 : ℝ) * (beta : ℝ) + 1 / (2 ^ a : ℝ) +
        2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) + 2 * ε) * Fintype.card E ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
          executeDensity (program bits))).re := by
  let out := allCoinVector src dst T (r05Radius n beta) (beta / 100) (beta / 100)
    N K hN b s (rationalFactor Cq L k) jSolver a d
  have hprior := fair_bits_r05_pure_target_energy hn src dst hne hsimple Cq x hfeasible
    beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge
    hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision jSolver hopt a d
  have hnorm (bits : Reg (3 * n * b + a + n * d + n)) : Qatlib.Foundations.PureStateMath.Normalized (out bits) := by
    have ht := (hprior.1 bits).2
    rw [trace_outerProduct] at ht
    apply Complex.ofReal_injective
    exact ht
  have hmean := fixed_words_fair_mean_energy (fun _ : E => 1) (fun _ => by norm_num)
    src dst hne (3 * n * b + a + n * d + n) program out hnorm phase hphase ε hε
  refine ⟨hmean.1, ?_⟩
  have htransfer := hmean.2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at htransfer
  have hlower := hprior.2
  change idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst
    (Cq.map (algebraMap ℚ ℝ)) -
      ((148207 / 1562500 : ℝ) * (beta : ℝ) + 1 / (2 ^ a : ℝ) +
        2 * (n : ℝ) * (1 / (2 ^ d : ℝ))) * Fintype.card E ≤
    (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits,
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * outerProduct (out bits))).re at hlower
  linarith

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFixedWordHybridEnergy
