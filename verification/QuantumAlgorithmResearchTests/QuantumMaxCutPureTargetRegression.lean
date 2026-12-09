import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualPureHybridTarget
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryComplexity.Amplification

set_option autoImplicit false
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState MatchingAugmentedSDP WholeGraphMatchingEnergy FiniteSamplingEnergy
open BlockProductPure MatchedSingletonPreparation DyadicSingletonPreparation
open GeneralGraphStateRounding IndependentMatchingBridge ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open ActualBasisPreparation ActualHybridOuterMixture ActualSingletonHybridEnergy ActualAllCoinHybridEnergy
open ActualFairBitHybridEnergy GaussianPairModel EndToEndQuantumApproximation
open MatchingRelaxationRounding ActualRationalRounding StarBoundsAndGramRounding UniformGaussianBins
open ActualPureHybridTarget

-- A non-basis normalized local factor: tracing out such a tensor factor
-- sums both nonzero amplitudes, rather than selecting just one basis term.
private noncomputable def rationalSpinor : Qatlib.Foundations.PureStateMath.QState (Fin 2) := ![((3/5 : ℝ) : ℂ), ((4/5 : ℝ) : ℂ)]
private theorem rationalSpinor_trace : Matrix.trace (outerProduct rationalSpinor) = 1 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  change ((3/5 : ℝ) : ℂ) * (starRingEnd ℂ) ((3/5 : ℝ) : ℂ) +
    ((4/5 : ℝ) : ℂ) * (starRingEnd ℂ) ((4/5 : ℝ) : ℂ) = 1
  rw [Complex.conj_ofReal, Complex.conj_ofReal]
  norm_num

example : blockVector (fun _ : Fin 3 => rationalSpinor) (fun _ => canonicalSinglet) [] ![0, 1, 0] =
    (36/125 : ℂ) := by
  rw [blockVector_nil]
  norm_num [piTensorState_apply, Fin.prod_univ_succ, rationalSpinor]
example : pureMatchingMap (fun _ : Fin 3 × Fin 3 => canonicalSinglet) [(0, 1)]
    (outerProduct (PiTensorState (fun _ : Fin 3 => rationalSpinor))) =
      outerProduct (blockVector (fun _ : Fin 3 => rationalSpinor) (fun _ => canonicalSinglet) [(0, 1)]) :=
  pureMatchingMap_eq_outerProduct _ (fun _ => rationalSpinor_trace) _ _ (by decide +kernel)

-- Empty matchings keep the product target, including a zero-qubit space.
example (factors : Fin 0 → Qatlib.Foundations.PureStateMath.QState (Fin 2)) (phi : (Fin 0 × Fin 0) → Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) :
    pureMatchingMap phi [] (outerProduct (PiTensorState factors)) = outerProduct (blockVector factors phi []) := by
  rw [blockVector_nil]
  rfl

-- Strict positive integer filtering supplies pair purity; no optimum or
-- external gain/purity certificate is an assumption of this stage.
example {n : ℕ} {E : Type*} [DecidableEq E]
    (src dst : E → Fin n) (vb : Fin n → Fin 3 → ℝ) (upper : E → ℚ)
    (omega : ℚ) (homega : 0 < omega)
    (hupper : ∀ e, blochInner (vb (src e)) (vb (dst e)) ≤ (upper e : ℝ))
    (jSolver : GraphMatchingIndex src dst) (p : Fin n × Fin n)
    (hp : p ∈ graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega jSolver)) :
    filteredPairDensity (vb p.1) (vb p.2) = outerProduct (matchedPairState (vb p.1) (vb p.2)) :=
  selected_filteredPair_pure src dst vb upper omega homega hupper jSolver p hp

-- Complete actual flat-source consumer for explicit pure target amplitudes.
-- Sound intervals, units, matching validity, path purity and trace one are
-- derived from the original stage data, not appended as desired outcomes.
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
    let out := allCoinVector src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      N K hN b s (rationalFactor Cq L k) jSolver a d
    (∀ bits,
      allCoinFlatTarget src dst T (r05Radius n beta) (beta / 100) (beta / 100)
        N K hN b s (rationalFactor Cq L k) jSolver a d bits = outerProduct (out bits) ∧
        Matrix.trace (outerProduct (out bits)) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        ((148207 / 1562500 : ℝ) * (beta : ℝ) + 1 / (2 ^ a : ℝ) +
          2 * (n : ℝ) * (1 / (2 ^ d : ℝ))) * Fintype.card E ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * outerProduct (out bits))).re :=
  fair_bits_r05_pure_target_energy hn src dst hne hsimple Cq x hfeasible beta kappa T delta
    N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge hK hdelta
    hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision jSolver hopt a d
