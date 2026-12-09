import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFixedWordHybridEnergy
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open Matrix
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open UPMMacroPreparation UPMDensityError PhysicalGlobalState

-- Full trace norm, with the factor two paid explicitly, in the Hilbert norm.
example {I : Type*} [Fintype I] [DecidableEq I] (u v : Qatlib.Foundations.PureStateMath.QState I)
    (hu : Qatlib.Foundations.PureStateMath.Normalized u) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    (outerProduct u - outerProduct v).traceNorm ≤ 2 * ‖toEuclidean_fromVec (u - v)‖ :=
  pure_traceNorm_le_two_l2 u v hu hv

-- The reference input is arbitrary and may be entangled; its dimension
-- contributes no multiplier, and there is no product-input premise.
example {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (U V : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) (c : ℂ) (hc : ‖c‖ = 1)
    (ψ : Qatlib.Foundations.PureStateMath.QState (I × J)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    (outerProduct (ApplyGate (TensorGate U 1) ψ) -
      outerProduct (ApplyGate (TensorGate V 1) ψ)).traceNorm ≤ 2 * ‖U - c • V‖ :=
  projective_output_traceNorm_reference U V hU hV c hc ψ hψ

-- A nonreal overall phase changes amplitudes but not the physical density.
example {I : Type*} [Fintype I] [DecidableEq I] (ψ : Qatlib.Foundations.PureStateMath.QState I) :
    outerProduct (Complex.I • ψ) = outerProduct ψ :=
  phase_outerProduct Complex.I (by norm_num) ψ

example (S A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (a b : Fin 3 → ℝ) (ha : ∑ k, a k ^ 2 = 1) (hb : ∑ k, b k ^ 2 = 1)
    (cs ca cb : ℂ) (hcs : ‖cs‖ = 1) (hca : ‖ca‖ = 1) (hcb : ‖cb‖ = 1)
    (ζ : ℝ)
    (hεS : ‖S - cs • schmidtGate (alignedPhase
      (spinorWedge (cartesianSpinor a) (cartesianSpinor b)))‖ ≤ ζ)
    (hεA : ‖A - ca • spinorFrame a‖ ≤ ζ) (hεB : ‖B - cb • spinorFrame b‖ ≤ ζ) :
    (pairOutput S A B).PosSemidef ∧ Matrix.trace (pairOutput S A B) = 1 ∧
      (pairOutput S A B - outerProduct (matchedPairState a b)).traceNorm ≤ 6 * ζ :=
  pairOutput_traceNorm_le_six S A B hS hA hB a b ha hb cs ca cb hcs hca hcb ζ hεS hεA hεB

example (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (a : Fin 3 → ℝ) (ha : ∑ k, a k ^ 2 = 1) (label : Fin 2) (c : ℂ) (hc : ‖c‖ = 1) :
    (outerProduct (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket 0)) - outerProduct (blochCoinSpinor a label)).traceNorm ≤
      2 * ‖U - c • singletonGate a label‖ := singleton_output_traceNorm U hU a ha label c hc

-- Empty graphs and zero vertices: the coarse Hamiltonian norm bound is zero.
example : ‖globalGraphHamiltonian (fun _ : Fin 0 => (1 : ℝ))
    ((fun e : Fin 0 => Fin.elim0 e) : Fin 0 → Fin 0)
    ((fun e : Fin 0 => Fin.elim0 e) : Fin 0 → Fin 0)‖ ≤ 0 := by
  simpa using graphHamiltonian_norm_le_weight (fun _ : Fin 0 => (1 : ℝ)) (fun _ => by norm_num)
    ((fun e : Fin 0 => Fin.elim0 e) : Fin 0 → Fin 0)
    ((fun e : Fin 0 => Fin.elim0 e) : Fin 0 → Fin 0) (fun e => Fin.elim0 e)

open PhysicalGlobalState MatchingAugmentedSDP WholeGraphMatchingEnergy FiniteSamplingEnergy
open BlockProductPure MatchedSingletonPreparation DyadicSingletonPreparation
open GeneralGraphStateRounding IndependentMatchingBridge ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open ActualBasisPreparation ActualHybridOuterMixture ActualSingletonHybridEnergy ActualAllCoinHybridEnergy
open ActualFairBitHybridEnergy GaussianPairModel EndToEndQuantumApproximation DyadicHybridMixture
open MatchingRelaxationRounding ActualRationalRounding StarBoundsAndGramRounding UniformGaussianBins

open FixedGateExecution UPMDensityError ActualPureHybridTarget

open ActualFixedWordHybridEnergy

-- The same full actual tape and original stage inputs feed executed words.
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
          executeDensity (program bits))).re :=
  fair_bits_r05_fixed_word_energy hn src dst hne hsimple Cq x hfeasible
    beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge
    hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision jSolver hopt a d
    program phase hphase ε hε
