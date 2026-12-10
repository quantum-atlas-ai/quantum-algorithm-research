import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ComputedBothMatchingWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState MatchingAugmentedSDP GeneralGraphStateRounding IndependentMatchingBridge
open ActualGaussianProjection ActualProjectionIntervals ConservativeMatchingRounding
open ActualSingletonHybridEnergy ComputedMatchingFairBits ExecutableUPM
open FixedGateExecution FixedSingletPreparation FiniteAlgorithmContract FiniteSamplingEnergy
open EndToEndQuantumApproximation ActualBasisPreparation
open RationalGramFactor ActualRationalRounding MatchingRelaxationRounding UniformGaussianBins

-- Full cardinality comparison on the actual computed result, with no optimum.
example {n m : ℕ} (src dst : Fin m → Fin n) (k : ℕ) (j : GraphMatchingIndex src dst) :
    k * j.val.card ≤ (k + 1) * (ComputedSingletMatching.index src dst k).val.card :=
  ComputedSingletMatching.cardinality_ratio src dst k j

-- The exact decoded basis-average energy, rather than a pointwise claim
-- about a random basis state, consumes the actual generated canonical word.
example {n m : ℕ} (src dst : Fin m → Fin n) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (k : ℕ) (j : GraphMatchingIndex src dst) :
    (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst *
      globalSingletDensity (graphMatchingCandidate src dst j))).re -
    (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst *
      fairBitAverageDensity n (fun bits => executeDensity (decodedWord n
        (ComputedSingletMatching.output src dst k bits))))).re ≤ (3 / 4 : ℝ) * m / ((k : ℝ) + 1) :=
  ComputedSingletMatching.decoded_energy_gap src dst hne hsimple k j

-- Complete literal all-tape endpoint, with both matchings inside the same
-- actual decoded output. There is no matching/optimum/ratio/error oracle input.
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
    (kUPM kSing : ℕ)
    (a d : ℕ) (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    let out := fun bits => decodedWord n (ComputedBothMatchingWord.output src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      ζ N K hN b s (rationalFactor Cq L k) kUPM kSing a d bits)
    (∀ bits, (executeDensity (out bits)).PosSemidef ∧ Matrix.trace (executeDensity (out bits)) = 1 ∧
      QueryCount (fixedCircuit (out bits)) = 0 ∧ GateCount (fixedCircuit (out bits)) = (out bits).length) ∧
    idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
      (((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((kUPM : ℝ) + 1)) + 1 / (2 ^ a : ℝ) +
        2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) + 6 * (n : ℝ) * ζ + (3 / 4 : ℝ) / ((kSing : ℝ) + 1)) * m ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * executeDensity (out bits))).re :=
  ComputedBothMatchingWord.fair_bits_r05_both_matching_energy hn src dst hne hsimple
    Cq x hfeasible beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk
    hT hTlarge hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision
    kUPM kSing a d ζ hζ hζ1

-- Unit-weight cardinality can be strictly suboptimal at k=1, yet the actual
-- k=2 program escapes. These are kernel executions, not chosen matchings.
private def psrc : Fin 3 → Fin 4 := ![1, 0, 2]
private def pdst : Fin 3 → Fin 4 := ![2, 1, 3]
example : (ComputedSingletMatching.index psrc pdst 1).val = {0} ∧
    (ComputedSingletMatching.index psrc pdst 2).val = {1, 2} := by decide +kernel
example : (ComputedSingletMatching.matching psrc pdst 1) = [(1, 2)] := by decide +kernel

-- Complete generator totality at an empty finite stage; no noncomputable
-- full-family selector can hide behind this kernel reduction.
example : ComputedBothMatchingWord.word (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0
    2 1 1 1 1 1 0 (by decide) 0 0 (fun _ _ => 0) 0 1 0 0 (fun _ => false) = [] := by decide +kernel

-- A zero-radius, zero-outer-bit boundary stage takes the MATCH branch and
-- actually emits the four singlet gates on a nonempty graph.
example : (ComputedBothMatchingWord.word (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1)
    2 0 1 1 1 1 0 (by decide) 0 0 (fun _ _ => 0) 0 1 0 0 (fun _ => false)).length = 4 := by decide +kernel

example (beta : ℝ) (a d n : ℕ) (zeta : ℝ) (hbeta : 0 < beta)
    (houter : 1 / (2 ^ a : ℝ) ≤ beta / 100)
    (hsingle : 2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) ≤ beta / 100)
    (hgate : 6 * (n : ℝ) * zeta ≤ 3 * beta / 50) :
    (148207 / 1562500 : ℝ) * beta +
      (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((⌈1 / beta⌉₊ : ℝ) + 1) +
      1 / (2 ^ a : ℝ) + 2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) + 6 * (n : ℝ) * zeta +
      (3 / 4 : ℝ) / ((⌈10 / beta⌉₊ : ℝ) + 1) < beta / 2 :=
  ComputedBothMatchingWord.total_loss_lt_half beta a d n zeta hbeta houter hsingle hgate
