import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualAllCoinFixedWord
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
open FixedGateExecution FiniteAlgorithmContract
open PhysicalGlobalState LocalMacroCompiler UPMMacroAssembly ActualPureHybridTarget
open ActualAllCoinFixedWord

-- Nonperfect and empty matchings use only actual unmatched wires.
example : unmatchedWires ([(0, 1)] : List (Fin 3 × Fin 3)) = [2] := by decide +kernel
example : unmatchedWires ([] : List (Fin 0 × Fin 0)) = [] := by decide +kernel

-- These arbitrary supplied codes test expansion/counting, not approximation.
-- One singleton and one pair have four one-qubit macros and one exact CNOT.
example : oneCount (upmSteps (fun _ _ => [.h, .x]) (fun _ _ => 1)
    (fun _ : Fin 3 => ![0, 0, 1]) [(0, 1)] 0 (fun i => Fin.elim0 i)) = 4 := by decide +kernel
example : (program (upmSteps (fun _ _ => [.h, .x]) (fun _ _ => 1)
    (fun _ : Fin 3 => ![0, 0, 1]) [(0, 1)] 0 (fun i => Fin.elim0 i))).length = 9 := by decide +kernel

example {n : ℕ} (codes : Codes n) (phases : Phases n) (vb : Fin n → Fin 3 → ℝ)
    (M : List (Fin n × Fin n)) (hM : IsValidMatching M) (d : ℕ) (single : Reg (n * d)) :
    Run 1 (targetCircuit (upmSteps codes phases vb M d single)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => 0)) =
      upmVector vb M d single := run_upmSteps codes phases vb M hM d single

example {n : ℕ} (codes : Codes n) (phases : Phases n)
    (hphases : ∀ w A, ‖phases w A‖ = 1) (vb : Fin n → Fin 3 → ℝ)
    (hv : ∀ v, ∑ k, vb v k ^ 2 = 1) (M : List (Fin n × Fin n)) (hM : IsValidMatching M)
    (d : ℕ) (single : Reg (n * d)) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hε : ∀ m : OneMacro n, Sum.inl m ∈ upmSteps codes phases vb M d single → error (.inl m) ≤ ζ) :
    let steps := upmSteps codes phases vb M d single
    ‖(steps.map phase).prod‖ = 1 ∧
      ‖toEuclidean_fromVec (FixedGateExecution.executeState (program steps) -
        (steps.map phase).prod • upmVector vb M d single)‖ ≤ 3 * (n : ℝ) * ζ :=
  upm_program_state_error codes phases hphases vb hv M hM d single ζ hζ hε

open ActualHybridOuterMixture ActualSingletonHybridEnergy ActualGaussianProjection
open ActualProjectionIntervals ConservativeMatchingRounding GeneralGraphStateRounding

-- Full actual four-block tape, including the original branch flags.
example {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (codes : Codes n) (phases : Phases n) (hphases : ∀ w A, ‖phases w A‖ = 1)
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d + n))
    (hf : fallbackNeeded T N K hN b Bhat
      ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).1 rho = false)
    (ho : (DyadicHybridMixture.mixCounted a
      ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).2.1).1 = true)
    (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hε : ∀ m : OneMacro n,
      Sum.inl m ∈ actualUPMSteps codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits →
        error (.inl m) ≤ ζ) :
    let steps := actualUPMSteps codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits
    ‖(steps.map phase).prod‖ = 1 ∧
      ‖toEuclidean_fromVec (executeState (program steps) - (steps.map phase).prod •
        allCoinVector src dst T rho xi omega N K hN b s Bhat jSolver a d bits)‖ ≤ 3 * (n : ℝ) * ζ :=
  actual_upm_word_error codes phases hphases src dst hne T rho xi omega N K hN b s Bhat jSolver a d
    bits hf ho ζ hζ hε

open PhysicalGlobalState MatchingAugmentedSDP WholeGraphMatchingEnergy FiniteSamplingEnergy
open BlockProductPure MatchedSingletonPreparation DyadicSingletonPreparation
open GeneralGraphStateRounding IndependentMatchingBridge ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open ActualBasisPreparation ActualHybridOuterMixture ActualSingletonHybridEnergy ActualAllCoinHybridEnergy
open ActualFairBitHybridEnergy GaussianPairModel EndToEndQuantumApproximation DyadicHybridMixture
open MatchingRelaxationRounding ActualRationalRounding StarBoundsAndGramRounding UniformGaussianBins

open FixedGateExecution UPMDensityError ActualPureHybridTarget


-- All three branches emit the same actual fixed alphabet. The full mean
-- requires local word errors, rather than a global output-fidelity premise.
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
    (a d : ℕ) (codes : Codes n) (phases : Phases n)
    (hphases : ∀ w A, ‖phases w A‖ = 1) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hε : ∀ bits (m : OneMacro n),
      Sum.inl m ∈ actualUPMSteps codes phases src dst T (r05Radius n beta) (beta / 100) (beta / 100)
        N K hN b s (rationalFactor Cq L k) jSolver a d bits → error (.inl m) ≤ ζ) :
    let word := allCoinWord codes phases src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      N K hN b s (rationalFactor Cq L k) jSolver a d
    (∀ bits, (executeDensity (word bits)).PosSemidef ∧ Matrix.trace (executeDensity (word bits)) = 1 ∧
      QueryCount (fixedCircuit (word bits)) = 0 ∧ GateCount (fixedCircuit (word bits)) = (word bits).length) ∧
    idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
      ((148207 / 1562500 : ℝ) * (beta : ℝ) + 1 / (2 ^ a : ℝ) +
        2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) + 6 * (n : ℝ) * ζ) * Fintype.card E ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * executeDensity (word bits))).re :=
  fair_bits_r05_local_word_energy hn src dst hne hsimple Cq x hfeasible
    beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge
    hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision jSolver hopt a d
    codes phases hphases ζ hζ hε

-- Canonical output bits parse back to the same selected actual word.
example {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (codes : Codes n) (phases : Phases n) (src dst : E → Fin n)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d + n)) :
    decodeWord n (allCoinOutput codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits) =
      some (allCoinWord codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits) ∧
    executeDensity (decodedWord n
      (allCoinOutput codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits)) =
      executeDensity (allCoinWord codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits) :=
  ⟨decode_allCoinOutput codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits,
    decoded_allCoinOutput codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits⟩
