import QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroAssembly
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFixedWordHybridEnergy
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # One actual fixed word on every complete source tape

Fallback and MATCH use their exact existing finite words. UPM flattens the
assembled local macro words. A uniform local projective error gives a derived
whole-output error on all tapes; no global fidelity certificate is supplied.
Selecting and certifying numerical words and paying classical machine costs
remain open obligations.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualAllCoinFixedWord
open FixedGateExecution FixedBasisPreparation FixedSingletPreparation
open LocalMacroCompiler UPMMacroAssembly ActualPureHybridTarget ActualBasisPreparation
open ActualHybridOuterMixture ActualSingletonHybridEnergy ActualGaussianProjection
open GeneralGraphStateRounding EndToEndQuantumApproximation FiniteAlgorithmContract

noncomputable section

section Source
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
variable (codes : Codes n) (phases : Phases n) (src dst : E → Fin n)
variable (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
variable (Bhat : Matrix (Fin n) (Fin n) ℚ)
variable (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)

def allCoinWord (bits : Reg (3 * n * b + a + n * d + n)) : List (LocalGate n) :=
  let tapes := pairEquiv (3 * n * b + a + n * d) n bits
  let seeds := tripleEquiv (3 * n * b) a (n * d) tapes.1
  if fallbackNeeded T N K hN b Bhat seeds.1 rho then basisWord tapes.2 else
    if (DyadicHybridMixture.mixCounted a seeds.2.1).1 then
      program (actualUPMSteps codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits)
    else singletWord tapes.2 (graphMatchingCandidate src dst
      (selectMaxSingletIndex (fun _ : E => 1) src dst (graphMatchingCandidate src dst)
        (emptyGraphMatchingIndex src dst)))

def allCoinPhase (bits : Reg (3 * n * b + a + n * d + n)) : ℂ :=
  let tapes := pairEquiv (3 * n * b + a + n * d) n bits
  let seeds := tripleEquiv (3 * n * b) a (n * d) tapes.1
  if fallbackNeeded T N K hN b Bhat seeds.1 rho then 1 else
    if (DyadicHybridMixture.mixCounted a seeds.2.1).1 then
      ((actualUPMSteps codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits).map phase).prod
    else 1

theorem allCoin_word_error (hphases : ∀ w A, ‖phases w A‖ = 1)
    (hne : ∀ e, src e ≠ dst e) (bits : Reg (3 * n * b + a + n * d + n))
    (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hε : ∀ m : OneMacro n,
      Sum.inl m ∈ actualUPMSteps codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits →
        error (.inl m) ≤ ζ) :
    ‖allCoinPhase codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits‖ = 1 ∧
      ‖toEuclidean_fromVec
        (executeState (allCoinWord codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits) -
          allCoinPhase codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits •
            allCoinVector src dst T rho xi omega N K hN b s Bhat jSolver a d bits)‖ ≤ 3 * (n : ℝ) * ζ := by
  have hzero : 0 ≤ 3 * (n : ℝ) * ζ := by positivity
  by_cases hf : fallbackNeeded T N K hN b Bhat ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).1 rho = true
  · simp only [allCoinWord, allCoinPhase, allCoinVector, hf, ↓reduceIte, norm_one, one_smul, true_and]
    rw [executeState_basisWord]
    have hk : Qatlib.Foundations.PureStateMath.Ket (labelEquiv n (pairEquiv (3 * n * b + a + n * d) n bits).2) = Pi.single (labelEquiv n (pairEquiv (3 * n * b + a + n * d) n bits).2) 1 := by
      funext x
      simp [Qatlib.Foundations.PureStateMath.Ket, Pi.single_apply]
    rw [hk, sub_self]
    simpa only [show toEuclidean_fromVec (0 : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) = 0 from rfl, norm_zero] using hzero
  · have hfalse : fallbackNeeded T N K hN b Bhat ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).1 rho = false := Bool.eq_false_iff.mpr hf
    by_cases ho : (DyadicHybridMixture.mixCounted a ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).2.1).1 = true
    · simp only [allCoinWord, allCoinPhase, hfalse, ho, Bool.false_eq_true, ↓reduceIte]
      exact actual_upm_word_error codes phases hphases src dst hne T rho xi omega N K hN b s
        Bhat jSolver a d bits hfalse ho ζ hζ hε
    · simp only [allCoinWord, allCoinPhase, allCoinVector, hfalse, ho, Bool.false_eq_true,
        ↓reduceIte, norm_one, one_smul, true_and]
      rw [executeState_singletWord _ _ (graphMatchingCandidate_isValid src dst hne _), sub_self]
      simpa only [show toEuclidean_fromVec (0 : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) = 0 from rfl, norm_zero] using hzero

/-- Canonical output bits of the selected actual word; this is not a paid TM0 emitter. -/
def allCoinOutput (bits : Reg (3 * n * b + a + n * d + n)) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (allCoinWord codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits)

theorem decode_allCoinOutput (bits : Reg (3 * n * b + a + n * d + n)) :
    decodeWord n (allCoinOutput codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits) =
      some (allCoinWord codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits) :=
  decodeWord_wordBits _

theorem decoded_allCoinOutput (bits : Reg (3 * n * b + a + n * d + n)) :
    executeDensity (decodedWord n
      (allCoinOutput codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits)) =
      executeDensity (allCoinWord codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits) := by
  simp only [decodedWord, decode_allCoinOutput, Option.getD_some]

theorem allCoinOutput_length (bits : Reg (3 * n * b + a + n * d + n)) :
    (allCoinOutput codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits).length ≤
      (4 * n + 19) * (allCoinWord codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits).length + 1 :=
  wordBits_length_le _

end Source
open PhysicalGlobalState MatchingAugmentedSDP WholeGraphMatchingEnergy FiniteSamplingEnergy
open BlockProductPure MatchedSingletonPreparation DyadicSingletonPreparation
open GeneralGraphStateRounding IndependentMatchingBridge ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open ActualBasisPreparation ActualHybridOuterMixture ActualSingletonHybridEnergy ActualAllCoinHybridEnergy
open ActualFairBitHybridEnergy GaussianPairModel EndToEndQuantumApproximation DyadicHybridMixture
open MatchingRelaxationRounding ActualRationalRounding StarBoundsAndGramRounding UniformGaussianBins

open FixedGateExecution UPMDensityError ActualPureHybridTarget


theorem fair_bits_r05_local_word_energy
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
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * executeDensity (word bits))).re := by
  intro word
  have he bits := allCoin_word_error codes phases src dst T (r05Radius n beta) (beta / 100) (beta / 100)
    N K hN b s (rationalFactor Cq L k) jSolver a d hphases hne bits ζ hζ (hε bits)
  have h := ActualFixedWordHybridEnergy.fair_bits_r05_fixed_word_energy
    hn src dst hne hsimple Cq x hfeasible beta kappa T delta N K b L k s hN hbeta hbeta_max
    hkappa hkappa1 hfloor hL hk hT hTlarge hK hdelta hwidth hdelta_upper hbits hkappaT
    hwidth_projection hprecision jSolver hopt a d word
    (allCoinPhase codes phases src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      N K hN b s (rationalFactor Cq L k) jSolver a d)
    (fun bits => (he bits).1) (3 * (n : ℝ) * ζ) (fun bits => (he bits).2)
  simpa only [show 2 * (3 * (n : ℝ) * ζ) = 6 * (n : ℝ) * ζ from by ring] using h

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualAllCoinFixedWord
