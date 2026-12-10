import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualBasisPreparation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualSingletonHybridEnergy
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
open Qatlib.Papers.LatentPQCTran26.MainResults.ActualWarmRoute
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # All finite fair-bit blocks in one hybrid target

The final n bits supply the actual computational-basis coins shared by the
mutually exclusive fallback and MATCH branches. Conditional averaging is
exact, so the complete flat-tape energy bound has no additional loss.
Finite gate synthesis and graph-input producer/decoder costs remain open.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualAllCoinHybridEnergy
open PhysicalGlobalState MatchingAugmentedSDP FiniteSamplingEnergy ActualBasisPreparation
open GaussianPairModel WholeGraphMatchingEnergy GeneralGraphStateRounding IndependentMatchingBridge
open ActualGaussianProjection ActualProjectionIntervals DyadicHybridMixture ConservativeMatchingRounding
open ActualFairBitHybridEnergy ActualHybridOuterMixture ActualSingletonHybridEnergy
open EndToEndQuantumApproximation MatchingRelaxationRounding ActualRationalRounding
open RationalGramFactor StarBoundsAndGramRounding UniformGaussianBins

noncomputable section

private theorem average_const {I : Type*} (a : ℕ) (A : Matrix I I ℂ) :
    fairBitAverageDensity a (fun _ : Reg a => A) = A := by
  unfold fairBitAverageDensity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simp

def singletTapeTarget {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (basis : Reg n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  singletPath (graphMatchingCandidate src dst
    (selectMaxSingletIndex (fun _ : E => 1) src dst (graphMatchingCandidate src dst)
      (emptyGraphMatchingIndex src dst))) basis

theorem average_singletTapeTarget {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) :
    fairBitAverageDensity n (singletTapeTarget src dst) = singletTarget src dst := by
  exact average_singletPath _

def allCoinTargetDensity {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (prior : Reg (3 * n * b + a + n * d)) (basis : Reg n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  let tapes := tripleEquiv (3 * n * b) a (n * d) prior
  if fallbackNeeded T N K hN b Bhat tapes.1 rho then basisPath basis else
    if (mixCounted a tapes.2.1).1 then
      flatTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d prior
    else singletTapeTarget src dst basis

theorem allCoinTargetDensity_physical {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (prior : Reg (3 * n * b + a + n * d)) (basis : Reg n) :
    (allCoinTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d prior basis).PosSemidef ∧
      Matrix.trace (allCoinTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver
        a d prior basis) = 1 := by
  dsimp only [allCoinTargetDensity]
  split_ifs
  · exact basisPath_physical basis
  · exact flatTargetDensity_physical src dst hne T rho xi omega N K hN b s Bhat jSolver a d prior
  · exact singletPath_physical _ (graphMatchingCandidate_isValid src dst hne _) basis

/-- Actual basis coins remove the remaining maximally mixed branch targets
with exactly zero conditional density error, including failed main tapes. -/
theorem average_allCoinTargetDensity {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (prior : Reg (3 * n * b + a + n * d)) :
    fairBitAverageDensity n
      (allCoinTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d prior) =
      flatTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d prior := by
  let tapes := tripleEquiv (3 * n * b) a (n * d) prior
  have hout : allCoinTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d prior =
      (fun basis : Reg n => if fallbackNeeded T N K hN b Bhat tapes.1 rho then basisPath basis else
        if (mixCounted a tapes.2.1).1 then
          flatTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d prior
        else singletTapeTarget src dst basis) := rfl
  have hflat : flatTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d prior =
      singletonTargetDensity src dst T rho xi omega N K hN b s Bhat (jSolver tapes.1)
        tapes.1 a tapes.2.1 d tapes.2.2 := rfl
  rw [hout, hflat]
  by_cases hf : fallbackNeeded T N K hN b Bhat tapes.1 rho = true
  · simp only [singletonTargetDensity, hf, ↓reduceIte, average_basisPath, globalSingletDensity]
  · by_cases ho : (mixCounted a tapes.2.1).1 = true
    · simp only [singletonTargetDensity, hf, ho, Bool.false_eq_true, ↓reduceIte, average_const]
    · simp only [singletonTargetDensity, hf, ho, Bool.false_eq_true, ↓reduceIte,
        average_singletTapeTarget]

def allCoinFlatTarget {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d + n)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  let tapes := pairEquiv (3 * n * b + a + n * d) n bits
  allCoinTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d tapes.1 tapes.2

theorem allCoinFlatTarget_physical {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d + n)) :
    (allCoinFlatTarget src dst T rho xi omega N K hN b s Bhat jSolver a d bits).PosSemidef ∧
      Matrix.trace (allCoinFlatTarget src dst T rho xi omega N K hN b s Bhat jSolver a d bits) = 1 := by
  exact allCoinTargetDensity_physical src dst hne T rho xi omega N K hN b s Bhat jSolver a d _ _

/-- The added basis block contributes no energy loss and no conditioning. -/
theorem allCoin_mean_energy_eq {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ) :
    (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        allCoinFlatTarget src dst T rho xi omega N K hN b s Bhat jSolver a d bits)).re =
    (2 ^ (3 * n * b + a + n * d) : ℝ)⁻¹ * ∑ prior : Reg (3 * n * b + a + n * d),
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        flatTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d prior)).re := by
  have hsum := (pairEquiv (3 * n * b + a + n * d) n).sum_comp
    (fun tapes => (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
      allCoinTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d tapes.1 tapes.2)).re)
  unfold allCoinFlatTarget
  rw [hsum]
  rw [← fairBitAverageDensity_joint_energy (globalGraphHamiltonian (fun _ : E => 1) src dst)
    (3 * n * b + a + n * d) n]
  simp_rw [average_allCoinTargetDensity]

/-- The complete fixed-length fair-bit target mean through all coin blocks.
No conditional distribution, basis-average or local-error certificate is
supplied. This is still before the finite gate/producer machine. -/
theorem fair_bits_r05_all_coin_energy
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
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * out bits)).re := by
  intro out
  have hprior := fair_bits_r05_singleton_energy hn src dst hne hsimple Cq x hfeasible
    beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge
    hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision jSolver hopt a d
  refine ⟨fun bits => allCoinFlatTarget_physical src dst hne T (r05Radius n beta)
    (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) jSolver a d bits, ?_⟩
  change _ ≤ (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ *
    ∑ bits : Reg (3 * n * b + a + n * d + n),
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        allCoinFlatTarget src dst T (r05Radius n beta) (beta / 100) (beta / 100)
          N K hN b s (rationalFactor Cq L k) jSolver a d bits)).re
  rw [allCoin_mean_energy_eq]
  exact hprior.2

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualAllCoinHybridEnergy
