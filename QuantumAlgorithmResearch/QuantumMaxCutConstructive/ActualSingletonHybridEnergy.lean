import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchedSingletonPreparation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualHybridOuterMixture
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Actual singleton coins in the complete hybrid target average

One flat fair-bit tape is split into main, outer and singleton blocks.
Every path is physical. The actual singleton conditional error is derived
from the executed product coins and the same positive-filtered matching,
then paid in the complete finite mean. Fallback/MATCH still use density
targets before their basis coins; gate and full-machine costs remain open.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualSingletonHybridEnergy
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualFairBitHybridEnergy
open EndToEndQuantumApproximation FiniteSamplingEnergy DyadicHybridMixture
open MatchingRelaxationRounding ActualRationalRounding RationalGramFactor
open StarBoundsAndGramRounding UniformGaussianBins ActualHybridOuterMixture
open MatchedSingletonPreparation

/-- Split consecutive blocks without supplying a product-law certificate. -/
def pairEquiv (p a : ℕ) : Reg (p + a) ≃ Reg p × Reg a :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin p) (Fin a) Bool)

def tripleEquiv (p a c : ℕ) : Reg (p + a + c) ≃ Reg p × Reg a × Reg c :=
  (pairEquiv (p + a) c).trans
    ((Equiv.prodCongr (pairEquiv p a) (Equiv.refl (Reg c))).trans
      (Equiv.prodAssoc (Reg p) (Reg a) (Reg c)))

noncomputable section

private theorem average_const {I : Type*} (a : ℕ) (A : Matrix I I ℂ) :
    fairBitAverageDensity a (fun _ : Reg a => A) = A := by
  unfold fairBitAverageDensity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simp

def singletonTargetDensity {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (jSolver : GraphMatchingIndex src dst)
    (main : Reg (3 * n * b)) (a : ℕ) (outer : Reg a) (d : ℕ) (single : Reg (n * d)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  if fallbackNeeded T N K hN b Bhat main rho then globalSingletDensity [] else
    if (mixCounted a outer).1 then
      let upper := fun e => (projectionInterval T N K hN b Bhat main xi s (src e) (dst e)).2
      matchedPath (projectedBloch T N K hN b Bhat main)
        (graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega jSolver)) d single
    else singletTarget src dst

theorem singletonTargetDensity_physical {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (jSolver : GraphMatchingIndex src dst)
    (main : Reg (3 * n * b)) (a : ℕ) (outer : Reg a) (d : ℕ) (single : Reg (n * d)) :
    (singletonTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver main a outer d single).PosSemidef ∧
      Matrix.trace (singletonTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver
        main a outer d single) = 1 := by
  unfold singletonTargetDensity
  split_ifs
  · exact ⟨globalSingletDensity_posSemidef [],
      globalSingletDensity_trace_one [] (by simp [IsValidMatching, matchingVertices])⟩
  · exact matchedPath_physical _ (projectedBloch_unit T N K hN b Bhat main) _
      (graphMatchingCandidate_isValid src dst hne _) d single
  · exact singletTarget_physical src dst hne

/-- The fallback and MATCH branches have zero singleton error. For UPM,
compare the same actual matching, with no optimality/error input. -/
theorem conditional_singleton_energy_error {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (jSolver : GraphMatchingIndex src dst)
    (main : Reg (3 * n * b)) (a : ℕ) (outer : Reg a) (d : ℕ) :
    |(Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        outerTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver main a outer)).re -
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        fairBitAverageDensity (n * d)
          (singletonTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver main a outer d))).re| ≤
      2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) * Fintype.card E := by
  have hsingle : singletonTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver
      main a outer d = (fun single : Reg (n * d) =>
        if fallbackNeeded T N K hN b Bhat main rho then globalSingletDensity [] else
          if (mixCounted a outer).1 then
            let upper := fun e => (projectionInterval T N K hN b Bhat main xi s (src e) (dst e)).2
            matchedPath (projectedBloch T N K hN b Bhat main)
              (graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega jSolver)) d single
          else singletTarget src dst) := rfl
  rw [hsingle]
  unfold outerTargetDensity
  by_cases hf : fallbackNeeded T N K hN b Bhat main rho = true
  · simp only [hf, ↓reduceIte, average_const, sub_self, abs_zero]
    positivity
  · by_cases ho : (mixCounted a outer).1 = true
    · simp only [hf, ho, branchDensity, ↓reduceIte]
      exact actual_matching_singleton_energy_error src dst hne T xi omega N K hN b s Bhat main jSolver d
    · simpa [hf, ho, branchDensity, average_const] using
        (show (0 : ℝ) ≤ 2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) * Fintype.card E by positivity)

/-- Three finite sums are the literal average over all three complete tapes. -/
theorem triple_average_energy {I : Type*} [Fintype I]
    (H : Matrix I I ℂ) (p a c : ℕ) (out : Reg p → Reg a → Reg c → Matrix I I ℂ) :
    (2 ^ (p + a) : ℝ)⁻¹ * ∑ st : Reg p × Reg a,
      (Matrix.trace (H * fairBitAverageDensity c (out st.1 st.2))).re =
    (2 ^ (p + a + c) : ℝ)⁻¹ * ∑ tapes : Reg p × Reg a × Reg c,
      (Matrix.trace (H * out tapes.1 tapes.2.1 tapes.2.2)).re := by
  simp_rw [fairBitAverageDensity_energy]
  simp only [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [pow_add, _root_.mul_inv_rev]
  ring

/-- Transfer the existing two-tape mean to the actual singleton output;
the conditional loss is proved above, rather than supplied as data. -/
theorem joint_singleton_energy_of_outer_bound {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ) (lower : ℝ)
    (houter : lower ≤ (2 ^ (3 * n * b + a) : ℝ)⁻¹ * ∑ tapes : Reg (3 * n * b) × Reg a,
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        outerTargetDensity src dst T rho xi omega N K hN b s Bhat
          (jSolver tapes.1) tapes.1 a tapes.2)).re) :
    lower - 2 * (n : ℝ) * (1 / (2 ^ d : ℝ)) * Fintype.card E ≤
      (2 ^ (3 * n * b + a + n * d) : ℝ)⁻¹ *
        ∑ tapes : Reg (3 * n * b) × Reg a × Reg (n * d),
          (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
            singletonTargetDensity src dst T rho xi omega N K hN b s Bhat
              (jSolver tapes.1) tapes.1 a tapes.2.1 d tapes.2.2)).re := by
  let out := fun main outer single => singletonTargetDensity src dst T rho xi omega N K hN b s Bhat
    (jSolver main) main a outer d single
  rw [← triple_average_energy (globalGraphHamiltonian (fun _ : E => 1) src dst)
    (3 * n * b) a (n * d) out]
  have he (tapes : Reg (3 * n * b) × Reg a) := conditional_singleton_energy_error
    src dst hne T rho xi omega N K hN b s Bhat (jSolver tapes.1) tapes.1 a tapes.2 d
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Reg (3 * n * b) × Reg a)))
    (fun tapes _ => (abs_le.mp (he tapes)).2)
  have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (2 ^ (3 * n * b + a) : ℝ)⁻¹ by positivity)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at hm
  push_cast at hm
  have hD : (2 ^ (3 * n * b + a) : ℝ) ≠ 0 := by positivity
  have hcount : (2 ^ (3 * n * b) : ℝ) * 2 ^ a = 2 ^ (3 * n * b + a) := (pow_add _ _ _).symm
  have hnormalize : (2 ^ (3 * n * b + a) : ℝ)⁻¹ *
      ((2 ^ (3 * n * b) * 2 ^ a : ℝ) * (2 * n * (1 / (2 ^ d : ℝ)) * Fintype.card E)) =
        2 * n * (1 / (2 ^ d : ℝ)) * Fintype.card E := by rw [hcount]; field_simp
  rw [mul_sub, hnormalize] at hm
  dsimp only [out]
  linarith

/-- One flat tape in main/outer/singleton order. The actual source needs
no product-law or independently supplied auxiliary distribution. -/
def flatTargetDensity {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  let tapes := tripleEquiv (3 * n * b) a (n * d) bits
  singletonTargetDensity src dst T rho xi omega N K hN b s Bhat
    (jSolver tapes.1) tapes.1 a tapes.2.1 d tapes.2.2

theorem flatTargetDensity_physical {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d)) :
    (flatTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d bits).PosSemidef ∧
      Matrix.trace (flatTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver a d bits) = 1 := by
  exact singletonTargetDensity_physical src dst hne T rho xi omega N K hN b s Bhat _ _ a _ d _

/-- Complete flat-tape mean through the actual singleton coins. The main
mean and conditional errors are derived. This remains a density target
before fallback/MATCH basis coins, selected-pair purity and gate output. -/
theorem fair_bits_r05_singleton_energy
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
    let out := flatTargetDensity src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      N K hN b s (rationalFactor Cq L k) jSolver a d
    (∀ bits, (out bits).PosSemidef ∧ Matrix.trace (out bits) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        ((148207 / 1562500 : ℝ) * (beta : ℝ) + 1 / (2 ^ a : ℝ) +
          2 * (n : ℝ) * (1 / (2 ^ d : ℝ))) * Fintype.card E ≤
      (2 ^ (3 * n * b + a + n * d) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d),
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * out bits)).re := by
  intro out
  have houter := fair_bits_r05_outer_energy hn src dst hne hsimple Cq x hfeasible
    beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge
    hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision jSolver hopt a
  have hjoint := joint_singleton_energy_of_outer_bound src dst hne T (r05Radius n beta)
    (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) jSolver a d
    (idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
      ((148207 / 1562500 : ℝ) * (beta : ℝ) + 1 / (2 ^ a : ℝ)) * Fintype.card E) houter.2
  have hsum := (tripleEquiv (3 * n * b) a (n * d)).sum_comp
    (fun tapes => (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
      singletonTargetDensity src dst T (r05Radius n beta) (beta / 100) (beta / 100)
        N K hN b s (rationalFactor Cq L k) (jSolver tapes.1) tapes.1 a tapes.2.1 d tapes.2.2)).re)
  refine ⟨fun bits => flatTargetDensity_physical src dst hne T (r05Radius n beta)
    (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) jSolver a d bits, ?_⟩
  change _ ≤ (2 ^ (3 * n * b + a + n * d) : ℝ)⁻¹ *
    ∑ bits : Reg (3 * n * b + a + n * d),
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        flatTargetDensity src dst T (r05Radius n beta) (beta / 100) (beta / 100)
          N K hN b s (rationalFactor Cq L k) jSolver a d bits)).re
  unfold flatTargetDensity
  rw [hsum]
  convert hjoint using 1
  ring

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualSingletonHybridEnergy
