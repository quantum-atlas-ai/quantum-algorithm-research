import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicHybridMixture
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFairBitHybridEnergy
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# Actual auxiliary outer coin for the rational hybrid target

The auxiliary tape drives the actual two-category decoder. Main-tape
fallbacks remain the maximally mixed target; accepted tapes choose the
actual UPM or singlet target. Conditional averaging incurs at most `2^-a*m`
Hamiltonian error, derived from the real Boolean fibers and physical range.
The two branch targets are still mixed densities before singleton coins,
fallback basis coins and gate compilation.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualHybridOuterMixture

open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualFairBitHybridEnergy
open EndToEndQuantumApproximation FiniteSamplingEnergy DyadicHybridMixture
open MatchingRelaxationRounding ActualRationalRounding RationalGramFactor
open StarBoundsAndGramRounding UniformGaussianBins

noncomputable section

def upmTarget {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (jSolver : GraphMatchingIndex src dst)
    (bits : Reg (3 * n * b)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  let upper := fun e => (projectionInterval T N K hN b Bhat bits xi s (src e) (dst e)).2
  globalUPMDensity (projectedBloch T N K hN b Bhat bits)
    (graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega jSolver))

def singletTarget {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  globalSingletDensity (graphMatchingCandidate src dst
    (selectMaxSingletIndex (fun _ : E => 1) src dst (graphMatchingCandidate src dst)
      (emptyGraphMatchingIndex src dst)))

def outerTargetDensity {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (jSolver : GraphMatchingIndex src dst)
    (bits : Reg (3 * n * b)) (a : ℕ) (aux : Reg a) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  if fallbackNeeded T N K hN b Bhat bits rho then globalSingletDensity [] else
    branchDensity a (upmTarget src dst T xi omega N K hN b s Bhat jSolver bits)
      (singletTarget src dst) aux

theorem finiteHybridTargetDensity_eq {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (jSolver : GraphMatchingIndex src dst)
    (bits : Reg (3 * n * b)) :
    finiteHybridTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver bits =
      if fallbackNeeded T N K hN b Bhat bits rho then globalSingletDensity [] else
        (22 / 25 : ℝ) • upmTarget src dst T xi omega N K hN b s Bhat jSolver bits +
          (3 / 25 : ℝ) • singletTarget src dst := by
  simp only [finiteHybridTargetDensity, upmTarget, singletTarget, globalHybridDensity,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  norm_num

theorem upmTarget_physical {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (jSolver : GraphMatchingIndex src dst)
    (bits : Reg (3 * n * b)) :
    (upmTarget src dst T xi omega N K hN b s Bhat jSolver bits).PosSemidef ∧
      Matrix.trace (upmTarget src dst T xi omega N K hN b s Bhat jSolver bits) = 1 := by
  exact ⟨globalUPMDensity_posSemidef _ (projectedBloch_unit T N K hN b Bhat bits) _,
    globalUPMDensity_trace_one _ (projectedBloch_unit T N K hN b Bhat bits) _
      (graphMatchingCandidate_isValid src dst hne _)⟩

theorem singletTarget_physical {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e) :
    (singletTarget src dst).PosSemidef ∧ Matrix.trace (singletTarget src dst) = 1 :=
  ⟨globalSingletDensity_posSemidef _,
    globalSingletDensity_trace_one _ (graphMatchingCandidate_isValid src dst hne _)⟩

/-- Every branch of both actual tapes is physical, without optimality. -/
theorem outerTargetDensity_physical {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (jSolver : GraphMatchingIndex src dst)
    (bits : Reg (3 * n * b)) (a : ℕ) (aux : Reg a) :
    (outerTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver bits a aux).PosSemidef ∧
      Matrix.trace (outerTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver bits a aux) = 1 := by
  unfold outerTargetDensity
  split_ifs
  · exact ⟨globalSingletDensity_posSemidef [],
      globalSingletDensity_trace_one [] (by simp [IsValidMatching, matchingVertices])⟩
  · unfold branchDensity
    split_ifs
    · exact upmTarget_physical src dst hne T xi omega N K hN b s Bhat jSolver bits
    · exact singletTarget_physical src dst hne

/-- The error is a conclusion for actual main/auxiliary tapes. The physical
Hamiltonian range supplies the branch bounds. A fallback has zero error. -/
theorem conditional_outer_energy_error {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (jSolver : GraphMatchingIndex src dst)
    (bits : Reg (3 * n * b)) (a : ℕ) :
    |(Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        finiteHybridTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver bits)).re -
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        fairBitAverageDensity a
          (outerTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver bits a))).re| ≤
      (1 / (2 ^ a : ℝ)) * Fintype.card E := by
  rw [finiteHybridTargetDensity_eq]
  have hout : outerTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver bits a =
      (fun aux : Reg a => if fallbackNeeded T N K hN b Bhat bits rho then globalSingletDensity [] else
        branchDensity a (upmTarget src dst T xi omega N K hN b s Bhat jSolver bits)
          (singletTarget src dst) aux) := rfl
  rw [hout]
  by_cases hf : fallbackNeeded T N K hN b Bhat bits rho = true
  · simp only [hf, ↓reduceIte]
    have he : fairBitAverageDensity a (fun _ : Reg a =>
        (globalSingletDensity [] : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) =
        globalSingletDensity [] := by
      unfold fairBitAverageDensity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      simp
    rw [he, sub_self, abs_zero]
    positivity
  · simp only [hf, Bool.false_eq_true, ite_false]
    have hu := upmTarget_physical src dst hne T xi omega N K hN b s Bhat jSolver bits
    have hs := singletTarget_physical src dst hne
    have hUb := graph_density_energy_bounds (fun _ : E => 1) (fun _ => by norm_num)
      src dst hne _ hu.1 hu.2
    have hSb := graph_density_energy_bounds (fun _ : E => 1) (fun _ => by norm_num)
      src dst hne _ hs.1 hs.2
    have h := branch_average_energy_error (globalGraphHamiltonian (fun _ : E => 1) src dst)
      (upmTarget src dst T xi omega N K hN b s Bhat jSolver bits) (singletTarget src dst) a
      (∑ _e : E, (1 : ℝ)) hUb.1 hUb.2 hSb.1 hSb.2
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h

/-- Transfer an already proved main-target lower bound to the literal joint
average. The conditional loss itself is proved by the actual outer decoder. -/
theorem joint_outer_energy_of_main_bound {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a : ℕ) (lower : ℝ)
    (hmain : lower ≤ (2 ^ (3 * n * b) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b),
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        finiteHybridTargetDensity src dst T rho xi omega N K hN b s Bhat (jSolver bits) bits)).re) :
    lower - (1 / (2 ^ a : ℝ)) * Fintype.card E ≤
      (2 ^ (3 * n * b + a) : ℝ)⁻¹ *
        ∑ tapes : Reg (3 * n * b) × Reg a,
          (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
            outerTargetDensity src dst T rho xi omega N K hN b s Bhat
              (jSolver tapes.1) tapes.1 a tapes.2)).re := by
  let out := fun bits aux => outerTargetDensity src dst T rho xi omega N K hN b s Bhat
    (jSolver bits) bits a aux
  rw [← fairBitAverageDensity_joint_energy (globalGraphHamiltonian (fun _ : E => 1) src dst)
    (3 * n * b) a out]
  have he (bits : Reg (3 * n * b)) := conditional_outer_energy_error
    src dst hne T rho xi omega N K hN b s Bhat (jSolver bits) bits a
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Reg (3 * n * b))))
    (fun bits _ => (abs_le.mp (he bits)).2)
  have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (2 ^ (3 * n * b) : ℝ)⁻¹ by positivity)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at hm
  push_cast at hm
  have hD : (2 ^ (3 * n * b) : ℝ) ≠ 0 := by positivity
  have hnormalize : (2 ^ (3 * n * b) : ℝ)⁻¹ *
      ((2 ^ (3 * n * b) : ℝ) * ((1 / (2 ^ a : ℝ)) * Fintype.card E)) =
        (1 / (2 ^ a : ℝ)) * Fintype.card E := by field_simp
  rw [mul_sub, hnormalize] at hm
  dsimp only [out]
  linarith

/-- Actual complete main and outer-coin tapes: coupling, local errors,
physicality and conditional mixture accuracy are all conclusions. Branch
UPM/singlet densities still precede singleton/fallback basis coins and gates. -/
theorem fair_bits_r05_outer_energy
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
    (a : ℕ) :
    let out := fun tapes : Reg (3 * n * b) × Reg a =>
      outerTargetDensity src dst T (r05Radius n beta) (beta / 100) (beta / 100)
        N K hN b s (rationalFactor Cq L k) (jSolver tapes.1) tapes.1 a tapes.2
    (∀ tapes, (out tapes).PosSemidef ∧ Matrix.trace (out tapes) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        ((148207 / 1562500 : ℝ) * (beta : ℝ) + 1 / (2 ^ a : ℝ)) * Fintype.card E ≤
      (2 ^ (3 * n * b + a) : ℝ)⁻¹ * ∑ tapes : Reg (3 * n * b) × Reg a,
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * out tapes)).re := by
  intro out
  have hmain := fair_bits_r05_target_energy hn src dst hne hsimple Cq x hfeasible
    beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge
    hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision jSolver hopt
  have hjoint := joint_outer_energy_of_main_bound src dst hne T (r05Radius n beta)
    (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) jSolver a
    (idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
      (148207 / 1562500 : ℝ) * (beta : ℝ) * Fintype.card E) hmain.2
  refine ⟨fun tapes => outerTargetDensity_physical src dst hne T (r05Radius n beta)
    (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k)
    (jSolver tapes.1) tapes.1 a tapes.2, ?_⟩
  convert hjoint using 1
  ring

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualHybridOuterMixture
