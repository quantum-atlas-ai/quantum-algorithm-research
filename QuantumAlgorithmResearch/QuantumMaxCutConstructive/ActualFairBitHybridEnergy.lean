import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectedHybridEnergy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteSamplingEnergy
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# Complete finite-tape expectation of the rational hybrid target

The actual squared-norm fallback returns the maximally mixed target. Every
other tape returns the hybrid target selected from the actual rational
interval weights. All tapes define physical density matrices. A constructed
common Gaussian/fair-bit coupling and its proved local energy estimate give
a literal average over all complete fair-bit tapes.

These are target densities before auxiliary random mixtures and gate
compilation. Feasible rational relaxation data, precision conditions and
natural-weight matching optimality on accepted tapes remain inputs. No
graph-input optimization or polynomial matching machine is claimed. The
singlet selector still ranges over the full finite matching family as a
specification; this density definition is not a polynomial-time producer.
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open MeasureTheory ProbabilityTheory

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFairBitHybridEnergy

open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open StarBoundsAndGramRounding BipartiteBirkhoffAndRoundingPerturbation
open CommonGaussianBitCoupling ActualGaussianSmallBall UniformGaussianBins
open ActualProjectedHybridEnergy ActualRationalRounding MatchingRelaxationRounding
open EndToEndQuantumApproximation FiniteSamplingEnergy

noncomputable section

/-- The two reference selectors use exactly the same score and tie rule. -/
theorem selectMaxBlochMatchingIndex_gram
    {V E I J : Type*} [DecidableEq V] [Fintype E] [Fintype I] [Fintype J]
    (w : E → ℝ) (src dst : E → V) (cand : J → List (V × V)) (j₀ : J)
    (g : V → EuclideanSpace ℝ I) (Z : Fin 3 → EuclideanSpace ℝ I) :
    selectMaxBlochMatchingIndex w src dst cand j₀ (gramRoundedBloch g Z) =
      selectMaxMatchingIndex w src dst cand j₀ g Z := rfl

/-- Target density on the complete finite tape. No failed tape is discarded. -/
def finiteHybridTargetDensity {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N)
    (b s : ℕ) (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : GraphMatchingIndex src dst) (bits : Reg (3 * n * b)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  if fallbackNeeded T N K hN b Bhat bits rho then globalSingletDensity [] else
    let upper := fun e => (projectionInterval T N K hN b Bhat bits xi s (src e) (dst e)).2
    let selected := positiveIntegerMatching src dst upper omega jSolver
    let sing := selectMaxSingletIndex (fun _ : E => 1) src dst
      (graphMatchingCandidate src dst) (emptyGraphMatchingIndex src dst)
    globalHybridDensity (projectedBloch T N K hN b Bhat bits)
      (graphMatchingCandidate src dst selected) (graphMatchingCandidate src dst sing)

/-- Physicality holds on every tape, for arbitrary solver outputs that are
valid matching indices; no optimality or good-event premise is needed. -/
theorem finiteHybridTargetDensity_physical
    {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (jSolver : GraphMatchingIndex src dst)
    (bits : Reg (3 * n * b)) :
    (finiteHybridTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver bits).PosSemidef ∧
      Matrix.trace (finiteHybridTargetDensity src dst T rho xi omega N K hN b s Bhat jSolver bits) = 1 := by
  unfold finiteHybridTargetDensity
  split_ifs
  · exact ⟨globalSingletDensity_posSemidef [], globalSingletDensity_trace_one [] (by simp [IsValidMatching, matchingVertices])⟩
  · exact globalHybridDensity_posSemidef_and_trace_one _
      (projectedBloch_unit T N K hN b Bhat bits) _ _
      (graphMatchingCandidate_isValid src dst hne _) (graphMatchingCandidate_isValid src dst hne _)

/-- No coupling, probability error, local comparison or physicality is an
input. The conclusion averages the same target on every actual fair tape,
including the executed maximally mixed fallback branch. Matching optimality
is required only on accepted tapes. -/
theorem fair_bits_r05_target_energy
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
            (src e) (dst e)).2 (beta / 100)) :
    let target := fun bits => finiteHybridTargetDensity src dst T (r05Radius n beta)
      (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) (jSolver bits) bits
    (∀ bits, (target bits).PosSemidef ∧ Matrix.trace (target bits) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : E => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        (148207 / 1562500 : ℝ) * (beta : ℝ) * Fintype.card E ≤
      (2 ^ (3 * n * b) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b),
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * target bits)).re := by
  intro target
  have hC := hfeasible.gram_posSemidef
  have hdiag (v : Fin n) : Cq v v = 1 := by
    have h := hfeasible.diagonal_one v
    change (Cq v v : ℝ) = 1 at h
    exact_mod_cast h
  have hbeta1 : beta ≤ 1 := by linarith
  have hbetaR : (0 : ℝ) < beta := by exact_mod_cast hbeta
  have hrho : 0 < r05Radius n beta := by
    unfold r05Radius
    have hnQ : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hsmall : 0 < beta / 100 := by positivity
  have hphysical (bits : Reg (3 * n * b)) :
      (target bits).PosSemidef ∧ Matrix.trace (target bits) = 1 :=
    finiteHybridTargetDensity_physical src dst hne T (r05Radius n beta)
      (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) (jSolver bits) bits
  obtain ⟨μ, hμ, hZ, hseed, hgood, hbad, _, haccuracy⟩ := exists_r05_rational_projection
    n hn Cq beta kappa T delta N K b L k hN hbeta hbeta_max hkappa hkappa1 hC hdiag hfloor
    hL hk hT hTlarge hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection
  letI : IsProbabilityMeasure μ := hμ
  let eps : ℝ := (176 / 15625 : ℝ) * (beta : ℝ) +
    (22 / 25 : ℝ) * ((56 / 625 : ℝ) * ((beta : ℝ) / 100) + (beta : ℝ) / 100)
  have heps : 0 ≤ eps := by dsimp [eps]; positivity
  have hlocal : ∀ sample ∈ projectionGood T N K b hN
      (relaxationGramVec (Cq.map (algebraMap ℚ ℝ))) (r05Radius n beta : ℝ),
      sampleQuantumHybridEnergy (fun _ : E => 1) src dst (graphMatchingCandidate src dst)
          (emptyGraphMatchingIndex src dst) (relaxationGramVec (Cq.map (algebraMap ℚ ℝ)))
          (gaussianMatrix sample) - eps * (∑ _e : E, (1 : ℝ)) ≤
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * target (fullSeed sample))).re := by
    intro sample hsamp
    have hpass := (haccuracy sample hsamp).1
    have hlocal := good_projection_hybrid_energy_bound Cq beta kappa L k hn hbeta hbeta1
      hkappa hkappa1 hC hdiag hfloor hL hk T (r05Radius n beta) (beta / 100) (beta / 100)
      (by linarith) hrho hsmall hsmall N K hN b s hprecision hkappaT hwidth_projection sample hsamp
      src dst hne hsimple (jSolver (fullSeed sample)) (hopt (fullSeed sample) hpass)
    have henergy := hlocal.2.2.2
    simp only [selectMaxBlochMatchingIndex_gram] at henergy
    dsimp only [target, finiteHybridTargetDensity]
    simp only [hpass, Bool.false_eq_true, ↓reduceIte]
    unfold sampleQuantumHybridEnergy sampleGlobalHybridDensity
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    dsimp only [eps]
    push_cast at henergy
    linarith only [henergy]
  have hmean := finite_seed_energy_of_coupling (fun _ : E => 1) (fun _ => by norm_num)
    src dst hne hsimple (Cq.map (algebraMap ℚ ℝ)) x hfeasible
    (ActualFairBitCoupling.fairBitMeasure (3 * n * b)) target
    (fun bits => (hphysical bits).1) (fun bits => (hphysical bits).2)
    μ gaussianMatrix fullSeed hZ hseed _ hgood eps ((37 / 500 : ℝ) * (beta : ℝ)) heps hbad hlocal
  unfold ActualFairBitCoupling.fairBitMeasure at hmean
  rw [fair_bits_expectation] at hmean
  refine ⟨hphysical, ?_⟩
  convert hmean using 1
  dsimp [eps]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualFairBitHybridEnergy
