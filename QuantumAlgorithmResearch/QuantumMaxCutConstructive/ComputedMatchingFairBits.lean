import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConstructiveApproximateMatching
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualAllCoinHybridEnergy
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# Computed bounded matching on the complete finite fair-bit tape

The actual conservative matcher is computed from the executed intervals on
every main tape. Its ratio loss is propagated through the existing common
Gaussian coupling and all auxiliary coin blocks. No matching, optimality,
ratio, coupling, or desired local energy certificate is a theorem input.
Feasible relaxation data, numerical precision and the singlet specification
remain; no graph-input runtime theorem is asserted.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ComputedMatchingFairBits
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open StarBoundsAndGramRounding BipartiteBirkhoffAndRoundingPerturbation
open CommonGaussianBitCoupling ActualGaussianSmallBall UniformGaussianBins
open ActualProjectedHybridEnergy ActualRationalRounding MatchingRelaxationRounding
open EndToEndQuantumApproximation FiniteSamplingEnergy
open ActualFairBitHybridEnergy ActualHybridOuterMixture ActualSingletonHybridEnergy ActualAllCoinHybridEnergy
open MatchedSingletonPreparation DyadicSingletonPreparation DyadicHybridMixture
open BoundedMatchingSearch ConstructiveMatchingRatio ApproximateMatchingRounding

/-- Computable matching on every main tape, including eventual fallback tapes. -/
def tapeMatching {n m : ℕ} (src dst : Fin m → Fin n) (T xi omega : ℚ)
    (N K : ℕ) (hN : 0 < N) (b s : ℕ) (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (ell : ℕ) (bits : Reg (3 * n * b)) : GraphMatchingIndex src dst :=
  solveConservative src dst
    (fun e => (projectionInterval T N K hN b Bhat bits xi s (src e) (dst e)).2) omega ell

noncomputable section


/-- Same-sample Gaussian comparison with the computed matcher and its explicit ratio loss. -/
theorem good_projection_hybrid_energy_bound
    {n : ℕ} (Cq : Matrix (Fin n) (Fin n) ℚ) (beta kappa : ℚ) (L k : ℕ)
    (hn : 2 ≤ n) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
    (hkappa : 0 < kappa) (hkappa1 : kappa ≤ 1)
    (hC : (Cq.map (algebraMap ℚ ℝ)).PosSemidef) (hdiag : ∀ v, Cq v v = 1)
    (hfloor : (Cq.map (algebraMap ℚ ℝ) - (beta : ℝ) • 1).PosSemidef)
    (hL : 4 * (n : ℝ) ^ 2 / ((beta : ℝ) * (kappa : ℝ)) ≤ (L : ℝ))
    (hk : (n : ℝ) / (2 : ℝ) ^ k ≤ (kappa : ℝ) / (4 * (n : ℝ)))
    (T rho xi omega : ℚ) (hT : 0 < T) (hrho : 0 < rho)
    (hxi : 0 < xi) (homega : 0 < omega)
    (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (hprecision : projectionRange n T / (2 : ℚ) ^ s ≤ xi * rho / 8)
    (hkappaT : (kappa : ℝ) * (T : ℝ) ≤ (beta : ℝ) * (rho : ℝ) / (1000 * n))
    (hwidth : uniformWidth T N ≤ (beta : ℝ) * (rho : ℝ) / (10000 * n))
    (sample : SampleSpace n b)
    (hgood : sample ∈ projectionGood T N K b hN
      (MatchingRelaxationRounding.relaxationGramVec (Cq.map (algebraMap ℚ ℝ))) (rho : ℝ))
    {m : ℕ}
    (src dst : Fin m → Fin n) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (ell : ℕ) :
    let idealBloch := gramRoundedBloch
      (MatchingRelaxationRounding.relaxationGramVec (Cq.map (algebraMap ℚ ℝ))) (gaussianMatrix sample)
    let actualBloch := projectedBloch T N K hN b (rationalFactor Cq L k) (fullSeed sample)
    let cand := graphMatchingCandidate src dst
    let j₀ := emptyGraphMatchingIndex src dst
    let jExact := selectMaxBlochMatchingIndex (fun _ : Fin m => 1) src dst cand j₀ idealBloch
    let jSing := EndToEndQuantumApproximation.selectMaxSingletIndex (fun _ : Fin m => 1) src dst cand j₀
    let upper := fun e =>
      (projectionInterval T N K hN b (rationalFactor Cq L k) (fullSeed sample) xi s
        (src e) (dst e)).2
    let jSelected := positiveIntegerMatching src dst upper omega (tapeMatching src dst T xi omega N K hN b s (rationalFactor Cq L k) ell (fullSeed sample))
    let ideal := globalHybridDensity idealBloch (cand jExact) (cand jSing)
    let actual := globalHybridDensity actualBloch (cand jSelected) (cand jSing)
    fallbackNeeded T N K hN b (rationalFactor Cq L k) (fullSeed sample) rho = false ∧
      (ideal.PosSemidef ∧ Matrix.trace ideal = 1) ∧
      (actual.PosSemidef ∧ Matrix.trace actual = 1) ∧
      (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * ideal)).re -
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * actual)).re ≤
          ((176 / 15625 : ℝ) * (beta : ℝ) +
            (22 / 25 : ℝ) * ((56 / 625 : ℝ) * (xi : ℝ) + (omega : ℝ) +
              (399 / 2500 : ℝ) / ((ell : ℝ) + 1))) * Fintype.card (Fin m) := by
  let jSolver := tapeMatching src dst T xi omega N K hN b s (rationalFactor Cq L k) ell (fullSeed sample)
  have hdiagR (v : Fin n) : (Cq.map (algebraMap ℚ ℝ)) v v = 1 := by
    simp [Matrix.map_apply, hdiag]
  have hfactor (v : Fin n) :
      ‖rationalGramCol (rationalFactor Cq L k) v -
        MatchingRelaxationRounding.relaxationGramVec (Cq.map (algebraMap ℚ ℝ)) v‖ ≤ (kappa : ℝ) :=
    rationalFactor_column_error Cq beta kappa L k hn hbeta hbeta1 hkappa hkappa1
      hC hdiag hfloor hL hk v
  have hprojection := goodBins_projected_direction_accuracy T hT n N K b hN (by omega)
    (Cq.map (algebraMap ℚ ℝ)) hC hdiagR (rationalFactor Cq L k) (kappa : ℝ) (beta : ℝ) rho
    (by exact_mod_cast hkappa.le) (by exact_mod_cast hkappa1)
    (by exact_mod_cast hbeta.le) (by exact_mod_cast hbeta1) hrho hfactor hkappaT hwidth
    sample hgood.1 hgood.2
  let vb := projectedBloch T N K hN b (rationalFactor Cq L k) (fullSeed sample)
  let upper := fun e => (projectionInterval T N K hN b (rationalFactor Cq L k)
    (fullSeed sample) xi s (src e) (dst e)).2
  let lower := fun e => (projectionInterval T N K hN b (rationalFactor Cq L k)
    (fullSeed sample) xi s (src e) (dst e)).1
  let selected := positiveIntegerMatching src dst upper omega jSolver
  let err : ℝ := (56 / 625 : ℝ) * (xi : ℝ) + (omega : ℝ) +
    (399 / 2500 : ℝ) / ((ell : ℝ) + 1)
  have herr : 0 ≤ (56 / 625 : ℝ) * (xi : ℝ) + (omega : ℝ) := by
    have hx : (0 : ℝ) < xi := by exact_mod_cast hxi
    have ho : (0 : ℝ) < omega := by exact_mod_cast homega
    positivity
  have hi (e : Fin m) := rationalFactor_projectionInterval_sound Cq beta kappa L k
    hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk T rho xi hT hrho hxi N K hN b
    (fullSeed sample) s hprecision hprojection.1 (src e) (dst e)
  have happrox (j : GraphMatchingIndex src dst) :
      blochUPMMatchingWeight (fun _ : Fin m => 1) src dst vb (graphMatchingCandidate src dst j) -
        err * (∑ _e : Fin m, (1 : ℝ)) ≤
      blochUPMMatchingWeight (fun _ : Fin m => 1) src dst vb (graphMatchingCandidate src dst selected) := by
    have hj := ratioMatching_blochWeight_bound src dst hsimple vb
      (projectedBloch_unit T N K hN b (rationalFactor Cq L k) (fullSeed sample)) lower upper omega (xi : ℝ) ell
      homega (fun e => (hi e).1) (fun e => (hi e).2.1)
      (fun e => by exact_mod_cast (hi e).2.2) jSolver (conservative_ratio src dst upper omega ell) j
    have hcard : (j.val.card : ℝ) ≤ Fintype.card (Fin m) := by
      exact_mod_cast Finset.card_le_univ j.val
    have hm := mul_le_mul_of_nonneg_right hcard herr
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    dsimp only [err] at hm ⊢
    dsimp only [selected]
    simp only [div_eq_mul_inv] at hj ⊢
    nlinarith only [hj, hm]
  have henergy := globalHybridDensity_blochAndMatching_perturbation_bound
    (fun _ : Fin m => 1) (fun _ => by norm_num) src dst hne
    (graphMatchingCandidate src dst) (emptyGraphMatchingIndex src dst)
    (graphMatchingCandidate_isValid src dst hne)
    (fun j => reverse_not_mem_edgeSetMatching src dst hne hsimple j.val)
    (gramRoundedBloch (MatchingRelaxationRounding.relaxationGramVec (Cq.map (algebraMap ℚ ℝ)))
      (gaussianMatrix sample)) vb
    (gramRoundedBloch_unit _ _) (projectedBloch_unit T N K hN b (rationalFactor Cq L k) (fullSeed sample))
    ((beta : ℝ) / 25) err (fun e => hprojection.2.2.2 (src e) (dst e)) selected happrox
  refine ⟨hprojection.1, henergy.2.1, henergy.2.2.1, ?_⟩
  convert henergy.2.2.2 using 1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring


/-- Complete main-tape mean, including fallback; no external matching or quality proof. -/
theorem fair_bits_r05_target_energy
    {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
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
    (ell : ℕ) :
    let target := fun bits => finiteHybridTargetDensity src dst T (r05Radius n beta)
      (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ((tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell) bits) bits
    (∀ bits, (target bits).PosSemidef ∧ Matrix.trace (target bits) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        ((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) * Fintype.card (Fin m) ≤
      (2 ^ (3 * n * b) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b),
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * target bits)).re := by
  let jSolver := tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell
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
    (22 / 25 : ℝ) * ((56 / 625 : ℝ) * ((beta : ℝ) / 100) + (beta : ℝ) / 100 +
      (399 / 2500 : ℝ) / ((ell : ℝ) + 1))
  have heps : 0 ≤ eps := by dsimp [eps]; positivity
  have hlocal : ∀ sample ∈ projectionGood T N K b hN
      (relaxationGramVec (Cq.map (algebraMap ℚ ℝ))) (r05Radius n beta : ℝ),
      sampleQuantumHybridEnergy (fun _ : Fin m => 1) src dst (graphMatchingCandidate src dst)
          (emptyGraphMatchingIndex src dst) (relaxationGramVec (Cq.map (algebraMap ℚ ℝ)))
          (gaussianMatrix sample) - eps * (∑ _e : Fin m, (1 : ℝ)) ≤
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * target (fullSeed sample))).re := by
    intro sample hsamp
    have hpass := (haccuracy sample hsamp).1
    have hlocal := good_projection_hybrid_energy_bound Cq beta kappa L k hn hbeta hbeta1
      hkappa hkappa1 hC hdiag hfloor hL hk T (r05Radius n beta) (beta / 100) (beta / 100)
      (by linarith) hrho hsmall hsmall N K hN b s hprecision hkappaT hwidth_projection sample hsamp
      src dst hne hsimple ell
    have henergy := hlocal.2.2.2
    simp only [selectMaxBlochMatchingIndex_gram] at henergy
    dsimp only [target, finiteHybridTargetDensity]
    simp only [hpass, Bool.false_eq_true, ↓reduceIte]
    unfold sampleQuantumHybridEnergy sampleGlobalHybridDensity
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    dsimp only [eps]
    push_cast at henergy
    linarith only [henergy]
  have hmean := finite_seed_energy_of_coupling (fun _ : Fin m => 1) (fun _ => by norm_num)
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


/-- The real outer coin adds its proved dyadic loss to the computed-matching mean. -/
theorem fair_bits_r05_outer_energy
    {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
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
    (ell : ℕ)
    (a : ℕ) :
    let out := fun tapes : Reg (3 * n * b) × Reg a =>
      outerTargetDensity src dst T (r05Radius n beta) (beta / 100) (beta / 100)
        N K hN b s (rationalFactor Cq L k) ((tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell) tapes.1) tapes.1 a tapes.2
    (∀ tapes, (out tapes).PosSemidef ∧ Matrix.trace (out tapes) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        (((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) + 1 / (2 ^ a : ℝ)) * Fintype.card (Fin m) ≤
      (2 ^ (3 * n * b + a) : ℝ)⁻¹ * ∑ tapes : Reg (3 * n * b) × Reg a,
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * out tapes)).re := by
  let jSolver := tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell
  intro out
  have hmain := fair_bits_r05_target_energy hn src dst hne hsimple Cq x hfeasible
    beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge
    hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision ell
  have hjoint := joint_outer_energy_of_main_bound src dst hne T (r05Radius n beta)
    (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) jSolver a
    (idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
      ((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) * Fintype.card (Fin m)) hmain.2
  refine ⟨fun tapes => outerTargetDensity_physical src dst hne T (r05Radius n beta)
    (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k)
    (jSolver tapes.1) tapes.1 a tapes.2, ?_⟩
  convert hjoint using 1
  ring


/-- Actual singleton coins preserve the computed matching and pay only the existing local loss. -/
theorem fair_bits_r05_singleton_energy
    {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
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
    (ell : ℕ)
    (a d : ℕ) :
    let out := flatTargetDensity src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      N K hN b s (rationalFactor Cq L k) (tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell) a d
    (∀ bits, (out bits).PosSemidef ∧ Matrix.trace (out bits) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        (((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) + 1 / (2 ^ a : ℝ) +
          2 * (n : ℝ) * (1 / (2 ^ d : ℝ))) * Fintype.card (Fin m) ≤
      (2 ^ (3 * n * b + a + n * d) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d),
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * out bits)).re := by
  let jSolver := tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell
  intro out
  have houter := fair_bits_r05_outer_energy hn src dst hne hsimple Cq x hfeasible
    beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge
    hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision ell a
  have hjoint := joint_singleton_energy_of_outer_bound src dst hne T (r05Radius n beta)
    (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) jSolver a d
    (idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
      (((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) + 1 / (2 ^ a : ℝ)) * Fintype.card (Fin m)) houter.2
  have hsum := (tripleEquiv (3 * n * b) a (n * d)).sum_comp
    (fun tapes => (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst *
      singletonTargetDensity src dst T (r05Radius n beta) (beta / 100) (beta / 100)
        N K hN b s (rationalFactor Cq L k) (jSolver tapes.1) tapes.1 a tapes.2.1 d tapes.2.2)).re)
  refine ⟨fun bits => flatTargetDensity_physical src dst hne T (r05Radius n beta)
    (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) jSolver a d bits, ?_⟩
  change _ ≤ (2 ^ (3 * n * b + a + n * d) : ℝ)⁻¹ *
    ∑ bits : Reg (3 * n * b + a + n * d),
      (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst *
        flatTargetDensity src dst T (r05Radius n beta) (beta / 100) (beta / 100)
          N K hN b s (rationalFactor Cq L k) jSolver a d bits)).re
  unfold flatTargetDensity
  rw [hsum]
  convert hjoint using 1
  ring


/-- All four finite coin blocks, with the matching computed from the same main prefix. -/
theorem fair_bits_r05_all_coin_energy
    {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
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
    (ell : ℕ)
    (a d : ℕ) :
    let out := allCoinFlatTarget src dst T (r05Radius n beta) (beta / 100) (beta / 100)
      N K hN b s (rationalFactor Cq L k) (tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell) a d
    (∀ bits, (out bits).PosSemidef ∧ Matrix.trace (out bits) = 1) ∧
      idealRatio * matchingRelaxationObjective (fun _ : Fin m => 1) src dst (Cq.map (algebraMap ℚ ℝ)) -
        (((148207 / 1562500 : ℝ) * (beta : ℝ) + (22 / 25 : ℝ) * (399 / 2500 : ℝ) / ((ell : ℝ) + 1)) + 1 / (2 ^ a : ℝ) +
          2 * (n : ℝ) * (1 / (2 ^ d : ℝ))) * Fintype.card (Fin m) ≤
      (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ * ∑ bits : Reg (3 * n * b + a + n * d + n),
        (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst * out bits)).re := by
  let jSolver := tapeMatching src dst T (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) ell
  intro out
  have hprior := fair_bits_r05_singleton_energy hn src dst hne hsimple Cq x hfeasible
    beta kappa T delta N K b L k s hN hbeta hbeta_max hkappa hkappa1 hfloor hL hk hT hTlarge
    hK hdelta hwidth hdelta_upper hbits hkappaT hwidth_projection hprecision ell a d
  refine ⟨fun bits => allCoinFlatTarget_physical src dst hne T (r05Radius n beta)
    (beta / 100) (beta / 100) N K hN b s (rationalFactor Cq L k) jSolver a d bits, ?_⟩
  change _ ≤ (2 ^ (3 * n * b + a + n * d + n) : ℝ)⁻¹ *
    ∑ bits : Reg (3 * n * b + a + n * d + n),
      (Matrix.trace (globalGraphHamiltonian (fun _ : Fin m => 1) src dst *
        allCoinFlatTarget src dst T (r05Radius n beta) (beta / 100) (beta / 100)
          N K hN b s (rationalFactor Cq L k) jSolver a d bits)).re
  rw [allCoin_mean_energy_eq]
  exact hprior.2


end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ComputedMatchingFairBits
