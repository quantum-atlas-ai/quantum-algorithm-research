import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualRationalRounding
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectionMatching
set_option backward.isDefEq.respectTransparency false
/-!
# Good-event Hamiltonian energy of actual rational projection matching

The same common sample supplies the ideal Gaussian, complete fair-bit tape,
rational factor, fallback and generated matching weights. On the proved
projection-good event the actual fallback passes, the actual rational
intervals are sound, and natural-weight matching optimality gives the local
Hamiltonian loss needed by the finite-sampling analysis.

The matrix input, integer-matching optimality and arithmetic precision remain
explicit. This is the exact hybrid density target before finite auxiliary
mixing and gate compilation; it is not a complete graph-input machine.
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectedHybridEnergy

open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open StarBoundsAndGramRounding BipartiteBirkhoffAndRoundingPerturbation
open CommonGaussianBitCoupling ActualGaussianSmallBall UniformGaussianBins

noncomputable section

/-- No factor error, interval accuracy, fallback outcome or desired energy
loss is an input. Each is derived for the same complete fair-bit sample. -/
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
    {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (jSolver : GraphMatchingIndex src dst)
    (hopt : ∀ j : GraphMatchingIndex src dst,
      (∑ e ∈ j.val, conservativeGainWeight
        (projectionInterval T N K hN b (rationalFactor Cq L k) (fullSeed sample) xi s
          (src e) (dst e)).2 omega) ≤
      ∑ e ∈ jSolver.val, conservativeGainWeight
        (projectionInterval T N K hN b (rationalFactor Cq L k) (fullSeed sample) xi s
          (src e) (dst e)).2 omega) :
    let idealBloch := gramRoundedBloch
      (MatchingRelaxationRounding.relaxationGramVec (Cq.map (algebraMap ℚ ℝ))) (gaussianMatrix sample)
    let actualBloch := projectedBloch T N K hN b (rationalFactor Cq L k) (fullSeed sample)
    let cand := graphMatchingCandidate src dst
    let j₀ := emptyGraphMatchingIndex src dst
    let jExact := selectMaxBlochMatchingIndex (fun _ : E => 1) src dst cand j₀ idealBloch
    let jSing := EndToEndQuantumApproximation.selectMaxSingletIndex (fun _ : E => 1) src dst cand j₀
    let upper := fun e =>
      (projectionInterval T N K hN b (rationalFactor Cq L k) (fullSeed sample) xi s
        (src e) (dst e)).2
    let jSelected := positiveIntegerMatching src dst upper omega jSolver
    let ideal := globalHybridDensity idealBloch (cand jExact) (cand jSing)
    let actual := globalHybridDensity actualBloch (cand jSelected) (cand jSing)
    fallbackNeeded T N K hN b (rationalFactor Cq L k) (fullSeed sample) rho = false ∧
      (ideal.PosSemidef ∧ Matrix.trace ideal = 1) ∧
      (actual.PosSemidef ∧ Matrix.trace actual = 1) ∧
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * ideal)).re -
        (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * actual)).re ≤
          ((176 / 15625 : ℝ) * (beta : ℝ) +
            (22 / 25 : ℝ) * ((56 / 625 : ℝ) * (xi : ℝ) + (omega : ℝ))) * Fintype.card E := by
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
  let err : ℝ := (56 / 625 : ℝ) * (xi : ℝ) + (omega : ℝ)
  have herr : 0 ≤ err := by
    have hx : (0 : ℝ) < xi := by exact_mod_cast hxi
    have ho : (0 : ℝ) < omega := by exact_mod_cast homega
    dsimp [err]
    positivity
  have hi (e : E) := rationalFactor_projectionInterval_sound Cq beta kappa L k
    hn hbeta hbeta1 hkappa hkappa1 hC hdiag hfloor hL hk T rho xi hT hrho hxi N K hN b
    (fullSeed sample) s hprecision hprojection.1 (src e) (dst e)
  have happrox (j : GraphMatchingIndex src dst) :
      blochUPMMatchingWeight (fun _ : E => 1) src dst vb (graphMatchingCandidate src dst j) -
        err * (∑ _e : E, (1 : ℝ)) ≤
      blochUPMMatchingWeight (fun _ : E => 1) src dst vb (graphMatchingCandidate src dst selected) := by
    have hj := conservativeMatching_blochWeight_bound src dst hsimple vb lower upper omega (xi : ℝ)
      homega (fun e => (hi e).1) (fun e => (hi e).2.1)
      (fun e => by exact_mod_cast (hi e).2.2) jSolver hopt j
    have hcard : (j.val.card : ℝ) ≤ Fintype.card E := by
      exact_mod_cast Finset.card_le_univ j.val
    have hm := mul_le_mul_of_nonneg_right hcard herr
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    dsimp only [err] at hm ⊢
    nlinarith
  have henergy := globalHybridDensity_blochAndMatching_perturbation_bound
    (fun _ : E => 1) (fun _ => by norm_num) src dst hne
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

/-- Exact combined bad-event, projection and matching coefficient under the
original choices `xi = omega = beta/100`. This does not include gate errors. -/
theorem r05_sampling_matching_coefficient (beta : ℝ) :
    (37 / 500 : ℝ) * beta + (176 / 15625 : ℝ) * beta +
      (22 / 25 : ℝ) * ((56 / 625 : ℝ) * (beta / 100) + beta / 100) =
        (148207 / 1562500 : ℝ) * beta := by ring

theorem r05_sampling_matching_error_lt (beta : ℝ) (hbeta : 0 < beta) :
    (37 / 500 : ℝ) * beta + (176 / 15625 : ℝ) * beta +
      (22 / 25 : ℝ) * ((56 / 625 : ℝ) * (beta / 100) + beta / 100) < beta / 10 := by
  rw [r05_sampling_matching_coefficient]
  linarith

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectedHybridEnergy
