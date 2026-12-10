import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualProjectedHybridEnergy
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open GaussianPairModel WholeGraphMatchingEnergy PhysicalGlobalState MatchingAugmentedSDP
open IndependentMatchingBridge GeneralGraphStateRounding ConservativeMatchingRounding
open ActualGaussianProjection ActualProjectionIntervals ActualProjectionMatching RationalGramFactor
open StarBoundsAndGramRounding BipartiteBirkhoffAndRoundingPerturbation
open CommonGaussianBitCoupling ActualGaussianSmallBall UniformGaussianBins ActualProjectedHybridEnergy

-- Literal good-event contract, from the actual sample and matching weights
-- through the same physical Hamiltonian. No error certificate or fallback
-- outcome appears among the hypotheses; the branch and both states' physicality
-- are conclusions. This is before auxiliary mixing and gate compilation.
example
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
            (22 / 25 : ℝ) * ((56 / 625 : ℝ) * (xi : ℝ) + (omega : ℝ))) * Fintype.card E :=
  good_projection_hybrid_energy_bound Cq beta kappa L k hn hbeta hbeta1 hkappa hkappa1
    hC hdiag hfloor hL hk T rho xi omega hT hrho hxi homega N K hN b s hprecision
    hkappaT hwidth sample hgood src dst hne hsimple jSolver hopt

-- Zero errors and the exact strict margin preserve the endpoint conventions.
example : (37/500 : ℝ)*0 + (176/15625 : ℝ)*0 +
    (22/25 : ℝ)*((56/625 : ℝ)*(0/100)+0/100) = 0 := by norm_num
example (beta : ℝ) (hbeta : 0 < beta) :
    (37/500 : ℝ)*beta + (176/15625 : ℝ)*beta +
      (22/25 : ℝ)*((56/625 : ℝ)*(beta/100)+beta/100) < beta/10 :=
  r05_sampling_matching_error_lt beta hbeta
