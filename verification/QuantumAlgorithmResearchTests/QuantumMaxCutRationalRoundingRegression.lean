import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualRationalRounding
import Mathlib.MeasureTheory.Measure.MeasureSpace
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped BigOperators RealInnerProductSpace
open MeasureTheory ProbabilityTheory
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open GaussianPairModel WholeGraphMatchingEnergy StarBoundsAndGramRounding
open MatchingRelaxationRounding CommonGaussianBitCoupling ActualFairBitCoupling
open RationalGaussianDensity UniformGaussianBins ActualGaussianSmallBall
open ActualGaussianProjection RationalGramFactor ActualRationalRounding

-- Literal full stage contract: one actual measure and seed, a produced
-- rational factor, no supplied coupling/factor/projection error, physical
-- directions on every tape, and the actual fallback and inner errors.
example
    (n : ℕ) (hn : 2 ≤ n) (Cq : Matrix (Fin n) (Fin n) ℚ)
    (beta kappa T delta : ℚ) (N K b L k : ℕ) (hN : 0 < N)
    (hbeta : 0 < beta) (hbeta_max : beta ≤ 1 / 10000)
    (hkappa : 0 < kappa) (hkappa1 : kappa ≤ 1)
    (hC : (Cq.map (algebraMap ℚ ℝ)).PosSemidef) (hdiag : ∀ v, Cq v v = 1)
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
      (beta : ℝ) * (r05Radius n beta : ℝ) / (10000 * (n : ℝ))) :
    ∃ μ : Measure (SampleSpace n b), IsProbabilityMeasure μ ∧
      MeasurePreserving (gaussianMatrix (n := n) (b := b)) μ (threeRowLaw (Fin n)) ∧
      MeasurePreserving (fullSeed (n := n) (b := b)) μ (fairBitMeasure (3 * n * b)) ∧
      MeasurableSet (projectionGood T N K b hN
        (relaxationGramVec (Cq.map (algebraMap ℚ ℝ))) (r05Radius n beta : ℝ)) ∧
      μ.real (projectionGood T N K b hN
        (relaxationGramVec (Cq.map (algebraMap ℚ ℝ))) (r05Radius n beta : ℝ))ᶜ ≤
          (37 / 500 : ℝ) * (beta : ℝ) ∧
      (∀ bits v, ∑ a : Fin 3,
        (projectedBloch T N K hN b (rationalFactor Cq L k) bits v a) ^ 2 = 1) ∧
      (∀ ω ∈ projectionGood T N K b hN
        (relaxationGramVec (Cq.map (algebraMap ℚ ℝ))) (r05Radius n beta : ℝ),
        fallbackNeeded T N K hN b (rationalFactor Cq L k) (fullSeed ω)
            (r05Radius n beta) = false ∧
        ∀ u v,
          |blochInner (projectedBloch T N K hN b (rationalFactor Cq L k) (fullSeed ω) u)
              (projectedBloch T N K hN b (rationalFactor Cq L k) (fullSeed ω) v) -
            blochInner
              (gramRoundedBloch (relaxationGramVec (Cq.map (algebraMap ℚ ℝ)))
                (gaussianMatrix ω) u)
              (gramRoundedBloch (relaxationGramVec (Cq.map (algebraMap ℚ ℝ)))
                (gaussianMatrix ω) v)| ≤ (beta : ℝ) / 25) :=
  exists_r05_rational_projection n hn Cq beta kappa T delta N K b L k hN
    hbeta hbeta_max hkappa hkappa1 hC hdiag hfloor hL hk hT hTlarge hK hdelta
    hwidth hdelta_upper hbits hkappaT hwidth_projection
