import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualGaussianSmallBall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualGaussianProjection
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalGramFactor
import Mathlib.MeasureTheory.Measure.MeasureSpace
set_option backward.isDefEq.respectTransparency false
/-!
# One actual rational factor, table tape and good projection event

This consumer constructs the common coupling and obtains the factor accuracy
from the executed rational square-root polynomial. The same full fair-bit
seed drives the rational table projection, its fallback test and its exact
unit directions. Neither a coupling error nor a factor error is an input.

The rational correlation matrix and its positive spectral floor remain input
data. This theorem does not solve the graph SDP, synthesize the output gates,
or bound the bit cost of the full graph-input algorithm.
-/

set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualRationalRounding

open GaussianPairModel WholeGraphMatchingEnergy StarBoundsAndGramRounding
open MatchingRelaxationRounding CommonGaussianBitCoupling ActualFairBitCoupling
open RationalGaussianDensity UniformGaussianBins ActualGaussianSmallBall
open ActualGaussianProjection RationalGramFactor

/-- The radius is an actual rational parameter of the fallback test. -/
def r05Radius (n : ℕ) (beta : ℚ) : ℚ := beta / (10 * n)

theorem r05Radius_cast (n : ℕ) (beta : ℚ) :
    (r05Radius n beta : ℝ) = (beta : ℝ) / (10 * (n : ℝ)) := by
  simp [r05Radius]

noncomputable section

/-- A single coupling certifies the actual finite table output, the computed
factor and fallback, and all pairwise direction errors on one good event. -/
theorem exists_r05_rational_projection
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
                (gaussianMatrix ω) v)| ≤ (beta : ℝ) / 25) := by
  have hbeta1 : beta ≤ 1 := by linarith
  have hbetaR : (0 : ℝ) < beta := by exact_mod_cast hbeta
  have hbeta1R : (beta : ℝ) ≤ 1 := by exact_mod_cast hbeta1
  have hbeta_maxR : (beta : ℝ) ≤ 1 / 10000 := by
    have hcast : (beta : ℝ) ≤ ((1 / 10000 : ℚ) : ℝ) := by exact_mod_cast hbeta_max
    norm_num at hcast
    exact hcast
  have hrho : 0 < r05Radius n beta := by
    unfold r05Radius
    have hnQ : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hdiagR (v : Fin n) : (Cq.map (algebraMap ℚ ℝ)) v v = 1 := by
    simp [Matrix.map_apply, hdiag]
  have hunit (v : Fin n) : ‖relaxationGramVec (Cq.map (algebraMap ℚ ℝ)) v‖ = 1 :=
    relaxationGramVec_norm hC hdiagR v
  have hfactor (v : Fin n) :
      ‖rationalGramCol (rationalFactor Cq L k) v -
        relaxationGramVec (Cq.map (algebraMap ℚ ℝ)) v‖ ≤ (kappa : ℝ) :=
    rationalFactor_column_error Cq beta kappa L k hn hbeta hbeta1 hkappa hkappa1
      hC hdiag hfloor hL hk v
  obtain ⟨μ, hμ, hZ, hseed, hgood, hbad⟩ := exists_r05_projectionGood_coupling
    T delta hT n hn N K b hN hK hdelta
    (relaxationGramVec (Cq.map (algebraMap ℚ ℝ))) hunit
    (beta : ℝ) hbetaR hbeta_maxR hTlarge hwidth hdelta_upper hbits
  rw [← r05Radius_cast] at hgood hbad
  refine ⟨μ, hμ, hZ, hseed, hgood, hbad,
    fun bits => projectedBloch_unit T N K hN b (rationalFactor Cq L k) bits, ?_⟩
  intro ω hω
  have hout := goodBins_projected_direction_accuracy T (by linarith) n N K b hN
    (by omega) (Cq.map (algebraMap ℚ ℝ)) hC hdiagR (rationalFactor Cq L k)
    (kappa : ℝ) (beta : ℝ) (r05Radius n beta)
    (by exact_mod_cast hkappa.le) (by exact_mod_cast hkappa1) hbetaR.le hbeta1R hrho
    hfactor hkappaT hwidth_projection ω hω.1 hω.2
  exact ⟨hout.1, hout.2.2.2⟩

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualRationalRounding
