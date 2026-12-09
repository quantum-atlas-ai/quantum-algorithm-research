import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFastRealGauge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner


/-!
# The real gauge and exact coordinate pullback for the scaled source

Both actual population seeds use real nonzero Gaussian scalings. Together
with the thirteen literal fast columns they give the full physical scaled
source, and the fixed certificate phases make its Gram real for all real
spacings and all projector permutations. This is a representation theorem;
it assumes and proves no matrix inequality.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelScaledRealGauge
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual

open ThreeLevelRealStructure ThreeLevelFastRealGauge

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem rotate_add (X Y : Operator 4) : rotate (X+Y) = rotate X + rotate Y := by
  simp only [rotate, Matrix.mul_add, Matrix.add_mul]

theorem rotated_seedOne_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (s : ℝ) :
    IsEntrywiseReal (rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedOne σ s)) := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedOne, rotate_add, rotate_smul]
  exact isEntrywiseReal_add _ _ (rotated_spectralProjectors_real σ 1)
    (isEntrywiseReal_smul _ _ (rotated_spectralProjectors_real σ 2))

theorem rotated_seedTwo_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) :
    IsEntrywiseReal (rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedTwo σ)) :=
  rotated_spectralProjectors_real σ 2

/-- The two scaled population inputs followed by the actual fast columns. -/
def scaledInput (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (j : Fin 15) : Operator 4 :=
  if j = 0 then (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S)⁻¹ • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedOne σ s
  else if j = 1 then (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s)⁻¹ • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedTwo σ
  else Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j

theorem scaledInput_zero (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    scaledInput σ S s 0 = (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S)⁻¹ • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedOne σ s := by
  simp [scaledInput]

theorem scaledInput_one (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    scaledInput σ S s 1 = (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s)⁻¹ • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedTwo σ := by
  simp [scaledInput]

theorem scaledInput_gauged_rotated_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (j : Fin 15) :
    IsEntrywiseReal (rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • scaledInput σ S s j)) := by
  by_cases h0 : j = 0
  · subst j
    simp only [scaledInput_zero]
    have hp : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases 0 = 1 := by norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag]
    rw [hp, one_smul, rotate_smul]
    simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp, ← Complex.ofReal_inv] using
      isEntrywiseReal_smul (Real.exp (-S^2/8+S/4))⁻¹ _
        (rotated_seedOne_real σ s)
  · by_cases h1 : j = 1
    · subst j
      simp only [scaledInput_one]
      have hp : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases 1 = 1 := by norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag]
      rw [hp, one_smul, rotate_smul]
      simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp, ← Complex.ofReal_inv] using
        isEntrywiseReal_smul (Real.exp (-s^2/8+s/4))⁻¹ _
          (rotated_seedTwo_real σ)
    · simpa only [scaledInput, ite_eq_right h0, ite_eq_right h1, gaugedInput] using
        gaugedInput_rotated_real j

def scaledGradientStack (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    Matrix (Fin 6 × (Fin 4 × Fin 4)) (Fin 15) ℂ :=
  operatorStack (fun k j => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k (scaledInput σ S s j))

/-- No restriction to real input coefficients occurs in this Gram identity. -/
theorem actual_scaled_gram_gauge_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      ((scaledGradientStack σ S s)ᴴ*scaledGradientStack σ S s) *
        Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) := by
  have h := actualGradient_gram_real σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)
    (fun j => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • scaledInput σ S s j) (scaledInput_gauged_rotated_real σ S s)
  simp_rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.actualGradient_smul] at h
  rw [gauged_operatorStack_gram] at h
  exact h

theorem scaledInput_fastCombination (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    (∑ j, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates Y j • scaledInput σ S s j) = Y := by
  calc
    _ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates Y) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h0 : j = 0
      · subst j
        simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates_first_zero, zero_smul]
      · by_cases h1 : j = 1
        · subst j
          simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates_second_zero, zero_smul]
        · simp only [scaledInput, ite_eq_right h0, ite_eq_right h1]
    _ = Y := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.literalCombination_of_IsFast σ Y hY

theorem scaledInput_combination (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    (∑ j, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y j • scaledInput σ S s j) =
      c • ((Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S)⁻¹ • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedOne σ s) +
      d • ((Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s)⁻¹ • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedTwo σ) + Y := by
  have hf := scaledInput_fastCombination σ S s Y hY
  simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates, Pi.single_apply, add_smul, Finset.sum_add_distrib,
    ite_smul, scaledInput_zero, scaledInput_one, hf]

theorem actualGradient_sum {ι : Type*} [Fintype ι] (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (E : Fin 3 → ℝ) (k : Fin 6) (z : ι → ℂ) (X : ι → Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ E k (∑ j, z j • X j) =
      ∑ j, z j • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ E k (X j) := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.sum_sub_distrib, smul_sub]

theorem scaledSource_eq_column_sum (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource σ S s c d Y k =
      ∑ j, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y j •
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k (scaledInput σ S s j) := by
  rw [← actualGradient_sum, scaledInput_combination σ S s c d Y hY]
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.actualGradient_add, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.actualGradient_smul, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.columnOne, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.columnTwo]

theorem scaledGradientStack_mul_fullCoordinates (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) (a : Fin 6 × (Fin 4 × Fin 4)) :
    (scaledGradientStack σ S s *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) a =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource σ S s c d Y a.1 a.2.1 a.2.2 := by
  rw [scaledSource_eq_column_sum σ S s c d Y hY]
  simp only [scaledGradientStack, operatorStack, Matrix.mulVec, dotProduct,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem scaledGram_fullCoordinates_quadratic (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic ((scaledGradientStack σ S s)ᴴ*scaledGradientStack σ S s)
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare σ S s c d Y := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.quadratic_gram_eq_sum_normSq]
  simp_rw [scaledGradientStack_mul_fullCoordinates σ S s c d Y hY]
  simp only [Fintype.sum_prod_type, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.hsSquare_eq_sum_normSq]


/-- Once the two actual matrix residuals are certified, no separate coordinate
mass, spanning or source-reconstruction hypothesis is needed. -/
theorem scaledStackBounds_of_actual_residuals (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s m B : ℝ)
    (hlower : ((scaledGradientStack σ S s)ᴴ*scaledGradientStack σ S s -
      m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef)
    (hupper : (B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric -
      (scaledGradientStack σ S s)ᴴ*scaledGradientStack σ S s).PosSemidef) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B := by
  intro c d Y hY
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic_bounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric
    ((scaledGradientStack σ S s)ᴴ*scaledGradientStack σ S s) m B
    hlower hupper (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y)
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.cornerMetric_fullCoordinates_quadratic σ c d Y hY,
    scaledGram_fullCoordinates_quadratic σ S s c d Y hY] using h

#print axioms scaledInput_gauged_rotated_real
#print axioms actual_scaled_gram_gauge_real
#print axioms scaledInput_combination
#print axioms scaledSource_eq_column_sum
#print axioms scaledGram_fullCoordinates_quadratic
#print axioms scaledStackBounds_of_actual_residuals

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelScaledRealGauge
