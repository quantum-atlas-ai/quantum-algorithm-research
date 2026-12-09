import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual


/-! The compactification covers actual physical spacings, both exact collision
faces, every finite temperature, and the complex source amplitudes. -/


namespace QuantumAlgorithmResearchTests.GibbsThreeLevelCompactDomain

set_option warningAsError true

noncomputable section

theorem all_physical_parameters (β d₁ d₂ : ℝ)
    (hβ : 0 ≤ β) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (i : Fin 5) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint (β*d₁) (β*d₂) i ∈ Set.Icc (0 : ℝ) 1 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint_mem_Icc (mul_nonneg hβ h₁) (mul_nonneg hβ h₂) i

theorem zero_spacing_corner : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 0 = (fun _ => 1) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint_zero

theorem lower_collision_face (t : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 t 0 = 1 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 t 2 = 1 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint 0 t 4 = 1 := by
  change Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight 0 = 1 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.compactAmplitude 0 = 1 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.mixedWeight 0 t = 1
  norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.compactAmplitude, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.mixedWeight]

theorem upper_collision_face (s : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint s 0 1 = 1 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint s 0 3 = 1 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint s 0 4 = 1 := by
  change Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight 0 = 1 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.compactAmplitude 0 = 1 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.mixedWeight s 0 = 1
  norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.compactAmplitude, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.mixedWeight]

theorem physical_complex_gain (s : ℝ) (hs : 0 ≤ s) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.compactAmplitude s : ℂ) * (3-(Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight s : ℂ))/2 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.smallAmplitude_eq_compact hs

theorem physical_quarter_square (s : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude s ^ 2 = (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight s : ℂ) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.quarterAmplitude_sq_eq_halfWeight s

theorem physical_far_gain_factorization (s t : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude (s+t) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude t * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.collisionParameter s t := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.smallAmplitude_eq_gain, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.collisionParameter_eq_mixedWeight,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain_add, Complex.ofReal_mul]

theorem population_cross_coefficients (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight t * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain t * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.mixedWeight s t ≤ 1 ∧
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.mixedWeight s t)^2 < (4/3 : ℝ) :=
  ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.first_cross_coefficient_le_one hs ht,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.second_cross_coefficient_sq_lt_four_thirds hs ht⟩

theorem no_finite_spacing_zero_gain (s : ℝ) : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain s ≠ 0 :=
  ne_of_gt (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain_pos s)

theorem paired_signed_frequency (β frequency : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (β*frequency)^2 +
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight (β*frequency) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain (β*frequency))^2 ≤ 2 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.paired_thermal_gaussian_bound (β*frequency)

#print axioms all_physical_parameters
#print axioms zero_spacing_corner
#print axioms lower_collision_face
#print axioms upper_collision_face
#print axioms physical_complex_gain
#print axioms physical_quarter_square
#print axioms physical_far_gain_factorization
#print axioms population_cross_coefficients
#print axioms no_finite_spacing_zero_gain
#print axioms paired_signed_frequency

end

end QuantumAlgorithmResearchTests.GibbsThreeLevelCompactDomain
