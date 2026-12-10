module

public import QuantumAlgorithmResearch.NsdeWiener.JointCoordinateReadout

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict consumers for joint checkpoint measurement
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerJointCoordinateReadoutRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators ComplexConjugate

/-- Four padded coordinate labels use one two-qubit uniform reference.
The one-shot signed mean and squared moment use the same readout scale. -/
theorem four_label_joint_checkpoint_moments
    (a : ℂ) (b : Fin 4 → ℂ) (A : ℝ)
    (hNorm : ‖a‖ ^ 2 + ∑ i, ‖b i‖ ^ 2 ≤ 1) :
    (∀ i, A * 2 * (jointCoordinateWeight 2 a (b i) true -
      jointCoordinateWeight 2 a (b i) false) = 2 * A * (conj a * b i).re) ∧
      (∑ i, (A * 2) ^ 2 * (jointCoordinateWeight 2 a (b i) true +
        jointCoordinateWeight 2 a (b i) false)) ≤ 4 * A ^ 2 := by
  constructor
  · intro i
    exact (joint_coordinate_weight_moments 2 A (by norm_num) a (b i)).1
  · have h := joint_coordinate_second_moment_le 2 A (by norm_num)
      (by norm_num : (2 : ℝ) ^ 2 = (Fintype.card (Fin 4) : ℝ)) a b hNorm
    have hCard : A ^ 2 * (Fintype.card (Fin 4) : ℝ) = 4 * A ^ 2 := by
      norm_num [mul_comm]
    rwa [hCard] at h

/-- For Euclidean real-part recovery, and more generally any contractive
readout map, the complete checkpoint mean has error at most \(4 A \xi\). -/
theorem jointly_recovered_checkpoint_bias
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (read : E → F) (hRead : ∀ u v, ‖read u - read v‖ ≤ ‖u - v‖)
    (a aNew : ℂ) (b bNew : E) (physical : F) (A xi : ℝ)
    (hA : 0 ≤ A) (ha : ‖aNew‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hda : ‖aNew - a‖ ≤ xi) (hdb : ‖bNew - b‖ ≤ xi)
    (hPhysical : (2 * A) • read (conj a • b) = physical) :
    ‖(2 * A) • read (conj aNew • bNew) - physical‖ ≤ 4 * A * xi := by
  have hCross := joint_cross_amplitude_error_le a aNew b bNew xi ha hb hda hdb
  have hScale : 0 ≤ 2 * A := mul_nonneg (by norm_num) hA
  rw [← hPhysical, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hScale]
  calc
    _ ≤ (2 * A) * ‖conj aNew • bNew - conj a • b‖ :=
      mul_le_mul_of_nonneg_left (hRead _ _) hScale
    _ ≤ (2 * A) * (2 * xi) := mul_le_mul_of_nonneg_left hCross hScale
    _ = _ := by ring

end QuantumAlgorithmResearchTests.NsdeWienerJointCoordinateReadoutRegression
