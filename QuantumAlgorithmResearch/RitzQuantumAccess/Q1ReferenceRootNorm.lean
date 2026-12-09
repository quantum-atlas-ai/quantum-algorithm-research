import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootAccess
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual reference-root bounds on the original valid-label space.
The native bound uses inwardness relative to its own clipped proxy only.
No inward comparison against the physical reference mean is asserted. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootNorm
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurReferenceRootMean.program
  ShiftedSchurReferenceRootRun.program ShiftedSchurReferenceRootArguments.program
  q1CosWordProgram booleanSignedExprProgram

private theorem ratio_mean_bounds (R X Y : ℝ) (hR : 0 < R)
    (hX : -R ≤ X ∧ X ≤ R) (hY : -R ≤ Y ∧ Y < R) :
    0 ≤ Real.sqrt (q1ShiftedSchurScaledTau R Y /
      ShiftedSchurReferenceRootRatio.referenceSymbol R X Y) / 2 ∧
      Real.sqrt (q1ShiftedSchurScaledTau R Y /
        ShiftedSchurReferenceRootRatio.referenceSymbol R X Y) / 2 ≤ Real.sqrt 5 / 4 := by
  rw [ShiftedSchurReferenceRootRatio.reference_root_mean R X Y hR hX hY]
  have hb := ShiftedSchurReferenceRootRatio.ratio_bounds R X Y hR hX hY
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hs := Real.sq_sqrt hb.1
  have h5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg
    (ShiftedSchurReferenceRootRatio.numerator R Y /
      ShiftedSchurReferenceRootRatio.denominator R X Y)
  have hg := Real.sqrt_nonneg (5 : ℝ)
  apply (sq_le_sq₀ hp (div_nonneg hg (by norm_num : (0 : ℝ) ≤ 4))).mp
  nlinarith only [hs, h5, hb.2.1]

theorem proxy_mean_bounds (n Q : ℕ) (z : ValidLabel n) :
    0 ≤ ShiftedSchurReferenceRootSource.proxyMean n Q z.val.1 z.val.2.1 z.val.2.2 ∧
      ShiftedSchurReferenceRootSource.proxyMean n Q z.val.1 z.val.2.1 z.val.2.2 ≤
        Real.sqrt 5 / 4 := by
  have hr := ShiftedSchurReferenceRootSource.actual_source_ranges n Q
    z.val.1 z.val.2.1 z.val.2.2 z.property
  exact ratio_mean_bounds _ _ _ hr.1 hr.2.1 hr.2.2

/-- This is the same physical mean used by RootAccess.target, including k=0.
Only the original zero-transverse alias is excluded by ValidLabel. -/
theorem physical_mean_bounds (n : ℕ) (z : ValidLabel n) :
    0 ≤ ShiftedSchurReferenceRootPhysicalError.physicalMean n
      z.val.1 z.val.2.1 z.val.2.2 ∧
      ShiftedSchurReferenceRootPhysicalError.physicalMean n
        z.val.1 z.val.2.1 z.val.2.2 ≤ Real.sqrt 5 / 4 := by
  have hg := q1_frequency_periodic_one_sub_cos_lower
    (2 * (2^n)) (q1AliasIndex (2^n) z.val.2.2 z.val.2.1) z.property
  have hpos : (0 : ℝ) < 8 / (((2 * (2^n) : ℕ) : ℝ)^2) := by positivity
  have hy : q1PeriodicCos (2 * (2^n))
      (q1AliasIndex (2^n) z.val.2.2 z.val.2.1) < 1 := by
    linarith only [hg, hpos]
  exact ratio_mean_bounds 1 _ _ (by norm_num)
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ ⟨Real.neg_one_le_cos _, hy⟩

/-- The actual finite root output is bounded through its own proxy, without
asserting inwardness relative to the physical target. -/
theorem actual_value_bounds (n t : ℕ) (z : ValidLabel n) :
    0 ≤ ShiftedSchurReferenceRootAccess.actualValue n t z ∧
      ShiftedSchurReferenceRootAccess.actualValue n t z ≤ Real.sqrt 5 / 4 := by
  have hi := ShiftedSchurReferenceRootRun.actual_proxy_error n (2*t+8) (t+2)
    z.val.1 z.val.2.1 z.val.2.2 z.property
  change 0 ≤ ShiftedSchurReferenceRootSource.proxyMean n (2*t+8)
      z.val.1 z.val.2.1 z.val.2.2 - ShiftedSchurReferenceRootAccess.actualValue n t z ∧
    ShiftedSchurReferenceRootSource.proxyMean n (2*t+8)
      z.val.1 z.val.2.1 z.val.2.2 - ShiftedSchurReferenceRootAccess.actualValue n t z <
        1 / (2 : ℝ)^(t+2) at hi
  refine ⟨?_, (sub_nonneg.mp hi.1).trans (proxy_mean_bounds n (2*t+8) z).2⟩
  unfold ShiftedSchurReferenceRootAccess.actualValue ShiftedSchurReferenceRootMean.value
  positivity

noncomputable def Xhat (n t : ℕ) : Matrix (ValidLabel n) (ValidLabel n) ℂ :=
  Matrix.diagonal (fun z => (ShiftedSchurReferenceRootAccess.actualValue n t z : ℂ))

theorem actual_norm (n t : ℕ) : ‖Xhat n t‖ ≤ Real.sqrt 5 / 4 := by
  rw [Xhat, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 5 / 4)).mpr
  intro z
  rw [Complex.norm_real, Real.norm_of_nonneg (actual_value_bounds n t z).1]
  exact (actual_value_bounds n t z).2

theorem target_norm (n : ℕ) :
    ‖ShiftedSchurReferenceRootAccess.target n‖ ≤ Real.sqrt 5 / 4 := by
  rw [ShiftedSchurReferenceRootAccess.target, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 5 / 4)).mpr
  intro z
  rw [Complex.norm_real, Real.norm_of_nonneg (physical_mean_bounds n z).1]
  exact (physical_mean_bounds n z).2

theorem corner_norm (n t : ℕ) :
    ‖(ShiftedSchurReferenceRootAccess.accessFrame n t)ᴴ *
      reflectionProgramMatrix (ShiftedSchurReferenceRootAccess.steps n t) *
        ShiftedSchurReferenceRootAccess.accessFrame n t‖ ≤ Real.sqrt 5 / 4 := by
  rw [ShiftedSchurReferenceRootAccess.corner]
  exact actual_norm n t

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurReferenceRootNorm
