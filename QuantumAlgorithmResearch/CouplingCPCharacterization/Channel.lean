import QuantumAlgorithmResearch.CouplingCPCharacterization.Core
import Mathlib.Analysis.Matrix.Order
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# The literal coupling lift as a quantum channel

The equality below is on the whole complex matrix space. Choi positivity is
proved from the actual measurement/preparation formula, and the converse is
witnessed by the image of the antisymmetric pure density matrix.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false
set_option maxHeartbeats 800000

open Matrix

open scoped BigOperators ComplexOrder Kronecker

/-- Entry formula that avoids any implicit vector-notation normalization. -/
theorem effect_apply (i j : Point) :
    effect i j =
      if i = 0 then (if j = 0 then 1 / 2 else if j = 1 then -1 / 2 else 0)
      else if i = 1 then (if j = 0 then -1 / 2 else if j = 1 then 1 / 2 else 0)
      else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Expansion of the Born functional, including both off-diagonal entries. -/
theorem outcome_eq (A : Operator 3) :
    outcome A = (A 0 0 - A 0 1 - A 1 0 + A 1 1) / 2 := by
  simp only [outcome, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num [effect_apply, Fin.ext_iff]
  ring

/-- The original stationary-ratio lift equals this measure/prepare expression. -/
theorem sourceLift_eq_measurePrepare (t : ℝ) (A : Operator 3) :
    sourceLift t A = measurePrepare t A := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [sourceLift, coupling, correlation, measurePrepare, prepared, target,
      outcome_eq, Matrix.trace, Fin.sum_univ_three] <;>
    ring

@[simp] theorem trace_target : Matrix.trace target = 1 := by
  norm_num [target, Matrix.trace, Fin.sum_univ_three]

@[simp] theorem trace_effect : Matrix.trace effect = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  change (1 / 2 : ℂ) + 1 / 2 + 0 = 1
  norm_num

@[simp] theorem trace_prepared (t : ℝ) : Matrix.trace (prepared t) = 1 := by
  simp [prepared, Matrix.trace_add, Matrix.trace_smul]

@[simp] theorem target_conjTranspose : target.conjTranspose = target := by
  ext i j
  norm_num [target, Matrix.conjTranspose_apply]

@[simp] theorem effect_conjTranspose : effect.conjTranspose = effect := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [effect_apply, Matrix.conjTranspose_apply]

@[simp] theorem target_mul_self : target * target = target := by
  ext i j
  norm_num [target, Matrix.mul_apply, Fin.sum_univ_three]

@[simp] theorem effect_mul_self : effect * effect = effect := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
  · change (1 / 2 : ℂ) * (1 / 2) + (-1 / 2) * (-1 / 2) + 0 * 0 = 1 / 2
    norm_num
  · change (1 / 2 : ℂ) * (-1 / 2) + (-1 / 2) * (1 / 2) + 0 * 0 = -1 / 2
    norm_num
  · change (1 / 2 : ℂ) * 0 + (-1 / 2) * 0 + 0 * 0 = 0
    norm_num
  · change (-1 / 2 : ℂ) * (1 / 2) + (1 / 2) * (-1 / 2) + 0 * 0 = -1 / 2
    norm_num
  · change (-1 / 2 : ℂ) * (-1 / 2) + (1 / 2) * (1 / 2) + 0 * 0 = 1 / 2
    norm_num
  · change (-1 / 2 : ℂ) * 0 + (1 / 2) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℂ) * (1 / 2) + 0 * (-1 / 2) + 0 * 0 = 0
    norm_num
  · change (0 : ℂ) * (-1 / 2) + 0 * (1 / 2) + 0 * 0 = 0
    norm_num
  · change (0 : ℂ) * 0 + 0 * 0 + 0 * 0 = 0
    norm_num

private theorem projector_posSemidef (P : Operator 3)
    (hH : P.conjTranspose = P) (hP : P * P = P) : P.PosSemidef := by
  simpa only [hH, hP] using Matrix.posSemidef_conjTranspose_mul_self P

private theorem complement_posSemidef (P : Operator 3)
    (hH : P.conjTranspose = P) (hP : P * P = P) :
    (1 - P).PosSemidef := by
  apply projector_posSemidef
  · simp [hH]
  · simp [sub_mul, mul_sub, hP]

theorem target_posSemidef : target.PosSemidef :=
  projector_posSemidef target target_conjTranspose target_mul_self

theorem effect_posSemidef : effect.PosSemidef :=
  projector_posSemidef effect effect_conjTranspose effect_mul_self

theorem target_complement_posSemidef : (1 - target).PosSemidef :=
  complement_posSemidef target target_conjTranspose target_mul_self

theorem effect_complement_posSemidef : (1 - effect).PosSemidef :=
  complement_posSemidef effect effect_conjTranspose effect_mul_self

theorem target_density : IsDensityOperator target :=
  ⟨target_posSemidef, trace_target⟩

theorem effect_density : IsDensityOperator effect :=
  ⟨effect_posSemidef, trace_effect⟩

theorem target_pureDensity : IsPureDensityOperator target :=
  ⟨target_density, target_mul_self⟩

theorem effect_pureDensity : IsPureDensityOperator effect :=
  ⟨effect_density, effect_mul_self⟩

@[simp] theorem effect_mul_target : effect * target = 0 := by
  ext i j
  fin_cases i <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, target, Matrix.zero_apply]
  · change (1 / 2 : ℂ) * (1 / 3) + (-1 / 2) * (1 / 3) + 0 * (1 / 3) = 0
    norm_num
  · change (-1 / 2 : ℂ) * (1 / 3) + (1 / 2) * (1 / 3) + 0 * (1 / 3) = 0
    norm_num
  · change (0 : ℂ) * (1 / 3) + 0 * (1 / 3) + 0 * (1 / 3) = 0
    norm_num

@[simp] theorem outcome_target : outcome target = 0 := by
  simp [outcome]

@[simp] theorem outcome_effect : outcome effect = 1 := by
  simp [outcome]

@[simp] theorem outcome_prepared (t : ℝ) :
    outcome (prepared t) = (rate t : ℂ) := by
  simp [outcome, prepared, Matrix.mul_add, Matrix.trace_smul, rate]

/-- Two positive orthogonal spectral blocks; their coefficients may be negative outside the range. -/
theorem prepared_spectral (t : ℝ) :
    prepared t = (((1 + 2 * t) / 3 : ℝ) : ℂ) • target +
      (((1 - t) / 3 : ℝ) : ℂ) • (1 - target) := by
  ext i j
  simp [prepared, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply]
  ring

theorem prepared_posSemidef (t : ℝ) (hlo : -(1 / 2 : ℝ) ≤ t) (hhi : t ≤ 1) :
    (prepared t).PosSemidef := by
  rw [prepared_spectral]
  apply Matrix.PosSemidef.add
  · apply target_posSemidef.smul
    exact_mod_cast (show 0 ≤ (1 + 2 * t) / 3 by linarith)
  · apply target_complement_posSemidef.smul
    exact_mod_cast (show 0 ≤ (1 - t) / 3 by linarith)

/-- The formula also proves trace preservation outside the positive parameter range. -/
theorem sourceMap_tracePreserving (t : ℝ) : TracePreserving (sourceMap t) := by
  intro A
  change Matrix.trace (sourceLift t A) = Matrix.trace A
  rw [sourceLift_eq_measurePrepare]
  simp [measurePrepare, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub]

@[simp] theorem sourceLift_target (t : ℝ) : sourceLift t target = target := by
  rw [sourceLift_eq_measurePrepare]
  simp [measurePrepare]

@[simp] theorem sourceLift_effect (t : ℝ) : sourceLift t effect = prepared t := by
  rw [sourceLift_eq_measurePrepare]
  simp [measurePrepare]

/-- The actual Choi matrix, in input tensor output order. -/
theorem sourceMap_choi (t : ℝ) :
    ChoiMatrix (sourceMap t) =
      (1 - effect).transpose ⊗ₖ target + effect.transpose ⊗ₖ prepared t := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change sourceLift t (matrixUnit i j) a b = _
  rw [sourceLift_eq_measurePrepare]
  simp only [measurePrepare, outcome,
    Qatlib.Concepts.ChannelTheory.Stinespring.trace_mul_matrixUnit,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.kronecker_apply, Matrix.transpose_apply]
  have htr : Matrix.trace (matrixUnit i j) = (1 : Operator 3) j i := by
    simpa only [one_mul] using
      Qatlib.Concepts.ChannelTheory.Stinespring.trace_mul_matrixUnit (1 : Operator 3) i j
  rw [htr]
  ring

theorem sourceMap_completelyPositive (t : ℝ)
    (hlo : -(1 / 2 : ℝ) ≤ t) (hhi : t ≤ 1) :
    CompletelyPositive (sourceMap t) := by
  apply (Qatlib.Concepts.ChannelTheory.Stinespring.clause2_conj1 (sourceMap t)).mpr
  rw [sourceMap_choi]
  exact (effect_complement_posSemidef.transpose.kronecker target_posSemidef).add
    (effect_posSemidef.transpose.kronecker (prepared_posSemidef t hlo hhi))

private theorem prepared_quadratic_one (t : ℝ) :
    star (fun _ : Point => (1 : ℂ)) ⬝ᵥ
      (prepared t *ᵥ (fun _ : Point => (1 : ℂ))) = ((1 + 2 * t : ℝ) : ℂ) := by
  simp [dotProduct, Matrix.mulVec, prepared, target, Fin.sum_univ_three]
  ring

/-- The lower threshold is forced already by positivity on a single pure input. -/
theorem lower_bound_of_sourceMap_completelyPositive (t : ℝ)
    (hCP : CompletelyPositive (sourceMap t)) : -(1 / 2 : ℝ) ≤ t := by
  have hp : (prepared t).PosSemidef := by
    have h := hCP.positive effect_posSemidef
    change (sourceLift t effect).PosSemidef at h
    simpa only [sourceLift_effect] using h
  have h := hp.re_dotProduct_nonneg (fun _ : Point => (1 : ℂ))
  rw [prepared_quadratic_one] at h
  change 0 ≤ 1 + 2 * t at h
  linarith

/-- Complete positivity has the sharp trine threshold under the stated upper bound. -/
theorem sourceMap_completelyPositive_iff (t : ℝ) (hhi : t ≤ 1) :
    CompletelyPositive (sourceMap t) ↔ -(1 / 2 : ℝ) ≤ t := by
  exact ⟨lower_bound_of_sourceMap_completelyPositive t,
    fun hlo => sourceMap_completelyPositive t hlo hhi⟩

/-- Full frozen physical endpoint, restated without importing research contracts. -/
theorem channel_endpoint :
    (∀ (t : ℝ) (A : Operator 3), sourceLift t A = measurePrepare t A) ∧
    IsPureDensityOperator target ∧
    IsPureDensityOperator effect ∧
    (∀ t : ℝ, TracePreserving (sourceMap t)) ∧
    (∀ t : ℝ, t ≤ 1 →
      (CompletelyPositive (sourceMap t) ↔ -(1 / 2 : ℝ) ≤ t)) ∧
    (∀ t : ℝ, sourceLift t target = target) := by
  exact ⟨sourceLift_eq_measurePrepare, target_pureDensity, effect_pureDensity,
    sourceMap_tracePreserving, sourceMap_completelyPositive_iff, sourceLift_target⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization
