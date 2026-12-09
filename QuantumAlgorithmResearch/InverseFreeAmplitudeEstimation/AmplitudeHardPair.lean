import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LocalGradient
import Qatlib.Foundations.OperatorErrors.OperatorError
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath

/-!
# Concrete interior hard pairs for the original Hilbert amplitude

The input is Ket0, the projector keeps its first coordinate, and the oracle is
an actual real rotation on a complex two-dimensional Hilbert space. Every matrix
norm below is the induced L2 operator norm. The parameters and constants are
fixed; unitarity, amplitudes, separation, and oracle distance are conclusions.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix
open scoped Matrix.Norms.L2Operator

/-- The actual two-dimensional rotation with first-coordinate amplitude `a`. -/
noncomputable def amplitudeRotation (a : ℝ) : Operator 2 :=
  !![(a : ℂ), -(Real.sqrt (1 - a ^ 2) : ℂ);
     (Real.sqrt (1 - a ^ 2) : ℂ), (a : ℂ)]

/-- The fixed orthogonal projector onto the first computational-basis vector. -/
def amplitudeHardProjector : Operator 2 := !![1, 0; 0, 0]

/-- The lower midpoint offset used in the interior hard pair. -/
noncomputable def amplitudeHardLow (alpha beta epsilon : ℝ) : ℝ :=
  (alpha + beta) / 2 - 2 * epsilon

/-- The upper midpoint offset used in the interior hard pair. -/
noncomputable def amplitudeHardHigh (alpha beta epsilon : ℝ) : ℝ :=
  (alpha + beta) / 2 + 2 * epsilon

private theorem amplitude_radicand_nonneg (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ 1 - a ^ 2 := by
  nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]

/-- On the closed amplitude interval the literal matrix is unitary. -/
theorem amplitude_rotation_unitary (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    amplitudeRotation a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hsR : a ^ 2 + Real.sqrt (1 - a ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (amplitude_radicand_nonneg a ha0 ha1)]
    ring
  have hs : (a : ℂ) ^ 2 + (Real.sqrt (1 - a ^ 2) : ℂ) ^ 2 = 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg (fun x : ℝ => (x : ℂ)) hsR
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [amplitudeRotation, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply] <;>
    ring_nf <;> linear_combination hs

/-- The fixed literal projector is self-adjoint and idempotent. -/
theorem amplitude_hard_projector_valid : IsOrthogonalProjector amplitudeHardProjector := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [amplitudeHardProjector, Matrix.mul_apply, Fin.sum_univ_two]
  · change amplitudeHardProjector.conjTranspose = amplitudeHardProjector
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [amplitudeHardProjector, Matrix.conjTranspose_apply]

/-- The actual projected vector is a scalar multiple of Ket0, for every real `a`. -/
theorem amplitude_rotation_projected_ket (a : ℝ) :
    amplitudeHardProjector *ᵥ (amplitudeRotation a *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) =
      (a : ℂ) • Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2) := by
  funext i
  fin_cases i <;>
    simp [amplitudeHardProjector, amplitudeRotation, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Qatlib.Foundations.PureStateMath.Ket]

/-- The original target is the Hilbert amplitude `a`, before taking its square. -/
theorem amplitude_rotation_target (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    localBaseAmplitude amplitudeHardProjector (amplitudeRotation a) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) =
      a := by
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, ha1⟩
  rw [localBaseAmplitude, amplitude_rotation_projected_ket]
  change ‖(a : ℂ) • Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))‖ = a
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1,
    (Qatlib.Concepts.BlockEncoding.Postselection.normalized_iff_stateVector_norm _).mp (normalized_ket _), mul_one]

private def amplitudeQuarterTurn : Operator 2 := !![0, -1; 1, 0]

private theorem amplitude_quarter_turn_unitary :
    amplitudeQuarterTurn ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [amplitudeQuarterTurn, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply]

private theorem amplitude_rotation_sub (a b : ℝ) :
    amplitudeRotation a - amplitudeRotation b =
      ((a - b : ℝ) : ℂ) • (1 : Operator 2) +
        ((Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) •
          amplitudeQuarterTurn := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [amplitudeRotation, amplitudeQuarterTurn, Matrix.one_apply] <;> ring

private theorem amplitude_sqrt_lower (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - a ≤ Real.sqrt (1 - a ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]

/-- The square-root coefficient estimate, including coincident amplitudes. -/
private theorem amplitude_sqrt_difference_bound (a b beta : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ beta) (hb1 : beta < 1) :
    (1 - beta) * (Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2)) ≤
      beta * (b - a) := by
  have hb0 : 0 ≤ b := ha.trans hab
  have ha1 : a ≤ 1 := (hab.trans hb).trans hb1.le
  have hb_le_one : b ≤ 1 := hb.trans hb1.le
  have hs0 : Real.sqrt (1 - b ^ 2) ≤ Real.sqrt (1 - a ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha hb0)]
  have hsA := Real.sq_sqrt (amplitude_radicand_nonneg a ha ha1)
  have hsB := Real.sq_sqrt (amplitude_radicand_nonneg b hb0 hb_le_one)
  have hsum : 2 * (1 - beta) ≤
      Real.sqrt (1 - a ^ 2) + Real.sqrt (1 - b ^ 2) := by
    linarith [amplitude_sqrt_lower a ha ha1,
      amplitude_sqrt_lower b hb0 hb_le_one]
  have hmul := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hs0)
  have hprod :
      (Real.sqrt (1 - a ^ 2) + Real.sqrt (1 - b ^ 2)) *
        (Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2)) = b ^ 2 - a ^ 2 := by
    nlinarith [hsA, hsB]
  have hupper := mul_le_mul_of_nonneg_right
    (show a + b ≤ 2 * beta by linarith) (sub_nonneg.mpr hab)
  rw [hprod] at hmul
  nlinarith only [hmul, hupper]

/-- A dimension-free bound in the actual induced Hilbert operator norm. -/
theorem amplitude_rotation_lipschitz (a b beta : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ beta) (hb1 : beta < 1) :
    ‖amplitudeRotation a - amplitudeRotation b‖ ≤ (b - a) / (1 - beta) := by
  have hb0 : 0 ≤ b := ha.trans hab
  have hs : Real.sqrt (1 - b ^ 2) ≤ Real.sqrt (1 - a ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha hb0)]
  have hI : ‖(1 : Operator 2)‖ ≤ 1 := l2_norm_one_le
  have hJ : ‖amplitudeQuarterTurn‖ ≤ 1 :=
    l2_norm_unitary_le_one amplitude_quarter_turn_unitary
  have hnI : ‖((a - b : ℝ) : ℂ) • (1 : Operator 2)‖ ≤ b - a := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hab)]
    have hm := mul_le_mul_of_nonneg_left hI (by linarith : 0 ≤ -(a - b))
    linarith
  have hnJ :
      ‖((Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) •
          amplitudeQuarterTurn‖ ≤ Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hs)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hs) hJ
  calc
    _ ≤ (b - a) + (Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2)) := by
      rw [amplitude_rotation_sub]
      exact (norm_add_le _ _).trans (add_le_add hnI hnJ)
    _ ≤ (b - a) / (1 - beta) := by
      apply (le_div_iff₀ (by linarith : 0 < 1 - beta)).mpr
      nlinarith [amplitude_sqrt_difference_bound a b beta ha hab hb hb1]

/-- Both fixed midpoint offsets produce actual interior unitaries with the
original amplitude gap `4 * epsilon` and the required oracle-distance bound. -/
theorem amplitude_interior_hard_pair (alpha beta epsilon : ℝ)
    (ha0 : 0 < alpha) (hab : alpha < beta) (hb1 : beta < 1)
    (he0 : 0 < epsilon) (he : epsilon ≤ (beta - alpha) / 8) :
    amplitudeRotation (amplitudeHardLow alpha beta epsilon) ∈
        Matrix.unitaryGroup (Fin 2) ℂ ∧
    amplitudeRotation (amplitudeHardHigh alpha beta epsilon) ∈
        Matrix.unitaryGroup (Fin 2) ℂ ∧
    alpha ≤ localBaseAmplitude amplitudeHardProjector
      (amplitudeRotation (amplitudeHardLow alpha beta epsilon)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) ∧
    localBaseAmplitude amplitudeHardProjector
      (amplitudeRotation (amplitudeHardLow alpha beta epsilon)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) ≤ beta ∧
    alpha ≤ localBaseAmplitude amplitudeHardProjector
      (amplitudeRotation (amplitudeHardHigh alpha beta epsilon)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) ∧
    localBaseAmplitude amplitudeHardProjector
      (amplitudeRotation (amplitudeHardHigh alpha beta epsilon)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) ≤ beta ∧
    localBaseAmplitude amplitudeHardProjector
        (amplitudeRotation (amplitudeHardHigh alpha beta epsilon)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) -
      localBaseAmplitude amplitudeHardProjector
        (amplitudeRotation (amplitudeHardLow alpha beta epsilon)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) =
      4 * epsilon ∧
    ‖amplitudeRotation (amplitudeHardLow alpha beta epsilon) -
        amplitudeRotation (amplitudeHardHigh alpha beta epsilon)‖ ≤
      4 * epsilon / (1 - beta) := by
  have hlo : alpha ≤ amplitudeHardLow alpha beta epsilon := by
    dsimp [amplitudeHardLow]
    linarith
  have hhi : amplitudeHardHigh alpha beta epsilon ≤ beta := by
    dsimp [amplitudeHardHigh]
    linarith
  have hgap : amplitudeHardHigh alpha beta epsilon - amplitudeHardLow alpha beta epsilon =
      4 * epsilon := by
    dsimp [amplitudeHardLow, amplitudeHardHigh]
    ring
  have horder : amplitudeHardLow alpha beta epsilon ≤ amplitudeHardHigh alpha beta epsilon := by
    linarith
  have hl0 : 0 ≤ amplitudeHardLow alpha beta epsilon := ha0.le.trans hlo
  have hh0 : 0 ≤ amplitudeHardHigh alpha beta epsilon := hl0.trans horder
  have hl1 : amplitudeHardLow alpha beta epsilon ≤ 1 := (horder.trans hhi).trans hb1.le
  have hh1 : amplitudeHardHigh alpha beta epsilon ≤ 1 := hhi.trans hb1.le
  have htlo := amplitude_rotation_target (amplitudeHardLow alpha beta epsilon) hl0 hl1
  have hthi := amplitude_rotation_target (amplitudeHardHigh alpha beta epsilon) hh0 hh1
  have hnorm := amplitude_rotation_lipschitz
    (amplitudeHardLow alpha beta epsilon) (amplitudeHardHigh alpha beta epsilon) beta
    hl0 horder hhi hb1
  rw [hgap] at hnorm
  refine ⟨amplitude_rotation_unitary _ hl0 hl1, amplitude_rotation_unitary _ hh0 hh1,
    ?_, ?_, ?_, ?_, ?_, hnorm⟩
  · rw [htlo]
    exact hlo
  · rw [htlo]
    exact horder.trans hhi
  · rw [hthi]
    exact hlo.trans horder
  · rw [hthi]
    exact hhi
  · rw [htlo, hthi]
    exact hgap

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
