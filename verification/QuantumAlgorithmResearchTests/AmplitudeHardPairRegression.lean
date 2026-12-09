import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeHardPair
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Matrix.Norms.L2Operator

-- Literal constructions: the square root and midpoint offsets are fixed.
example (a : ℝ) : amplitudeRotation a =
    (!![(a : ℂ), -(Real.sqrt (1 - a ^ 2) : ℂ);
        (Real.sqrt (1 - a ^ 2) : ℂ), (a : ℂ)] : Operator 2) := rfl

example : amplitudeHardProjector = (!![1, 0; 0, 0] : Operator 2) := rfl

example (alpha beta epsilon : ℝ) :
    amplitudeHardLow alpha beta epsilon = (alpha + beta) / 2 - 2 * epsilon ∧
    amplitudeHardHigh alpha beta epsilon = (alpha + beta) / 2 + 2 * epsilon := ⟨rfl, rfl⟩

-- Complete public types, including all physical and parameter assumptions.
example (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    amplitudeRotation a ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  amplitude_rotation_unitary a ha0 ha1

example : IsOrthogonalProjector amplitudeHardProjector := amplitude_hard_projector_valid

example (a : ℝ) :
    amplitudeHardProjector *ᵥ (amplitudeRotation a *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) =
      (a : ℂ) • Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2) := amplitude_rotation_projected_ket a

example (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    localBaseAmplitude amplitudeHardProjector (amplitudeRotation a) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) =
      a := amplitude_rotation_target a ha0 ha1

example (a b beta : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ beta) (hb1 : beta < 1) :
    ‖amplitudeRotation a - amplitudeRotation b‖ ≤ (b - a) / (1 - beta) :=
  amplitude_rotation_lipschitz a b beta ha hab hb hb1

example (alpha beta epsilon : ℝ)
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
      4 * epsilon / (1 - beta) :=
  amplitude_interior_hard_pair alpha beta epsilon ha0 hab hb1 he0 he

-- Both closed unitary endpoints remain actual matrices, with amplitude 0 or 1.
example : amplitudeRotation 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    localBaseAmplitude amplitudeHardProjector (amplitudeRotation 0) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) = 0 :=
  ⟨amplitude_rotation_unitary 0 (by norm_num) (by norm_num),
    amplitude_rotation_target 0 (by norm_num) (by norm_num)⟩

example : amplitudeRotation 1 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    localBaseAmplitude amplitudeHardProjector (amplitudeRotation 1) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) = 1 :=
  ⟨amplitude_rotation_unitary 1 (by norm_num) (by norm_num),
    amplitude_rotation_target 1 (by norm_num) (by norm_num)⟩

-- A nontrivial actual rotation: its Hilbert amplitude is 3/5, not 9/25.
example : localBaseAmplitude amplitudeHardProjector
    (amplitudeRotation (3 / 5)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) = 3 / 5 :=
  amplitude_rotation_target (3 / 5) (by norm_num) (by norm_num)

example : localBaseAmplitude amplitudeHardProjector
    (amplitudeRotation (3 / 5)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) ≠ 9 / 25 := by
  rw [amplitude_rotation_target (3 / 5) (by norm_num) (by norm_num)]
  norm_num

example : amplitudeRotation (3 / 5) 0 1 = -(4 / 5 : ℂ) := by
  have hs : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  change -(Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) : ℂ) = -(4 / 5 : ℂ)
  rw [hs]
  norm_num

-- Coincident oracles satisfy the estimate without a strict a < b hypothesis.
example : ‖amplitudeRotation (1 / 2) - amplitudeRotation (1 / 2)‖ ≤ 0 := by
  have h := amplitude_rotation_lipschitz (1 / 2) (1 / 2) (3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h.trans_eq (by norm_num)

-- The allowed precision endpoint epsilon = (beta-alpha)/8 is included.
example :
    amplitudeRotation (3 / 8) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    amplitudeRotation (5 / 8) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    (1 / 4 : ℝ) ≤ localBaseAmplitude amplitudeHardProjector
      (amplitudeRotation (3 / 8)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) ∧
    localBaseAmplitude amplitudeHardProjector
      (amplitudeRotation (3 / 8)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) ≤ 3 / 4 ∧
    (1 / 4 : ℝ) ≤ localBaseAmplitude amplitudeHardProjector
      (amplitudeRotation (5 / 8)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) ∧
    localBaseAmplitude amplitudeHardProjector
      (amplitudeRotation (5 / 8)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) ≤ 3 / 4 ∧
    localBaseAmplitude amplitudeHardProjector
        (amplitudeRotation (5 / 8)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) -
      localBaseAmplitude amplitudeHardProjector
        (amplitudeRotation (3 / 8)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) = 1 / 4 ∧
    ‖amplitudeRotation (3 / 8) - amplitudeRotation (5 / 8)‖ ≤ 1 := by
  have h := amplitude_interior_hard_pair (1 / 4) (3 / 4) (1 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl : amplitudeHardLow (1 / 4) (3 / 4) (1 / 16) = 3 / 8 := by
    norm_num [amplitudeHardLow]
  have hh : amplitudeHardHigh (1 / 4) (3 / 4) (1 / 16) = 5 / 8 := by
    norm_num [amplitudeHardHigh]
  rw [hl, hh] at h
  norm_num at h
  exact h

#print axioms amplitude_rotation_unitary
#print axioms amplitude_hard_projector_valid
#print axioms amplitude_rotation_projected_ket
#print axioms amplitude_rotation_target
#print axioms amplitude_rotation_lipschitz
#print axioms amplitude_interior_hard_pair
