import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralWeightedSource
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Group.Pi.Units
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring

/-! # Choi transport for the unchanged general stationary-ratio lift -/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {S : CouplingSource Ω} (π : StationaryLaw S)

@[simp] theorem sourceAmplitude_star (x : Ω) :
    star (sourceAmplitude π x) = sourceAmplitude π x := by
  simp [sourceAmplitude]

theorem sourceAmplitude_ne_zero (x : Ω) : sourceAmplitude π x ≠ 0 := by
  unfold sourceAmplitude
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (π.positive x)))

@[simp] theorem sourceAmplitude_sq (x : Ω) :
    sourceAmplitude π x ^ 2 = (π.prob x : ℂ) := by
  simp only [sourceAmplitude, ← Complex.ofReal_pow]
  rw [Real.sq_sqrt (le_of_lt (π.positive x))]

theorem source_coupling_sum (x y : Ω) : (∑ a, ∑ b, S.coupling a b x y) = 1 := by
  simp_rw [S.marginal_left]
  exact S.stochastic x

theorem weightedLift_diagonal (A : Matrix Ω Ω ℂ) (x : Ω) :
    weightedLift S π A x x =
      ∑ a, ((π.prob x : ℂ) / (π.prob a : ℂ)) * (S.kernel a x : ℂ) * A a a := by
  classical
  simp only [weightedLift, S.absorbing, apply_ite (fun r : ℝ => (r : ℂ)),
    Complex.ofReal_zero, mul_ite, mul_zero, ite_mul, zero_mul]
  simp [← pow_two]

theorem weightedLift_trace (A : Matrix Ω Ω ℂ) :
    Matrix.trace (weightedLift S π A) = Matrix.trace A := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, weightedLift_diagonal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hp : (π.prob a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (π.positive a)
  calc
    (∑ x, (π.prob x : ℂ) / (π.prob a : ℂ) * (S.kernel a x : ℂ) * A a a) =
        ((∑ x, ((S.kernel a x * π.prob x : ℝ) : ℂ)) / (π.prob a : ℂ)) * A a a := by
      simp only [Complex.ofReal_mul, Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = A a a := by
      rw [← Complex.ofReal_sum, π.stationary]
      simp [hp]

theorem weightedLift_target : weightedLift S π (sourceTarget π) = sourceTarget π := by
  classical
  ext x y
  have term (a b : Ω) :
      sourceAmplitude π x * sourceAmplitude π y /
          (sourceAmplitude π a * sourceAmplitude π b) * (S.coupling a b x y : ℂ) *
            sourceTarget π a b =
        sourceAmplitude π x * sourceAmplitude π y * (S.coupling a b x y : ℂ) := by
    simp only [sourceTarget, sourceAmplitude_star]
    field_simp [sourceAmplitude_ne_zero]
  simp only [weightedLift, term]
  calc
    (∑ a, ∑ b, sourceAmplitude π x * sourceAmplitude π y *
        (S.coupling a b x y : ℂ)) =
        sourceAmplitude π x * sourceAmplitude π y *
          (∑ a, ∑ b, (S.coupling a b x y : ℂ)) := by simp only [Finset.mul_sum]
    _ = sourceTarget π x y := by
      simp only [← Complex.ofReal_sum, source_coupling_sum, Complex.ofReal_one,
        mul_one, sourceTarget, sourceAmplitude_star]

theorem sourceTarget_trace : Matrix.trace (sourceTarget π) = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, sourceTarget, sourceAmplitude_star,
    ← pow_two, sourceAmplitude_sq, ← Complex.ofReal_sum, π.normalized, Complex.ofReal_one]

theorem sourceTarget_posSemidef : (sourceTarget π).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (sourceAmplitude π)

theorem sourceTarget_idempotent : sourceTarget π * sourceTarget π = sourceTarget π := by
  ext x y
  simp only [Matrix.mul_apply, sourceTarget, sourceAmplitude_star]
  calc
    (∑ z, (sourceAmplitude π x * sourceAmplitude π z) *
        (sourceAmplitude π z * sourceAmplitude π y)) =
        sourceAmplitude π x * (∑ z, sourceAmplitude π z ^ 2) * sourceAmplitude π y := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = sourceAmplitude π x * sourceAmplitude π y := by
      simp only [sourceAmplitude_sq, ← Complex.ofReal_sum, π.normalized,
        Complex.ofReal_one, mul_one]

section Choi
variable {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)

theorem weightedMap_choi_entry (i j : Fin n × Fin n) :
    ChoiMatrix (weightedMap S π) i j =
      (sourceAmplitude π i.2 * sourceAmplitude π j.2 /
        (sourceAmplitude π i.1 * sourceAmplitude π j.1)) *
          (S.coupling i.1 j.1 i.2 j.2 : ℂ) := by
  classical
  simp [ChoiMatrix, weightedMap, weightedLift, matrixUnit, Matrix.single_apply,
    mul_ite, ite_and]

theorem weightedMap_choi :
    ChoiMatrix (weightedMap S π) =
      Matrix.diagonal (choiWeight π) * reshuffled S *
        (Matrix.diagonal (choiWeight π)).conjTranspose := by
  ext i j
  rw [weightedMap_choi_entry]
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, choiWeight, reshuffled,
    div_eq_mul_inv]
  ring

theorem choiWeight_isUnit : IsUnit (Matrix.diagonal (choiWeight π)) := by
  apply Matrix.isUnit_diagonal.mpr
  apply Pi.isUnit_iff.mpr
  intro i
  apply isUnit_iff_ne_zero.mpr
  exact div_ne_zero (sourceAmplitude_ne_zero π i.2) (sourceAmplitude_ne_zero π i.1)

theorem weightedMap_completelyPositive_iff :
    CompletelyPositive (weightedMap S π) ↔ (reshuffled S).PosSemidef := by
  rw [Qatlib.Concepts.ChannelTheory.Stinespring.clause2_conj1, weightedMap_choi]
  simpa only [Matrix.star_eq_conjTranspose] using
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff (x := reshuffled S)
      (choiWeight_isUnit S π)

theorem weightedMap_tracePreserving : TracePreserving (weightedMap S π) :=
  weightedLift_trace π

theorem sourceTarget_isPure : IsPureDensityOperator (sourceTarget π) :=
  ⟨⟨sourceTarget_posSemidef π, sourceTarget_trace π⟩, sourceTarget_idempotent π⟩

end Choi

theorem general_channel_endpoint : GeneralChannelEndpoint := by
  intro n S π
  exact ⟨weightedMap_completelyPositive_iff S π, weightedMap_tracePreserving S π,
    sourceTarget_isPure S π, weightedLift_target π⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
