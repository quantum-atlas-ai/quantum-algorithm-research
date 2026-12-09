import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceArbitraryDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-!
# Strict full-space consumers of the arbitrary-dimensional fresh device

The four-dimensional expectations are literal in the actual `Fin 4`
coordinates. The known unitary is unrestricted on the full data space.
The evolving-state tests permit every finite reference, every common pure
control and every rectangular Gram-one final readout, without an input
support restriction to the original three-coordinate frame.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.FreshDeviceDimensionRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open FreshDeviceKernel FreshDevice FreshDeviceReference
open FreshDeviceArbitraryDimension
open scoped BigOperators InnerProductSpace

private theorem gram_four_literal (c : ℝ) :
    FreshDeviceArbitraryDimension.gram 1 c = Matrix.diagonal ![(c : ℂ), (c : ℂ), 1, 1] := by
  let e : Fin 3 ⊕ Fin 1 ≃ Fin 4 := finSumFinEquiv
  unfold FreshDeviceArbitraryDimension.gram block
  apply (Matrix.reindexAlgEquiv ℂ ℂ e).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  change Matrix.fromBlocks (activeDormantGram c) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) =
    (Matrix.diagonal ![(c : ℂ), (c : ℂ), 1, 1]).submatrix e e
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [e, finSumFinEquiv, Matrix.fromBlocks, Matrix.submatrix_apply,
      activeDormantGram, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.cons_val_two, Matrix.cons_val_three, Fin.ext_iff]

/-- No block-preservation or commutation condition is imposed on full `K`. -/
example (K : Matrix (Fin 4) (Fin 4) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin 4) ℂ) (theta phi : ℝ) :
    (rawCoherent 1 K theta)ᴴ * rawCoherent 1 K phi =
      Matrix.diagonal ![(Real.cos (phi - theta) : ℂ),
        (Real.cos (phi - theta) : ℂ), 1, 1] := by
  rw [rawCoherent_cross 1 K hK]
  exact gram_four_literal _

private theorem actual_basis_inner (K : Matrix (Fin 4) (Fin 4) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin 4) ℂ) (theta phi : ℝ) (j : Fin 4) :
    star (rawCoherent 1 K theta *ᵥ Pi.single j 1) ⬝ᵥ
      (rawCoherent 1 K phi *ᵥ Pi.single j 1) =
        ![(Real.cos (phi - theta) : ℂ), (Real.cos (phi - theta) : ℂ), 1, 1] j := by
  calc
    _ = star (Pi.single j (1 : ℂ)) ⬝ᵥ
        (((rawCoherent 1 K theta)ᴴ * rawCoherent 1 K phi) *ᵥ Pi.single j 1) := by
      simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    _ = _ := by
      rw [rawCoherent_cross 1 K hK, gram_four_literal, Matrix.diagonal_mulVec_single]
      simp [Pi.star_single]

/-- The new fourth basis coordinate is physically dormant for the actual kernel. -/
example (K : Matrix (Fin 4) (Fin 4) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin 4) ℂ) (theta phi : ℝ) :
    star (rawCoherent 1 K theta *ᵥ Pi.single (3 : Fin 4) 1) ⬝ᵥ
      (rawCoherent 1 K phi *ᵥ Pi.single (3 : Fin 4) 1) = 1 := by
  have h := actual_basis_inner K hK theta phi 3
  norm_num [Matrix.cons_val_three] at h
  simpa only [Matrix.mulVec_single_one] using h

/-- The first active basis coordinate has the actual cosine inner product. -/
example (K : Matrix (Fin 4) (Fin 4) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin 4) ℂ) (theta phi : ℝ) :
    star (rawCoherent 1 K theta *ᵥ Pi.single (0 : Fin 4) 1) ⬝ᵥ
      (rawCoherent 1 K phi *ᵥ Pi.single (0 : Fin 4) 1) =
        (Real.cos (phi - theta) : ℂ) := by
  simpa using actual_basis_inner K hK theta phi 0

private theorem thirdCos_nonneg : 0 ≤ Real.cos (Real.pi / 3 - 0) := by
  norm_num [Real.cos_pi_div_three]

private theorem two_query_curve :
    Real.sqrt (1 - (overlapFloor (Real.cos (Real.pi / 3 - 0)) 2) ^ 2) =
      Real.sqrt 63 / 8 := by
  calc
    _ = Real.sqrt ((63 : ℝ) / 64) := by norm_num [overlapFloor, Real.cos_pi_div_three]
    _ = _ := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 63)]
      rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]

/-- The two-query bound covers every full four-dimensional input, reference,
common control sequence, and complete finite isometric readout. -/
example (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (K : Matrix (Fin 4) (Fin 4) ℂ) (hK : K ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (control : ∀ step, Space R 4 step →ₗᵢ[ℂ] Space R 4 step)
    (initial : Space R 4 0) (hnorm : ‖initial‖ = 1)
    (A : Matrix J (FlagIndex (Fin 4 × R) 2) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso R 1 K hK 0) control initial 2).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso R 1 K hK (Real.pi / 3)) control initial 2).ofLp) z| ≤
      Real.sqrt 63 / 8 := by
  have h := actual_reference_run_isometric_born_tv R J 1 K hK 0 (Real.pi / 3)
    thirdCos_nonneg control initial hnorm 2 A hA
  rw [two_query_curve] at h
  exact h

/-- An empty extra block recovers the same numerical bound on the original dimension. -/
example (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (K : Matrix (Fin 3) (Fin 3) ℂ) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (control : ∀ step, Space R 3 step →ₗᵢ[ℂ] Space R 3 step)
    (initial : Space R 3 0) (hnorm : ‖initial‖ = 1)
    (A : Matrix J (FlagIndex (Fin 3 × R) 2) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso R 0 K hK 0) control initial 2).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso R 0 K hK (Real.pi / 3)) control initial 2).ofLp) z| ≤
      Real.sqrt 63 / 8 := by
  have h := actual_reference_run_isometric_born_tv R J 0 K hK 0 (Real.pi / 3)
    thirdCos_nonneg control initial hnorm 2 A hA
  rw [two_query_curve] at h
  exact h

end Qatlib.Tests.FreshDeviceDimensionRegression
