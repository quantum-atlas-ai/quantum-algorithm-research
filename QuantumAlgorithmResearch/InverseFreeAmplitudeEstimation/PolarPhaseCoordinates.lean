import Qatlib.Concepts.PauliClifford.ExactRank.MeasuredPauliShadows
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.LinearCombination
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# Exact three-axis polar phase coordinates

The Pauli observables and unitary axis changes are the existing physical ones.
For B = V S the diagonal phase product has an exact square remainder, quadratic
in the traceless part of S. This is not a finite tomography or phase protocol.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator

/-- Euclidean squared length, not the supremum norm of a bare function. -/
def polarVectorSq (x : Fin 3 → ℝ) : ℝ := ∑ j, (x j)^2

noncomputable def polarQuaternion (a : ℝ) (x : Fin 3 → ℝ) : Operator 2 :=
  (a : ℂ) • 1 + Complex.I • pauliObservable 0 x

noncomputable def polarHermitian (s0 : ℝ) (s : Fin 3 → ℝ) : Operator 2 :=
  pauliObservable s0 s

/-- The product of the two actual diagonal entries in the ordered Pauli basis. -/
noncomputable def polarAxisProduct (B : Operator 2) (j : Fin 3) : ℂ :=
  let C := pauliBasisMatrix j * B * (pauliBasisMatrix j).conjTranspose
  C 0 0 * star (C 1 1)

/-- Real quaternion mixing of the traceless polar factor. -/
def polarMix (a : ℝ) (x s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  a • s - x ⨯₃ s

private theorem observable_entries (s0 : ℝ) (s : Fin 3 → ℝ) :
    pauliObservable s0 s =
      !![(s0 : ℂ) + s 2, (s 0 : ℂ) - Complex.I * s 1;
         (s 0 : ℂ) + Complex.I * s 1, (s0 : ℂ) - s 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliObservable, Fin.sum_univ_succ, pauliMatrix, pauliX, pauliY, pauliZ]
    <;> ring

private theorem quaternion_entries (a : ℝ) (x : Fin 3 → ℝ) :
    polarQuaternion a x =
      !![(a : ℂ) + Complex.I * x 2, (x 1 : ℂ) + Complex.I * x 0;
         -(x 1 : ℂ) + Complex.I * x 0, (a : ℂ) - Complex.I * x 2] := by
  rw [polarQuaternion, observable_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

/-- The actual Pauli convention in entries, also used to produce coordinates from a unitary. -/
theorem polar_quaternion_entries (a : ℝ) (x : Fin 3 → ℝ) :
    polarQuaternion a x =
      !![(a : ℂ) + Complex.I * x 2, (x 1 : ℂ) + Complex.I * x 0;
         -(x 1 : ℂ) + Complex.I * x 0, (a : ℂ) - Complex.I * x 2] :=
  quaternion_entries a x

/-- Hermiticity is derived for all real polar coordinates. -/
theorem polar_hermitian (s0 : ℝ) (s : Fin 3 → ℝ) :
    (polarHermitian s0 s).IsHermitian := by
  change (polarHermitian s0 s).conjTranspose = polarHermitian s0 s
  rw [polarHermitian, observable_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring

/-- The real unit quaternion gives an actual unitary, not a promised gate. -/
theorem polar_quaternion_unitary (a : ℝ) (x : Fin 3 → ℝ)
    (h : a^2 + polarVectorSq x = 1) :
    polarQuaternion a x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hc : (a : ℂ)^2 + ((x 0 : ℂ)^2 + (x 1 : ℂ)^2 + (x 2 : ℂ)^2) = 1 := by
    exact_mod_cast (show a^2 + ((x 0)^2 + (x 1)^2 + (x 2)^2) = 1 by
      simpa [polarVectorSq, Fin.sum_univ_succ, add_assoc] using h)
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, quaternion_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
    <;> ring_nf <;> norm_num [Complex.I_sq]
  all_goals linear_combination hc

/-- Quaternion multiplication conserves the full four-coordinate squared norm. -/
theorem polar_mix_norm (a : ℝ) (x s : Fin 3 → ℝ) :
    (x ⬝ᵥ s)^2 + polarVectorSq (polarMix a x s) =
      (a^2 + polarVectorSq x) * polarVectorSq s := by
  simp [polarVectorSq, polarMix, dotProduct, cross_apply, Fin.sum_univ_succ]
  ring

/-- The existing Pauli basis changes remain unitary for every axis. -/
theorem polar_axis_basis_unitary (j : Fin 3) :
    pauliBasisMatrix j ∈ Matrix.unitaryGroup (Fin 2) ℂ := pauliBasisMatrix_unitary j

private theorem inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ)⁻¹)^2 = 1 / 2 := by
  simpa only [pow_two, one_div] using inv_sqrt2_mul_self

set_option maxHeartbeats 1000000 in
/-- Both diagonal entries are computed from the full noncommuting product V S. -/
theorem polar_axis_diagonals (a s0 : ℝ) (x s : Fin 3 → ℝ) (j : Fin 3) :
    let B := polarQuaternion a x * polarHermitian s0 s
    let C := pauliBasisMatrix j * B * (pauliBasisMatrix j).conjTranspose
    C 0 0 = (a * s0 + polarMix a x s j : ℝ) +
      Complex.I * (x ⬝ᵥ s + s0 * x j : ℝ) ∧
    C 1 1 = (a * s0 - polarMix a x s j : ℝ) +
      Complex.I * (x ⬝ᵥ s - s0 * x j : ℝ) := by
  dsimp only
  rw [quaternion_entries, polarHermitian, observable_entries]
  fin_cases j <;> constructor <;>
    simp [pauliBasisMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, polarMix, dotProduct, cross_apply, map_ofNat]
    <;> push_cast <;> ring_nf <;> norm_num [Complex.I_sq]
  all_goals try ring_nf
  all_goals try rw [inv_sqrt_two_sq]
  all_goals norm_num [Matrix.one_apply]
  all_goals ring

/-- Exact phase-product formula: anisotropy enters as a square, not a linear error. -/
theorem polar_axis_product_exact (a s0 : ℝ) (x s : Fin 3 → ℝ) (j : Fin 3) :
    polarAxisProduct (polarQuaternion a x * polarHermitian s0 s) j =
      (s0 : ℂ)^2 * ((a : ℂ) + Complex.I * x j)^2 +
      ((x ⬝ᵥ s : ℝ) - Complex.I * polarMix a x s j)^2 := by
  obtain ⟨hp, hm⟩ := polar_axis_diagonals a s0 x s j
  dsimp only [polarAxisProduct]
  rw [hp, hm]
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem complex_square_norm (t q : ℝ) :
    ‖((t : ℂ) - Complex.I * q)^2‖ = t^2 + q^2 := by
  rw [norm_pow, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

/-- Every actual axis product has an error at most the squared traceless length. -/
theorem polar_axis_product_quadratic_error (a s0 : ℝ) (x s : Fin 3 → ℝ)
    (h : a^2 + polarVectorSq x = 1) (j : Fin 3) :
    ‖polarAxisProduct (polarQuaternion a x * polarHermitian s0 s) j -
      (s0 : ℂ)^2 * ((a : ℂ) + Complex.I * x j)^2‖ ≤ polarVectorSq s := by
  rw [polar_axis_product_exact, add_sub_cancel_left, complex_square_norm]
  have ht := polar_mix_norm a x s
  rw [h, one_mul] at ht
  have hj : (polarMix a x s j)^2 ≤ polarVectorSq (polarMix a x s) :=
    Finset.single_le_sum (fun i _ => sq_nonneg (polarMix a x s i)) (Finset.mem_univ j)
  linarith

/-- No anisotropy means an exact ideal phase product, for every axis. -/
theorem polar_axis_product_scalar (a s0 : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) :
    polarAxisProduct (polarQuaternion a x * polarHermitian s0 0) j =
      (s0 : ℂ)^2 * ((a : ℂ) + Complex.I * x j)^2 := by
  rw [polar_axis_product_exact]
  fin_cases j <;> simp [polarMix, dotProduct, cross_apply]

/-- A global oracle phase cancels in all three observable diagonal products. -/
theorem polar_axis_product_phase_invariant (B : Operator 2) (j : Fin 3)
    (z : ℂ) (hz : ‖z‖ = 1) :
    polarAxisProduct (z • B) j = polarAxisProduct B j := by
  have hzstar : z * star z = 1 := by
    change z * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  dsimp only [polarAxisProduct]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, star_mul]
  calc
    _ = (z * star z) *
      ((pauliBasisMatrix j * B * (pauliBasisMatrix j).conjTranspose) 0 0 *
        star ((pauliBasisMatrix j * B * (pauliBasisMatrix j).conjTranspose) 1 1)) := by ring
    _ = _ := by rw [hzstar, one_mul]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix

/-- Real and imaginary coordinates of the actual, non-ideal phase product. -/
theorem polar_axis_product_parts (a s0 : ℝ) (x s : Fin 3 → ℝ) (j : Fin 3) :
    let z := polarAxisProduct (polarQuaternion a x * polarHermitian s0 s) j
    z.re = s0^2 * (a^2 - (x j)^2) + (x ⬝ᵥ s)^2 - (polarMix a x s j)^2 ∧
    z.im = 2 * (a * s0^2 * x j - polarMix a x s j * (x ⬝ᵥ s)) := by
  dsimp only
  rw [polar_axis_product_exact]
  constructor <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- On the explicit coordinate neighborhood the actual product stays away from the Arg cut. -/
theorem polar_axis_product_re_lower (a s0 : ℝ) (x s : Fin 3 → ℝ)
    (h : a^2 + polarVectorSq x = 1) (hx : polarVectorSq x ≤ 1/64)
    (hs0 : 7/8 ≤ s0) (hs : polarVectorSq s ≤ 1/4096) (j : Fin 3) :
    1/2 ≤ (polarAxisProduct (polarQuaternion a x * polarHermitian s0 s) j).re := by
  have hxj : (x j)^2 ≤ polarVectorSq x :=
    Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
  have hqj : (polarMix a x s j)^2 ≤ polarVectorSq (polarMix a x s) :=
    Finset.single_le_sum (fun i _ => sq_nonneg (polarMix a x s i)) (Finset.mem_univ j)
  have ht := polar_mix_norm a x s
  rw [h, one_mul] at ht
  have hb : (1519/2048 : ℝ) ≤ s0^2 * (a^2 - (x j)^2) := by
    calc
      _ = (49/64 : ℝ) * (31/32) := by norm_num
      _ ≤ _ := mul_le_mul (by nlinarith [sq_nonneg (s0 - 7/8)])
        (by linarith) (by norm_num) (sq_nonneg s0)
  rw [(polar_axis_product_parts a s0 x s j).1]
  linarith [sq_nonneg (x ⬝ᵥ s)]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
