import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarPhaseCoordinates
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonOverlap
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

/-! # Actual four-probe leakage reconstruction

Each number is the squared Hilbert norm after the same rectangular map F.
No Gram reconstruction identity or ideal probe law is supplied as a premise.
These are masses for arbitrary F, probabilities only under physical contraction.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix

noncomputable def polarLeakageProbe (k : Fin 4) : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  ![Qatlib.Foundations.PureStateMath.Ket 0, Qatlib.Foundations.PureStateMath.Ket 1, (Real.sqrt 2 : ℂ)⁻¹ • ![1, 1],
    (Real.sqrt 2 : ℂ)⁻¹ • ![1, Complex.I]] k

noncomputable def polarLeakageMass {d : ℕ} (F : Matrix (Fin d) (Fin 2) ℂ)
    (k : Fin 4) : ℝ := ‖toEuclidean_fromVec (F *ᵥ polarLeakageProbe k)‖^2

noncomputable def polarLeakageReconstruct (p : Fin 4 → ℝ) : Operator 2 :=
  let av := (p 0 + p 1) / 2
  !![(p 0 : ℂ), ((p 2 - av : ℝ) : ℂ) + Complex.I * (av - p 3 : ℝ);
     ((p 2 - av : ℝ) : ℂ) - Complex.I * (av - p 3 : ℝ), (p 1 : ℂ)]

private noncomputable def probeQuadratic (E : Operator 2) (k : Fin 4) : ℝ :=
  (Qatlib.Foundations.PureStateMath.Inner (polarLeakageProbe k) (E *ᵥ polarLeakageProbe k)).re

/-- The physical probe vectors are normalized, including the phase-sensitive input. -/
theorem polar_leakage_probe_normalized (k : Fin 4) : Qatlib.Foundations.PureStateMath.Normalized (polarLeakageProbe k) := by
  rw [normalized_iff_inner_self]
  have hs : ((Real.sqrt 2 : ℂ)⁻¹)^2 = 1/2 := by
    simpa only [pow_two, one_div] using inv_sqrt2_mul_self
  fin_cases k <;>
    simp [polarLeakageProbe, Qatlib.Foundations.PureStateMath.Inner, dotProduct, Qatlib.Foundations.PureStateMath.Ket,
      Fin.sum_univ_succ] <;> ring_nf <;> norm_num [Complex.I_sq]
  all_goals linear_combination 2 * hs

/-- Gram transport is derived from the actual squared output norm of each probe. -/
private theorem leakage_mass_gram {d : ℕ} (F : Matrix (Fin d) (Fin 2) ℂ) (k : Fin 4) :
    polarLeakageMass F k = probeQuadratic (F.conjTranspose * F) k := by
  have hg := matrix_gram_inner F F (toEuclidean_fromVec (polarLeakageProbe k))
    (toEuclidean_fromVec (polarLeakageProbe k))
  change inner ℂ (toEuclidean_fromVec (F *ᵥ polarLeakageProbe k))
    (toEuclidean_fromVec (F *ᵥ polarLeakageProbe k)) =
    inner ℂ (toEuclidean_fromVec (polarLeakageProbe k))
      (toEuclidean_fromVec ((F.conjTranspose * F) *ᵥ polarLeakageProbe k)) at hg
  simp only [inner_euclidean_fromVec] at hg
  unfold polarLeakageMass probeQuadratic
  rw [norm_toEuclidean_sq_eq_re_inner, hg]

/-- Nonnegative mass, without assuming the map is a contraction. -/
theorem polar_leakage_mass_nonneg {d : ℕ} (F : Matrix (Fin d) (Fin 2) ℂ) (k : Fin 4) :
    0 ≤ polarLeakageMass F k := sq_nonneg _

set_option maxHeartbeats 1000000 in
private theorem reconstruct_quadratic (E : Operator 2) (hE : E.IsHermitian) :
    polarLeakageReconstruct (probeQuadratic E) = E := by
  have h10 : E 1 0 = star (E 0 1) := (hE.apply 1 0).symm
  have h00 : (E 0 0).im = 0 := by
    have h := congrArg Complex.im (hE.apply 0 0)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have h11 : (E 1 1).im = 0 := by
    have h := congrArg Complex.im (hE.apply 1 1)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hs : ((Real.sqrt 2)⁻¹)^2 = (1/2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [polarLeakageReconstruct, probeQuadratic, polarLeakageProbe, Qatlib.Foundations.PureStateMath.Inner,
      Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Complex.star_def, h10, h00, h11, Complex.mul_re, Complex.mul_im]
    <;> ring_nf
  all_goals try rw [hs]
  all_goals norm_num [Real.sq_sqrt]
  all_goals ring

/-- Four actual output masses reconstruct the same rectangular map's full Gram. -/
theorem polar_leakage_reconstruction {d : ℕ} (F : Matrix (Fin d) (Fin 2) ℂ) :
    polarLeakageReconstruct (polarLeakageMass F) = F.conjTranspose * F := by
  have he : polarLeakageMass F = probeQuadratic (F.conjTranspose * F) := by
    funext k; exact leakage_mass_gram F k
  rw [he]
  exact reconstruct_quadratic _ (Matrix.isHermitian_conjTranspose_mul_self F)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix

/-- No global oracle phase can change the four measured leakage masses. -/
theorem polar_leakage_mass_phase {d : ℕ} (F : Matrix (Fin d) (Fin 2) ℂ)
    (z : ℂ) (hz : ‖z‖ = 1) (k : Fin 4) :
    polarLeakageMass (z • F) k = polarLeakageMass F k := by
  unfold polarLeakageMass
  rw [Matrix.smul_mulVec]
  change ‖z • toEuclidean_fromVec (F *ᵥ polarLeakageProbe k)‖^2 = _
  rw [norm_smul, hz, one_mul]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
