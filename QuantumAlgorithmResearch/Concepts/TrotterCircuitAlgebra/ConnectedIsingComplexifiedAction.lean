module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.RealMatrixCoordinates
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic

@[expose] public section
/-! Real-to-complex Euclidean coefficient bounds for the actual real matrix.
This is not an extension of the real Majorana-combination norm to complex
coefficients: that distinct assertion would be false. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem complex_coefficient_norm_sq {n : ℕ} (z : MajoranaIndex n → ℂ) :
    ‖(EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm z‖^2 =
      ‖(EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm (fun p => (z p).re)‖^2 +
      ‖(EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm (fun p => (z p).im)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  change (∑ p, ‖z p‖^2) = (∑ p, ((z p).re)^2) + ∑ p, ((z p).im)^2
  simp_rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [pow_two, Finset.sum_add_distrib]

theorem complexified_mulVec_re {n : ℕ} (K : SingleParticle n)
    (z : MajoranaIndex n → ℂ) (p : MajoranaIndex n) :
    (((K.map Complex.ofReal).mulVec z) p).re = K.mulVec (fun q => (z q).re) p := by
  simp [Matrix.mulVec, dotProduct, Matrix.map, Complex.mul_re]

theorem complexified_mulVec_im {n : ℕ} (K : SingleParticle n)
    (z : MajoranaIndex n → ℂ) (p : MajoranaIndex n) :
    (((K.map Complex.ofReal).mulVec z) p).im = K.mulVec (fun q => (z q).im) p := by
  simp [Matrix.mulVec, dotProduct, Matrix.map, Complex.mul_im]

/-- The real operator norm bounds its action on genuine complex coefficient vectors. -/
theorem complexified_mulVec_norm_le {n : ℕ} (K : SingleParticle n)
    (z : MajoranaIndex n → ℂ) :
    ‖(EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm ((K.map Complex.ofReal).mulVec z)‖ ≤
      ‖K‖ * ‖(EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm z‖ := by
  let x := (EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm (fun p => (z p).re)
  let y := (EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm (fun p => (z p).im)
  let a := (EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm
    (K.mulVec (fun p => (z p).re))
  let b := (EuclideanSpace.equiv (MajoranaIndex n) ℝ).symm
    (K.mulVec (fun p => (z p).im))
  have hx : ‖a‖ ≤ ‖K‖ * ‖x‖ := Matrix.l2_opNorm_mulVec K x
  have hy : ‖b‖ ≤ ‖K‖ * ‖y‖ := Matrix.l2_opNorm_mulVec K y
  have hx2 : ‖a‖^2 ≤ (‖K‖ * ‖x‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hx
  have hy2 : ‖b‖^2 ≤ (‖K‖ * ‖y‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hy
  have hout := complex_coefficient_norm_sq ((K.map Complex.ofReal).mulVec z)
  simp_rw [complexified_mulVec_re, complexified_mulVec_im] at hout
  change ‖(EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm
    ((K.map Complex.ofReal).mulVec z)‖^2 = ‖a‖^2+‖b‖^2 at hout
  have hin := complex_coefficient_norm_sq z
  change ‖(EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm z‖^2 = ‖x‖^2+‖y‖^2 at hin
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  calc
    _ = ‖a‖^2+‖b‖^2 := hout
    _ ≤ (‖K‖*‖x‖)^2+(‖K‖*‖y‖)^2 := add_le_add hx2 hy2
    _ = (‖K‖ * ‖(EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm z‖)^2 := by
      simp_rw [mul_pow]
      rw [hin]
      ring

/-- A later spectral-transition coefficient must satisfy this genuine complex bound. -/
theorem complexified_eigenvalue_norm_le {n : ℕ} (K : SingleParticle n)
    (z : MajoranaIndex n → ℂ) (c : ℂ) (hz : z ≠ 0)
    (he : (K.map Complex.ofReal).mulVec z = c • z) : ‖c‖ ≤ ‖K‖ := by
  have h := complexified_mulVec_norm_le K z
  rw [he, map_smul, norm_smul] at h
  have hzE : (EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm z ≠ 0 := by
    intro hh
    apply hz
    funext p
    have hp := congrArg (fun w : EuclideanSpace ℂ (MajoranaIndex n) => w p) hh
    exact hp
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hzE)).mp (by simpa only [mul_comm] using! h)

#print axioms complex_coefficient_norm_sq
#print axioms complexified_mulVec_re
#print axioms complexified_mulVec_im
#print axioms complexified_mulVec_norm_le
#print axioms complexified_eigenvalue_norm_le
end TrotterConnectedIsingResearch
