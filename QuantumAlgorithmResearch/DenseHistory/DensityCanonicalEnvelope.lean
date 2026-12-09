import QuantumAlgorithmResearch.DenseHistory.ZeroModePropagationNorm
import Qatlib.Concepts.BlockEncoding.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Encoding

/-!
Pointwise stationary/oscillatory envelopes for the actual canonical density
augmentation. R and E0 are the existing canonical definitions obtained from
the original Hermitian H. Projection contraction, stationary exponential
action and propagator unitarity are discharged internally.

The rectangular upper-right block bounds allow empty index types. The sharp
propagator consumers retain the existing nonempty DIRECT SUM premise; they
do not assert phi(0)=norm(I) on a zero-dimensional whole space. Times may
have either sign. The interval consumer is an upper bound at EVERY time in
[0,T], not an identification of the interval supremum with the endpoint.
These are analytic cost factors, with no spectral-access algorithm, PSD-row
nonvanishing claim, G6 acceptance or new-principle assertion.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.DenseHistory

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- The upper-right block of the existing actual canonical exponential. -/
def densityCanonicalCoupling (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (P : Matrix K (I × I) ℂ) (t : ℝ) : Matrix K (I × I) ℂ :=
  t • (P*densityKernelProjection H hH)+
    (P*densityComplementInverse H hH)*(NormedSpace.exp (t • densityLiftMatrix H)-1)

theorem density_kernel_norm_le_one (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    ‖densityKernelProjection H hH‖ ≤ 1 :=
  IsStarProjection.norm_le _ (density_kernel_isStarProjection H hH)

/-- The actual exponential fixes the actual canonical kernel projection. -/
theorem density_lift_exp_kernel (H : Matrix I I ℂ) (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp (t • densityLiftMatrix H)*densityKernelProjection H hH =
      densityKernelProjection H hH := by
  have hs : SemiconjBy (densityKernelProjection H hH)
      (0 : Matrix (I × I) (I × I) ℂ) (t • densityLiftMatrix H) := by
    simp only [SemiconjBy,Matrix.mul_zero,Matrix.smul_mul,
      density_generator_kernel H hH,smul_zero]
  have he := open scoped Matrix.Norms.Operator in hs.exp_right
  simpa only [SemiconjBy,NormedSpace.exp_zero,Matrix.mul_one] using he.symm

omit [Fintype K] [DecidableEq K] in
/-- Oscillatory cancellation cannot remove the stationary coupling. -/
theorem densityCanonicalCoupling_mul_kernel (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (P : Matrix K (I × I) ℂ) (t : ℝ) :
    densityCanonicalCoupling H hH P t*densityKernelProjection H hH =
      t • (P*densityKernelProjection H hH) := by
  have hE : densityKernelProjection H hH*densityKernelProjection H hH =
      densityKernelProjection H hH :=
    (density_kernel_isStarProjection H hH).isIdempotentElem.eq
  simp only [densityCanonicalCoupling,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,
    density_lift_exp_kernel H hH t,hE,sub_self,Matrix.mul_zero,add_zero]

omit [DecidableEq K] in
/-- Includes zero-dimensional physical or output spaces. -/
theorem densityCanonicalCoupling_lower (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (P : Matrix K (I × I) ℂ) (t : ℝ) :
    |t| * ‖P*densityKernelProjection H hH‖ ≤ ‖densityCanonicalCoupling H hH P t‖ := by
  calc
    _ = ‖t • (P*densityKernelProjection H hH)‖ := by
      rw [norm_smul,Real.norm_eq_abs]
    _ = ‖densityCanonicalCoupling H hH P t*densityKernelProjection H hH‖ := by
      rw [densityCanonicalCoupling_mul_kernel]
    _ ≤ ‖densityCanonicalCoupling H hH P t‖ * ‖densityKernelProjection H hH‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ ‖densityCanonicalCoupling H hH P t‖ * 1 :=
      mul_le_mul_of_nonneg_left (density_kernel_norm_le_one H hH) (norm_nonneg _)
    _ = _ := mul_one _

theorem density_lift_exp_sub_one_norm_le_two (H : Matrix I I ℂ)
    (hH : H.IsHermitian) (t : ℝ) :
    ‖NormedSpace.exp (t • densityLiftMatrix H)-1‖ ≤ 2 := by
  have hU := Qatlib.Concepts.BlockEncoding.Encoding.unitary_norm_le_one
    (density_lift_evolution_unitary H hH t)
  calc
    _ ≤ ‖NormedSpace.exp (t • densityLiftMatrix H)‖+
        ‖(1 : Matrix (I × I) (I × I) ℂ)‖ := norm_sub_le _ _
    _ ≤ 1+1 := add_le_add hU Qatlib.Concepts.BlockEncoding.Encoding.matrix_one_norm_le
    _ = _ := by norm_num

omit [DecidableEq K] in
theorem densityCanonicalCoupling_upper (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (P : Matrix K (I × I) ℂ) (t : ℝ) :
    ‖densityCanonicalCoupling H hH P t‖ ≤
      |t| * ‖P*densityKernelProjection H hH‖+2*‖P*densityComplementInverse H hH‖ := by
  calc
    _ ≤ ‖t • (P*densityKernelProjection H hH)‖+
        ‖(P*densityComplementInverse H hH)*(NormedSpace.exp (t • densityLiftMatrix H)-1)‖ :=
      norm_add_le _ _
    _ ≤ |t| * ‖P*densityKernelProjection H hH‖+
        ‖P*densityComplementInverse H hH‖ * ‖NormedSpace.exp (t • densityLiftMatrix H)-1‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add le_rfl (Matrix.l2_opNorm_mul _ _)
    _ ≤ |t| * ‖P*densityKernelProjection H hH‖+‖P*densityComplementInverse H hH‖ * 2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (density_lift_exp_sub_one_norm_le_two H hH t) (norm_nonneg _))
    _ = _ := by ring

/-- Scalar monotonicity only; the sharp shear norm itself is reused. -/
theorem g6ShearFactor_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    g6ShearFactor a ≤ g6ShearFactor b := by
  have hb : 0 ≤ b := ha.trans hab
  have hs : 4+a^2 ≤ 4+b^2 := by nlinarith
  have hr := Real.sqrt_le_sqrt hs
  unfold g6ShearFactor
  linarith

theorem le_g6ShearFactor {s : ℝ} (hs : 0 ≤ s) : s ≤ g6ShearFactor s := by
  have hr : s ≤ Real.sqrt (4+s^2) := by
    have he := Real.sq_sqrt (show (0 : ℝ) ≤ 4+s^2 by positivity)
    nlinarith [Real.sqrt_nonneg (4+s^2)]
  unfold g6ShearFactor
  linarith

theorem g6ShearFactor_le_one_add {s : ℝ} (hs : 0 ≤ s) :
    g6ShearFactor s ≤ 1+s := by
  have hr : Real.sqrt (4+s^2) ≤ s+2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith,by nlinarith⟩
  unfold g6ShearFactor
  linarith

/-- The actual augmented propagator, with no caller projection, inverse,
unitarity or sharp-norm law. The whole direct sum must be nonempty. -/
theorem density_canonical_propagator_envelope [Nonempty (K ⊕ (I × I))]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (P : Matrix K (I × I) ℂ) (t : ℝ) :
    g6ShearFactor (|t| * ‖P*densityKernelProjection H hH‖) ≤
        ‖NormedSpace.exp (t • zeroAwareAugment (densityLiftMatrix H) P)‖ ∧
      ‖NormedSpace.exp (t • zeroAwareAugment (densityLiftMatrix H) P)‖ ≤
        g6ShearFactor (|t| * ‖P*densityKernelProjection H hH‖+
          2*‖P*densityComplementInverse H hH‖) := by
  rw [density_canonical_propagator_norm H hH P t]
  change g6ShearFactor (|t| * ‖P*densityKernelProjection H hH‖) ≤
      g6ShearFactor ‖densityCanonicalCoupling H hH P t‖ ∧
    g6ShearFactor ‖densityCanonicalCoupling H hH P t‖ ≤ _
  exact ⟨g6ShearFactor_mono_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (densityCanonicalCoupling_lower H hH P t),
    g6ShearFactor_mono_nonneg (norm_nonneg _) (densityCanonicalCoupling_upper H hH P t)⟩

/-- Pointwise linear envelope, valid for both signs of time. -/
theorem density_canonical_propagator_linear_envelope [Nonempty (K ⊕ (I × I))]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (P : Matrix K (I × I) ℂ) (t : ℝ) :
    |t| * ‖P*densityKernelProjection H hH‖ ≤
        ‖NormedSpace.exp (t • zeroAwareAugment (densityLiftMatrix H) P)‖ ∧
      ‖NormedSpace.exp (t • zeroAwareAugment (densityLiftMatrix H) P)‖ ≤
        1+|t| * ‖P*densityKernelProjection H hH‖+2*‖P*densityComplementInverse H hH‖ := by
  have he := density_canonical_propagator_envelope H hH P t
  refine ⟨(le_g6ShearFactor (mul_nonneg (abs_nonneg _) (norm_nonneg _))).trans he.1,?_⟩
  have hu : g6ShearFactor (|t| * ‖P*densityKernelProjection H hH‖+
      2*‖P*densityComplementInverse H hH‖) ≤
      1+(|t| * ‖P*densityKernelProjection H hH‖+2*‖P*densityComplementInverse H hH‖) :=
    g6ShearFactor_le_one_add (by positivity)
  exact he.2.trans (by simpa only [add_assoc] using hu)

/-- A genuine every-time interval upper bound; no endpoint-as-sup shortcut. -/
theorem density_canonical_interval_upper [Nonempty (K ⊕ (I × I))]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (P : Matrix K (I × I) ℂ)
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖NormedSpace.exp (t • zeroAwareAugment (densityLiftMatrix H) P)‖ ≤
        1+T*‖P*densityKernelProjection H hH‖+2*‖P*densityComplementInverse H hH‖ := by
  intro t ht
  have he := (density_canonical_propagator_linear_envelope H hH P t).2
  rw [abs_of_nonneg ht.1] at he
  have htT : |t| ≤ |T| := by
    rw [abs_of_nonneg ht.1,abs_of_nonneg hT]
    exact ht.2
  have hm := mul_le_mul_of_nonneg_right htT (norm_nonneg (P*densityKernelProjection H hH))
  rw [abs_of_nonneg ht.1,abs_of_nonneg hT] at hm
  linarith

end QuantumAlgorithmResearch.DenseHistory
