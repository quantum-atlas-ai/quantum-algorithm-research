module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Qatlib.Foundations.MatrixAlgebra.PhaseUnitary
public import Qatlib.Foundations.OperatorErrors.OperatorError

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-!

# Relative Gram orbit and a dimension-independent gap multiplier
-/

set_option autoImplicit false

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.MatrixAlgebra.PhaseUnitary
open Qatlib.Foundations.OperatorErrors.OperatorError

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder

/-- The self-adjoint part of the right logarithmic orbit derivative is a
relative representative of the Gram commutator. -/
theorem gram_orbit_commutator {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (P F D : A)
    (hP : star P = P) (hD : D * F = Complex.I • (P * F - F * P)) :
    star F * (D + star D) * F = Complex.I • (P * (star F * F) - (star F * F) * P) := by
  have hs : star (D * F) = (-Complex.I) • (star F * P - P * star F) := by
    rw [hD]
    simp only [star_smul, star_sub, star_mul, hP, Complex.star_def, Complex.conj_I]
  calc
    _ = star F * (D * F) + star (D * F) * F := by
      simp only [mul_add, add_mul, star_mul, mul_assoc]
    _ = _ := by
      rw [hs, hD, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, neg_smul,
        ← sub_eq_add_neg, ← smul_sub]
      congr 1
      noncomm_ring

/-- In a polar frame the self-adjoint orbit derivative is the difference of
the two imaginary-time conjugations of the reference. -/
theorem gram_orbit_polar_defect {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (U P EPlus EMinus : A)
    (hU : star U * U = 1) (hP : star P = P)
    (hplus : star EPlus = EPlus) (hminus : star EMinus = EMinus) :
    let D := Complex.I • (P - U * (EMinus * P * EPlus) * star U)
    star U * (D + star D) * U = Complex.I • (EPlus * P * EMinus - EMinus * P * EPlus) := by
  dsimp only
  have hstar : star (U * (EMinus * P * EPlus) * star U) = U * (EPlus * P * EMinus) * star U := by
    simp only [star_mul, star_star, hP, hplus, hminus, mul_assoc]
  have hD : Complex.I • (P - U * (EMinus * P * EPlus) * star U) +
      star (Complex.I • (P - U * (EMinus * P * EPlus) * star U)) =
      Complex.I • (U * (EPlus * P * EMinus) * star U - U * (EMinus * P * EPlus) * star U) := by
    simp only [star_smul, star_sub, hP, hstar, Complex.star_def, Complex.conj_I,
      neg_smul, smul_sub]
    abel
  have horbit (X : A) : star U * (U * X * star U) * U = X := by
    calc
      _ = (star U * U) * X * (star U * U) := by simp only [mul_assoc]
      _ = _ := by rw [hU, one_mul, mul_one]
  rw [hD]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul, horbit]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Conjugating by a unitary does not enlarge the Euclidean operator norm. -/
theorem norm_unitary_conjugation_le (U Y : Matrix I I ℂ)
    (hu : U ∈ unitaryGroup I ℂ) :
    ‖U * Y * Uᴴ‖ ≤ ‖Y‖ := by
  have h := l2_norm_unitary_le_one hu
  have hs : ‖Uᴴ‖ ≤ 1 := by simpa only [← Matrix.star_eq_conjTranspose, norm_star] using h
  calc
    _ ≤ ‖U * Y‖ * ‖Uᴴ‖ := norm_mul_le _ _
    _ ≤ ‖U * Y‖ * 1 := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ = ‖U * Y‖ := mul_one _
    _ ≤ ‖U‖ * ‖Y‖ := norm_mul_le _ _
    _ ≤ 1 * ‖Y‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := one_mul _

/-- An integrable scalar kernel that turns the imaginary-time gap into the
squared gap gives a dimension-independent bound on the actual double
commutator in the spectral basis. -/
theorem diagonal_double_commutator_le_of_gap_kernel
    («λ» : I → ℝ) (X Y : Matrix I I ℂ) (k : ℝ → ℂ) (hk : Integrable k)
    (hgap : ∀ a b, Y a b =
      ((Real.exp ((«λ» a - «λ» b) / 2) - Real.exp (-((«λ» a - «λ» b) / 2)) : ℝ) : ℂ) * X a b)
    (hkernel : ∀ x : ℝ,
      (∫ t : ℝ, k t * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) *
          ((Real.exp (x / 2) - Real.exp (-(x / 2)) : ℝ) : ℂ) = (x : ℂ) ^ 2) :
    ‖⁅Matrix.diagonal (fun i => («λ» i : ℂ)),
        ⁅Matrix.diagonal (fun i => («λ» i : ℂ)), X⁆⁆‖ ≤
      (∫ t : ℝ, ‖k t‖) * ‖Y‖ := by
  let U (t : ℝ) := Matrix.diagonal (fun i => Complex.exp (((t * «λ» i : ℝ) : ℂ) * Complex.I))
  let f (t : ℝ) := k t • (U t * Y * (U t)ᴴ)
  have hU (t : ℝ) : U t ∈ unitaryGroup I ℂ :=
    real_phase_unitary (fun i => t * «λ» i)
  have hdom (t : ℝ) : ‖f t‖ ≤ ‖k t‖ * ‖Y‖ := by
    rw [show ‖f t‖ = ‖k t‖ * ‖U t * Y * (U t)ᴴ‖ from norm_smul _ _]
    exact mul_le_mul_of_nonneg_left (norm_unitary_conjugation_le _ _ (hU t)) (norm_nonneg _)
  have hcont : Continuous U := by
    apply Continuous.matrix_diagonal
    exact continuous_pi fun i => by fun_prop
  have hconj : Continuous (fun t => U t * Y * (U t)ᴴ) :=
    (hcont.mul continuous_const).mul hcont.matrix_conjTranspose
  have hfi : Integrable f := (hk.norm.mul_const ‖Y‖).mono'
    (hk.aestronglyMeasurable.smul hconj.aestronglyMeasurable)
    (Filter.Eventually.of_forall hdom)
  have hf (t : ℝ) (a b : I) : f t a b =
      (k t * Complex.exp (((t * («λ» a - «λ» b) : ℝ) : ℂ) * Complex.I)) * Y a b := by
    have hs : star (Complex.exp (((t * «λ» b : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-(((t * «λ» b : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    dsimp only [f, U]
    simp only [Matrix.smul_apply, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Pi.star_apply, hs, smul_eq_mul]
    have he : Complex.exp (((t * «λ» a : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((t * «λ» b : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((t * («λ» a - «λ» b) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← he]
    ring
  have hi : (∫ t : ℝ, f t) = ⁅Matrix.diagonal (fun i => («λ» i : ℂ)),
        ⁅Matrix.diagonal (fun i => («λ» i : ℂ)), X⁆⁆ := by
    ext a b
    let L : Matrix I I ℂ →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap
    change L (∫ t : ℝ, f t) = _
    rw [← L.integral_comp_comm hfi]
    change (∫ t : ℝ, f t a b) = _
    simp_rw [hf]
    rw [integral_mul_const, hgap a b, ← mul_assoc, hkernel («λ» a - «λ» b)]
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    push_cast
    ring
  rw [← hi]
  exact (norm_integral_le_of_norm_le (hk.norm.mul_const ‖Y‖) (Filter.Eventually.of_forall hdom)).trans_eq
    (integral_mul_const ‖Y‖ _)

/-- A complex-weighted forward-filter difference is controlled by two mixed
commutators on the input and the transport error of the reference double
commutator. The estimate uses the same kernel for both unitary orbits. -/
theorem forward_double_commutator_integral_sub_le
    (H P A : Matrix I I ℂ) (U V : ℝ → Matrix I I ℂ) (k : ℝ → ℂ)
    (b : ℝ) (g : ℝ → ℝ) (hk : Integrable k)
    (hU : ∀ t, U t ∈ unitaryGroup I ℂ) (hV : ∀ t, V t ∈ unitaryGroup I ℂ)
    (hcU : Continuous U) (hcV : Continuous V)
    (hmix : ‖⁅H, ⁅H - P, A⁆⁆‖ + ‖⁅H - P, ⁅P, A⁆⁆‖ ≤ b)
    (horbit : ∀ t, ‖U t * ⁅P, ⁅P, A⁆⁆ * (U t)ᴴ -
      V t * ⁅P, ⁅P, A⁆⁆ * (V t)ᴴ‖ ≤ g t)
    (hmom : Integrable (fun t => ‖k t‖ * (b + g t))) :
    ‖(∫ t : ℝ, k t • (U t * ⁅H, ⁅H, A⁆⁆ * (U t)ᴴ)) -
      (∫ t : ℝ, k t • (V t * ⁅P, ⁅P, A⁆⁆ * (V t)ᴴ))‖ ≤
      ∫ t : ℝ, ‖k t‖ * (b + g t) := by
  let MH := ⁅H, ⁅H, A⁆⁆
  let MP := ⁅P, ⁅P, A⁆⁆
  have hsplit : MH - MP = ⁅H, ⁅H - P, A⁆⁆ + ⁅H - P, ⁅P, A⁆⁆ := by
    simp only [MH, MP, Ring.lie_def]
    noncomm_ring
  have hdiff : ‖MH - MP‖ ≤ b := by
    rw [hsplit]
    exact (norm_add_le _ _).trans hmix
  have hi (W : ℝ → Matrix I I ℂ) (D : Matrix I I ℂ) (hc : Continuous W)
      (hu : ∀ t, W t ∈ unitaryGroup I ℂ) :
      Integrable (fun t => k t • (W t * D * (W t)ᴴ)) := by
    have hcont : Continuous (fun t => W t * D * (W t)ᴴ) :=
      (hc.mul continuous_const).mul hc.matrix_conjTranspose
    refine (hk.norm.mul_const ‖D‖).mono'
      (hk.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_unitary_conjugation_le (W t) D (hu t))
      (norm_nonneg _)
  change ‖(∫ t : ℝ, k t • (U t * MH * (U t)ᴴ)) -
    (∫ t : ℝ, k t • (V t * MP * (V t)ᴴ))‖ ≤ _
  rw [← integral_sub (hi U MH hcU hU) (hi V MP hcV hV)]
  refine norm_integral_le_of_norm_le hmom (Filter.Eventually.of_forall fun t => ?_)
  rw [← smul_sub, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : U t * MH * (U t)ᴴ - V t * MP * (V t)ᴴ =
      U t * (MH - MP) * (U t)ᴴ + (U t * MP * (U t)ᴴ - V t * MP * (V t)ᴴ) := by
    simp only [mul_sub, sub_mul]
    abel
  rw [he]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_unitary_conjugation_le (U t) (MH - MP) (hU t)).trans hdiff)
      (horbit t))

end QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder
