import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarQuaternionProduction
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath

/-! # Euclidean geometry for the uniform three-phase inverse

The coordinate space carries the genuine Euclidean norm. Exact quaternion
Gram identities control matrix differences; the positive square root uses
finite differences on the whole closed coordinate ball.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable def polarCoordinateUnitary (x : EuclideanSpace ℝ (Fin 3)) : Operator 2 :=
  polarQuaternion (Real.sqrt (1-‖x‖^2)) (fun j => x j)

noncomputable def polarPhaseMap (S : Operator 2) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j => (polarAxisProduct (polarCoordinateUnitary x*S) j).arg)

theorem polar_vector_sq_euclidean (x : EuclideanSpace ℝ (Fin 3)) :
    polarVectorSq (fun j => x j)=‖x‖^2 := (EuclideanSpace.real_norm_sq_eq x).symm

/-- The full quaternion Gram identity does not assume normalization. -/
theorem polar_quaternion_gram (a : ℝ) (x : Fin 3 → ℝ) :
    (polarQuaternion a x).conjTranspose*polarQuaternion a x =
      ((a^2+polarVectorSq x : ℝ) : ℂ) • (1 : Operator 2) := by
  rw [polar_quaternion_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,polarVectorSq] <;>
    ring_nf <;> norm_num [Complex.I_sq]
  all_goals ring

theorem polar_quaternion_norm_sq (a : ℝ) (x : Fin 3 → ℝ) :
    ‖polarQuaternion a x‖^2=a^2+polarVectorSq x := by
  have hp : 0 ≤ a^2+polarVectorSq x :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun j _ => sq_nonneg (x j)))
  have hn := CStarRing.norm_star_mul_self (x := polarQuaternion a x)
  rw [Matrix.star_eq_conjTranspose,polar_quaternion_gram,norm_smul,norm_one,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] at hn
  simpa only [pow_two] using hn.symm

theorem polar_quaternion_sub (a b : ℝ) (x y : Fin 3 → ℝ) :
    polarQuaternion a x-polarQuaternion b y=polarQuaternion (a-b) (x-y) := by
  simp only [polar_quaternion_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem polar_quaternion_norm_le (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖polarQuaternion a (fun j => x j)‖ ≤ |a|+‖x‖ := by
  have hn := polar_quaternion_norm_sq a (fun j => x j)
  rw [polar_vector_sq_euclidean] at hn
  nlinarith [norm_nonneg (polarQuaternion a (fun j => x j)),norm_nonneg x,
    abs_nonneg a,sq_abs a,mul_nonneg (abs_nonneg a) (norm_nonneg x)]

theorem polar_coordinate_sqrt_bounds (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) :
    (7/8 ≤ Real.sqrt (1-‖x‖^2)) ∧ Real.sqrt (1-‖x‖^2) ≤ 1 ∧
      1-Real.sqrt (1-‖x‖^2) ≤ 1/120 := by
  have hx2 : ‖x‖^2 ≤ (1/8 : ℝ)^2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hx
  have hp : 0 ≤ 1-‖x‖^2 := by nlinarith
  have he := Real.sq_sqrt hp
  have ha0 := Real.sqrt_nonneg (1-‖x‖^2)
  have hlo : 7/8 ≤ Real.sqrt (1-‖x‖^2) := by nlinarith
  have hhi : Real.sqrt (1-‖x‖^2) ≤ 1 := by nlinarith [sq_nonneg ‖x‖]
  refine ⟨hlo,hhi,?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]

theorem polar_coordinate_unitary (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) :
    polarCoordinateUnitary x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply polar_quaternion_unitary
  rw [polar_vector_sq_euclidean,Real.sq_sqrt (by nlinarith [norm_nonneg x])]
  ring

/-- The radius sqrt is uniformly Lipschitz on the entire closed coordinate ball. -/
theorem polar_coordinate_sqrt_lipschitz (x y : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    |Real.sqrt (1-‖x‖^2)-Real.sqrt (1-‖y‖^2)| ≤ (1/7)*‖x-y‖ := by
  let a := Real.sqrt (1-‖x‖^2)
  let b := Real.sqrt (1-‖y‖^2)
  have ha := (polar_coordinate_sqrt_bounds x hx).1
  have hb := (polar_coordinate_sqrt_bounds y hy).1
  have hax : a^2=1-‖x‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg x])
  have hby : b^2=1-‖y‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
  have he : (a-b)*(a+b)=(‖y‖-‖x‖)*(‖y‖+‖x‖) := by nlinarith
  have heabs := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ a+b by dsimp [a,b]; positivity),
    abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x)),abs_sub_comm ‖y‖] at heabs
  have hprod : |a-b| *(7/4) ≤ ‖x-y‖*(1/4) := by
    calc
      _ ≤ |a-b| *(a+b) := mul_le_mul_of_nonneg_left (by dsimp [a,b]; linarith) (abs_nonneg _)
      _ = |‖x‖-‖y‖| *(‖y‖+‖x‖) := heabs
      _ ≤ ‖x-y‖*(1/4) := mul_le_mul (abs_norm_sub_norm_le x y) (by linarith)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  change |a-b| ≤ _
  nlinarith

theorem polar_coordinate_unitary_lipschitz (x y : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    ‖polarCoordinateUnitary x-polarCoordinateUnitary y‖ ≤ (8/7)*‖x-y‖ := by
  unfold polarCoordinateUnitary
  rw [polar_quaternion_sub]
  have hn := polar_quaternion_norm_le
    (Real.sqrt (1-‖x‖^2)-Real.sqrt (1-‖y‖^2)) (x-y)
  exact hn.trans (by linarith [polar_coordinate_sqrt_lipschitz x y hx hy])

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
