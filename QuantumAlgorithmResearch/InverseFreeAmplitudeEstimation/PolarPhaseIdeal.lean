import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarPhaseArgument
/-! # Direct Euclidean difference estimates for the ideal phase map -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable def polarNormalizedCoordinates (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (Real.sqrt (1-‖x‖^2))⁻¹ • x

noncomputable def polarArctanRemainder (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j => Real.arctan (x j)-x j)

noncomputable def polarIdealPhase (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j => 2*Real.arctan (polarNormalizedCoordinates x j))

/-- Coordinate domination transports in the Euclidean norm without a dimension loss. -/
theorem polar_euclidean_domination (u v : EuclideanSpace ℝ (Fin 3)) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ j, |u j| ≤ C*|v j|) : ‖u‖ ≤ C*‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq u,EuclideanSpace.real_norm_sq_eq v,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => by
    simpa only [mul_pow,sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (abs_nonneg _))).mpr (h j))

theorem polar_coordinate_inverse_bounds (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) :
    0 ≤ (Real.sqrt (1-‖x‖^2))⁻¹ ∧ (Real.sqrt (1-‖x‖^2))⁻¹ ≤ 8/7 ∧
    0 ≤ (Real.sqrt (1-‖x‖^2))⁻¹-1 ∧ (Real.sqrt (1-‖x‖^2))⁻¹-1 ≤ 1/105 := by
  let a := Real.sqrt (1-‖x‖^2)
  have hb := polar_coordinate_sqrt_bounds x hx
  have ha : 0 < a := by dsimp [a]; linarith [hb.1]
  have hinv : a⁻¹ ≤ 8/7 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7/8) hb.1
    norm_num at h
    exact h
  have hlo : 0 ≤ a⁻¹-1 := by
    rw [sub_nonneg,inv_eq_one_div]
    exact (le_div_iff₀ ha).mpr (by simpa only [one_mul] using hb.2.1)
  refine ⟨(inv_pos.mpr ha).le,hinv,hlo,?_⟩
  change a⁻¹-1 ≤ _
  rw [show a⁻¹-1=(1-a)/a by field_simp]
  have h := div_le_div₀ (by norm_num : (0:ℝ)≤1/120) hb.2.2
    (by norm_num : (0:ℝ)<7/8) hb.1
  norm_num at h
  exact h

theorem polar_coordinate_inverse_lipschitz (x y : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    |(Real.sqrt (1-‖x‖^2))⁻¹-(Real.sqrt (1-‖y‖^2))⁻¹| ≤ (64/343)*‖x-y‖ := by
  let a := Real.sqrt (1-‖x‖^2)
  let b := Real.sqrt (1-‖y‖^2)
  have ha := (polar_coordinate_sqrt_bounds x hx).1
  have hb := (polar_coordinate_sqrt_bounds y hy).1
  have ha0 : 0 < a := by dsimp [a]; linarith
  have hb0 : 0 < b := by dsimp [b]; linarith
  have he : a⁻¹-b⁻¹=(b-a)/(a*b) := by field_simp
  have hden : 49/64 ≤ a*b := by
    have h := mul_le_mul ha hb (by norm_num : (0:ℝ)≤7/8) ha0.le
    norm_num at h
    exact h
  have hab : |b-a| ≤ (1/7)*‖x-y‖ := by
    simpa only [abs_sub_comm] using polar_coordinate_sqrt_lipschitz x y hx hy
  change |a⁻¹-b⁻¹| ≤ _
  rw [he,abs_div,abs_of_pos (mul_pos ha0 hb0)]
  have h := div_le_div₀ (by positivity : 0 ≤ (1/7)*‖x-y‖) hab
    (by norm_num : (0:ℝ)<49/64) hden
  convert h using 1
  ring

theorem polar_normalized_coordinates_bound (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) : ‖polarNormalizedCoordinates x‖ ≤ 1/7 := by
  have hi := polar_coordinate_inverse_bounds x hx
  rw [polarNormalizedCoordinates,norm_smul,Real.norm_eq_abs,abs_of_nonneg hi.1]
  have h := mul_le_mul hi.2.1 hx (norm_nonneg x) (by norm_num : (0:ℝ)≤8/7)
  norm_num at h
  exact h

theorem polar_normalized_coordinates_lipschitz (x y : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    ‖polarNormalizedCoordinates x-polarNormalizedCoordinates y‖ ≤ (400/343)*‖x-y‖ := by
  let a := (Real.sqrt (1-‖x‖^2))⁻¹
  let b := (Real.sqrt (1-‖y‖^2))⁻¹
  have hi := polar_coordinate_inverse_bounds x hx
  have hab := polar_coordinate_inverse_lipschitz x y hx hy
  have he : polarNormalizedCoordinates x-polarNormalizedCoordinates y =
      a • (x-y)+(a-b) • y := by
    simp only [polarNormalizedCoordinates,smul_sub,sub_smul,a,b]
    abel
  rw [he]
  calc
    _ ≤ ‖a • (x-y)‖+‖(a-b) • y‖ := norm_add_le _ _
    _ = |a| *‖x-y‖+|a-b| *‖y‖ := by simp only [norm_smul,Real.norm_eq_abs]
    _ ≤ (8/7)*‖x-y‖+((64/343)*‖x-y‖)*(1/8) := add_le_add
      (mul_le_mul_of_nonneg_right ((abs_of_nonneg hi.1).le.trans hi.2.1) (norm_nonneg _))
      (mul_le_mul hab hy (norm_nonneg _) (by positivity))
    _ = (400/343)*‖x-y‖ := by ring

theorem polar_normalized_correction_lipschitz (x y : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    ‖(polarNormalizedCoordinates x-x)-(polarNormalizedCoordinates y-y)‖ ≤
      (1/105+8/343)*‖x-y‖ := by
  let a := (Real.sqrt (1-‖x‖^2))⁻¹-1
  let b := (Real.sqrt (1-‖y‖^2))⁻¹-1
  have hi := (polar_coordinate_inverse_bounds x hx).2.2
  have hab : |a-b| ≤ (64/343)*‖x-y‖ := by
    dsimp [a,b]
    simpa only [sub_sub_sub_cancel_right] using polar_coordinate_inverse_lipschitz x y hx hy
  have he : (polarNormalizedCoordinates x-x)-(polarNormalizedCoordinates y-y) =
      a • (x-y)+(a-b) • y := by
    simp only [polarNormalizedCoordinates,smul_sub,sub_smul,one_smul,a,b]
    abel
  rw [he]
  calc
    _ ≤ ‖a • (x-y)‖+‖(a-b) • y‖ := norm_add_le _ _
    _ = |a| *‖x-y‖+|a-b| *‖y‖ := by simp only [norm_smul,Real.norm_eq_abs]
    _ ≤ (1/105)*‖x-y‖+((64/343)*‖x-y‖)*(1/8) := add_le_add
      (mul_le_mul_of_nonneg_right ((abs_of_nonneg hi.1).le.trans hi.2) (norm_nonneg _))
      (mul_le_mul hab hy (norm_nonneg _) (by positivity))
    _ = (1/105+8/343)*‖x-y‖ := by ring

theorem polar_arctan_vector_remainder (u v : EuclideanSpace ℝ (Fin 3))
    (hu : ‖u‖ ≤ 1/7) (hv : ‖v‖ ≤ 1/7) :
    ‖polarArctanRemainder u-polarArctanRemainder v‖ ≤ (1/49)*‖u-v‖ := by
  apply polar_euclidean_domination _ _ _ (by norm_num)
  intro j
  exact polar_arctan_remainder_lipschitz (u j) (v j)
    (by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le u j).trans hu)
    (by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le v j).trans hv)

theorem polar_ideal_phase_remainder_lipschitz (x y : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    ‖(polarIdealPhase x-polarIdealPhase y)-(2 : ℝ) • (x-y)‖ ≤ (28562/252105)*‖x-y‖ := by
  have har := polar_arctan_vector_remainder (polarNormalizedCoordinates x) (polarNormalizedCoordinates y)
    (polar_normalized_coordinates_bound x hx) (polar_normalized_coordinates_bound y hy)
  have ht := polar_normalized_coordinates_lipschitz x y hx hy
  have hg := polar_normalized_correction_lipschitz x y hx hy
  have he : (polarIdealPhase x-polarIdealPhase y)-(2 : ℝ) • (x-y) =
      (2 : ℝ) • ((polarArctanRemainder (polarNormalizedCoordinates x)-
        polarArctanRemainder (polarNormalizedCoordinates y))+
        ((polarNormalizedCoordinates x-x)-(polarNormalizedCoordinates y-y))) := by
    ext j
    simp [polarIdealPhase,polarArctanRemainder]
    ring
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hsum := norm_add_le
    (polarArctanRemainder (polarNormalizedCoordinates x)-polarArctanRemainder (polarNormalizedCoordinates y))
    ((polarNormalizedCoordinates x-x)-(polarNormalizedCoordinates y-y))
  linarith

/-- Three uniform coordinate bounds combine with the explicit bound sqrt(3) ≤ 7/4. -/
theorem polar_euclidean_uniform_bound (u : EuclideanSpace ℝ (Fin 3)) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ j, |u j| ≤ C) : ‖u‖ ≤ (7/4)*C := by
  have hj (j : Fin 3) : (u j)^2 ≤ C^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr (h j)
  have hn : ‖u‖^2=(u 0)^2+(u 1)^2+(u 2)^2 := by
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,add_assoc]
  nlinarith [hj 0,hj 1,hj 2,norm_nonneg u]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
