import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# The half-line parameter integral

For positive `A` and `B`, an explicit primitive has the nonnegative derivative
`1 / ((A + B * b^2)^2 * sqrt (A + B * b^2))` and a finite limit at infinity.
The nonnegative-derivative improper FTC proves both integrability and the exact
integral; integrability is not assumed in the final theorem.
-/

open MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianParameterIntegral

noncomputable section

def parameterKernel (A B b : ℝ) : ℝ :=
  1 / ((A + B * b ^ 2) ^ 2 * Real.sqrt (A + B * b ^ 2))

def parameterScale (A B b : ℝ) : ℝ := b / Real.sqrt (A + B * b ^ 2)

def parameterPrimitive (A B b : ℝ) : ℝ :=
  (parameterScale A B b - B * parameterScale A B b ^ 3 / 3) / A ^ 2

theorem denominator_pos (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (b : ℝ) :
    0 < A + B * b ^ 2 :=
  add_pos_of_pos_of_nonneg hA (mul_nonneg hB.le (sq_nonneg b))

theorem parameterKernel_nonneg (A B : ℝ) (b : ℝ) :
    0 ≤ parameterKernel A B b := by
  unfold parameterKernel
  exact div_nonneg (by norm_num)
    (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

theorem hasDerivAt_parameterScale (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (b : ℝ) :
    HasDerivAt (parameterScale A B)
      (A / Real.sqrt (A + B * b ^ 2) ^ 3) b := by
  have hD := denominator_pos A B hA hB b
  have hroot : Real.sqrt (A + B * b ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hD)
  have hsquare := Real.sq_sqrt hD.le
  have hd : HasDerivAt (fun t : ℝ => A + B * t ^ 2) (2 * B * b) b := by
    convert (hasDerivAt_const b A).add (((hasDerivAt_id b).pow 2).const_mul B) using 1
    · rfl
    · simp only [id_eq]
      ring
  convert (hasDerivAt_id b).div (hd.sqrt (ne_of_gt hD)) hroot using 1
  · rfl
  · simp only [id_eq]
    field_simp [hroot]
    nlinarith [hsquare]

theorem hasDerivAt_parameterPrimitive (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (b : ℝ) : HasDerivAt (parameterPrimitive A B) (parameterKernel A B b) b := by
  have hD := denominator_pos A B hA hB b
  have hroot : Real.sqrt (A + B * b ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hD)
  have hsquare := Real.sq_sqrt hD.le
  have hw := hasDerivAt_parameterScale A B hA hB b
  have hrem : 1 - B * parameterScale A B b ^ 2 = A / (A + B * b ^ 2) := by
    unfold parameterScale
    rw [div_pow, hsquare]
    field_simp [ne_of_gt hD]
    ring
  have hcube : Real.sqrt (A + B * b ^ 2) ^ 3 =
      (A + B * b ^ 2) * Real.sqrt (A + B * b ^ 2) := by
    calc
      Real.sqrt (A + B * b ^ 2) ^ 3 =
          Real.sqrt (A + B * b ^ 2) ^ 2 * Real.sqrt (A + B * b ^ 2) := by ring
      _ = (A + B * b ^ 2) * Real.sqrt (A + B * b ^ 2) := by rw [hsquare]
  convert (hw.sub (((hw.pow 3).const_mul B).div_const 3)).div_const (A ^ 2) using 1
  · rfl
  · change parameterKernel A B b =
        (A / Real.sqrt (A + B * b ^ 2) ^ 3 -
          B * (3 * parameterScale A B b ^ 2 *
            (A / Real.sqrt (A + B * b ^ 2) ^ 3)) / 3) / A ^ 2
    symm
    calc
        (A / Real.sqrt (A + B * b ^ 2) ^ 3 -
            B * (3 * parameterScale A B b ^ 2 *
              (A / Real.sqrt (A + B * b ^ 2) ^ 3)) / 3) / A ^ 2 =
            ((1 - B * parameterScale A B b ^ 2) *
              (A / Real.sqrt (A + B * b ^ 2) ^ 3)) / A ^ 2 := by ring
        _ = ((A / (A + B * b ^ 2)) *
            (A / Real.sqrt (A + B * b ^ 2) ^ 3)) / A ^ 2 := by rw [hrem]
        _ = parameterKernel A B b := by
          unfold parameterKernel
          rw [hcube]
          field_simp [ne_of_gt hA, ne_of_gt hD, hroot]

theorem parameterScale_eq_inverse_sqrt (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (b : ℝ) (hb : 0 < b) :
    parameterScale A B b = 1 / Real.sqrt (B + A / b ^ 2) := by
  have hD := denominator_pos A B hA hB b
  have hroot : Real.sqrt (A + B * b ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hD)
  have harg : B + A / b ^ 2 = (A + B * b ^ 2) / b ^ 2 := by
    field_simp [ne_of_gt hb]
    ring
  unfold parameterScale
  rw [harg, Real.sqrt_div hD.le, Real.sqrt_sq hb.le]
  field_simp [ne_of_gt hb, hroot]

theorem tendsto_parameterScale (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    Tendsto (parameterScale A B) atTop (𝓝 (1 / Real.sqrt B)) := by
  have hinv : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have harg : Tendsto (fun b : ℝ => B + A / b ^ 2) atTop (𝓝 B) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero, add_zero] using
      (tendsto_const_nhds.add ((hinv.pow 2).const_mul A))
  have hinverse : Tendsto (fun b : ℝ => 1 / Real.sqrt (B + A / b ^ 2))
      atTop (𝓝 (1 / Real.sqrt B)) :=
    tendsto_const_nhds.div harg.sqrt (ne_of_gt (Real.sqrt_pos.2 hB))
  apply hinverse.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  exact (parameterScale_eq_inverse_sqrt A B hA hB b hb).symm

theorem tendsto_parameterPrimitive (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    Tendsto (parameterPrimitive A B) atTop (𝓝 (2 / (3 * A ^ 2 * Real.sqrt B))) := by
  have hw := tendsto_parameterScale A B hA hB
  have hroot : Real.sqrt B ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hB)
  have hsquare := Real.sq_sqrt hB.le
  have hcube : B * (1 / Real.sqrt B) ^ 3 = 1 / Real.sqrt B := by
    calc
      B * (1 / Real.sqrt B) ^ 3 = Real.sqrt B ^ 2 * (1 / Real.sqrt B) ^ 3 :=
        congrArg (fun t : ℝ => t * (1 / Real.sqrt B) ^ 3) hsquare.symm
      _ = 1 / Real.sqrt B := by field_simp [hroot]
  have hvalue : ((1 / Real.sqrt B) - B * (1 / Real.sqrt B) ^ 3 / 3) / A ^ 2 =
      2 / (3 * A ^ 2 * Real.sqrt B) := by
    rw [hcube]
    field_simp [ne_of_gt hA, hroot]
    norm_num
  have ht := (hw.sub (((hw.pow 3).const_mul B).div_const 3)).div_const (A ^ 2)
  change Tendsto (parameterPrimitive A B) atTop
    (𝓝 (((1 / Real.sqrt B) - B * (1 / Real.sqrt B) ^ 3 / 3) / A ^ 2)) at ht
  rw [hvalue] at ht
  exact ht

@[simp]
theorem parameterPrimitive_zero (A B : ℝ) : parameterPrimitive A B 0 = 0 := by
  simp [parameterPrimitive, parameterScale]

/-- Integrability follows from the explicit finite-limit primitive and its
nonnegative derivative, rather than being a hypothesis. -/
theorem integrable_parameterKernel_Ioi (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (parameterKernel A B) (Set.Ioi (0 : ℝ)) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (g := parameterPrimitive A B)
    (l := 2 / (3 * A ^ 2 * Real.sqrt B))
  · intro b _
    exact hasDerivAt_parameterPrimitive A B hA hB b
  · intro b _
    exact parameterKernel_nonneg A B b
  · exact tendsto_parameterPrimitive A B hA hB

/-- R08 (11), evaluated on the actual Lebesgue half-line. -/
theorem parameterKernel_integral_Ioi (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∫ b in Set.Ioi (0 : ℝ), 1 /
      ((A + B * b ^ 2) ^ 2 * Real.sqrt (A + B * b ^ 2))) =
        2 / (3 * A ^ 2 * Real.sqrt B) := by
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0 : ℝ)) (f := parameterPrimitive A B) (f' := parameterKernel A B)
    (fun b _ => hasDerivAt_parameterPrimitive A B hA hB b)
    (integrable_parameterKernel_Ioi A B hA hB)
    (tendsto_parameterPrimitive A B hA hB)
  simpa only [parameterKernel, parameterPrimitive_zero, sub_zero] using hint

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianParameterIntegral
