module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.ODE.Gronwall

public section

/-!

# A boundary budget for the relative cut quotient
-/

set_option autoImplicit false

open Set

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder

private theorem hasDerivAt_cut_quotient {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [HasSummableGeomSeries A] (U V : ℝ → Aˣ) (LU LV : ℝ → A) (s : ℝ)
    (hU : HasDerivAt (fun t => (U t : A)) ((U s : A) * LU s) s)
    (hV : HasDerivAt (fun t => (V t : A)) ((V s : A) * LV s) s) :
    HasDerivAt (fun t => (U t : A) * (↑((V t)⁻¹) : A))
      ((U s : A) * (LU s - LV s) * (↑((V s)⁻¹) : A)) s := by
  have hinv : HasDerivAt (fun t => (↑((V t)⁻¹) : A))
      (-(LV s * (↑((V s)⁻¹) : A))) s := by
    have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) (V s)).comp_hasDerivAt s hV
    have he : (fun t => Ring.inverse (V t : A)) = fun t => (↑((V t)⁻¹) : A) :=
      funext fun t => Ring.inverse_unit (V t)
    dsimp only [Function.comp_def] at h
    rw [he] at h
    convert h using 1
    change -(LV s * (↑((V s)⁻¹) : A)) =
      -((↑((V s)⁻¹) : A) * ((V s : A) * LV s) * (↑((V s)⁻¹) : A))
    rw [← mul_assoc (↑((V s)⁻¹) : A) (V s : A), Units.inv_mul, one_mul]
  have he : (U s : A) * (LU s - LV s) * (↑((V s)⁻¹) : A) =
      ((U s : A) * LU s) * (↑((V s)⁻¹) : A) +
        (U s : A) * (-(LV s * (↑((V s)⁻¹) : A))) := by
    rw [mul_sub, sub_mul, sub_eq_add_neg, mul_neg, mul_assoc (U s : A) (LV s)]
  rw [he]
  exact hU.fun_mul hinv

private theorem norm_sub_one_le_of_growth {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (hOne : ‖(1 : A)‖ ≤ 1) (Q B : ℝ → A) {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (h0 : Q 0 = 1) (hQ : ∀ s, HasDerivAt Q (B s) s)
    (hB : ∀ s ∈ Ico 0 a, ‖B s‖ ≤ κ * ‖Q s‖) :
    ‖Q a - 1‖ ≤ Real.exp (κ * a) - 1 := by
  have hderiv (s : ℝ) : HasDerivAt (fun t => Q t - 1) (B s) s :=
    (hQ s).sub_const 1
  have hcont : Continuous (fun s => Q s - 1) :=
    continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
  have hinitial : ‖Q 0 - 1‖ ≤ 0 := by simp [h0]
  have hbound (s : ℝ) (hs : s ∈ Ico 0 a) :
      ‖B s‖ ≤ κ * ‖Q s - 1‖ + κ := by
    have hnorm : ‖Q s‖ ≤ ‖Q s - 1‖ + 1 := by
      calc
        ‖Q s‖ = ‖Q s - 1 + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖Q s - 1‖ + 1 := (norm_add_le _ _).trans (add_le_add le_rfl hOne)
    calc
      ‖B s‖ ≤ κ * ‖Q s‖ := hB s hs
      _ ≤ κ * (‖Q s - 1‖ + 1) := mul_le_mul_of_nonneg_left hnorm hκ
      _ = κ * ‖Q s - 1‖ + κ := by rw [mul_add, mul_one]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (a := (0 : ℝ)) (b := a) (δ := 0) (K := κ) (ε := κ)
    hcont.continuousOn (fun s _ => (hderiv s).hasDerivWithinAt) hinitial hbound a ⟨ha, le_rfl⟩
  by_cases hz : κ = 0
  · simpa only [hz, gronwallBound_K0, sub_zero, zero_mul, add_zero, Real.exp_zero, sub_self]
      using h
  · simpa only [gronwallBound_of_K_ne_0 hz, sub_zero, zero_mul, zero_add, div_self hz, one_mul]
      using h

/-- A bound on the transported difference of two right logarithmic derivatives
controls the relative quotient. This version transports by the left path. -/
theorem norm_cut_quotient_sub_one_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [HasSummableGeomSeries A] (hOne : ‖(1 : A)‖ ≤ 1)
    (U V : ℝ → Aˣ) (LU LV : ℝ → A) {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (h0 : U 0 = V 0)
    (hU : ∀ s, HasDerivAt (fun t => (U t : A)) ((U s : A) * LU s) s)
    (hV : ∀ s, HasDerivAt (fun t => (V t : A)) ((V s : A) * LV s) s)
    (hJ : ∀ s ∈ Ico 0 a, ‖(U s : A) * (LU s - LV s) * (↑((U s)⁻¹) : A)‖ ≤ κ) :
    ‖(U a : A) * (↑((V a)⁻¹) : A) - 1‖ ≤ Real.exp (κ * a) - 1 := by
  let Q (s : ℝ) : A := (U s : A) * (↑((V s)⁻¹) : A)
  let J (s : ℝ) : A := (U s : A) * (LU s - LV s) * (↑((U s)⁻¹) : A)
  have hQ (s : ℝ) : HasDerivAt Q (J s * Q s) s := by
    have hcancel : (↑((U s)⁻¹) : A) * ((U s : A) * (↑((V s)⁻¹) : A)) =
        (↑((V s)⁻¹) : A) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    simpa only [Q, J, mul_assoc, hcancel] using
      hasDerivAt_cut_quotient U V LU LV s (hU s) (hV s)
  refine norm_sub_one_le_of_growth hOne Q (fun s => J s * Q s) ha hκ ?_ hQ ?_
  · simp [Q, h0]
  · intro s hs
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hJ s hs) (norm_nonneg _))

/-- The relative quotient is controlled by transporting the difference of the
right logarithmic derivatives using only the right path. This version allows
the transport bound to be imposed solely on the exact path. -/
theorem norm_quotient_sub_one_le_of_exact_transport {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [HasSummableGeomSeries A] (hOne : ‖(1 : A)‖ ≤ 1)
    (U V : ℝ → Aˣ) (LU LV : ℝ → A) {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (h0 : U 0 = V 0)
    (hU : ∀ s, HasDerivAt (fun t => (U t : A)) ((U s : A) * LU s) s)
    (hV : ∀ s, HasDerivAt (fun t => (V t : A)) ((V s : A) * LV s) s)
    (hJ : ∀ s ∈ Ico 0 a, ‖(V s : A) * (LU s - LV s) * (↑((V s)⁻¹) : A)‖ ≤ κ) :
    ‖(U a : A) * (↑((V a)⁻¹) : A) - 1‖ ≤ Real.exp (κ * a) - 1 := by
  let Q (s : ℝ) : A := (U s : A) * (↑((V s)⁻¹) : A)
  let J (s : ℝ) : A := (V s : A) * (LU s - LV s) * (↑((V s)⁻¹) : A)
  have hQ (s : ℝ) : HasDerivAt Q (Q s * J s) s := by
    have hcancel : (↑((V s)⁻¹) : A) *
        ((V s : A) * ((LU s - LV s) * (↑((V s)⁻¹) : A))) =
        (LU s - LV s) * (↑((V s)⁻¹) : A) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    simpa only [Q, J, mul_assoc, hcancel] using
      hasDerivAt_cut_quotient U V LU LV s (hU s) (hV s)
  refine norm_sub_one_le_of_growth hOne Q (fun s => Q s * J s) ha hκ ?_ hQ ?_
  · simp [Q, h0]
  · intro s hs
    calc
      ‖Q s * J s‖ ≤ ‖Q s‖ * ‖J s‖ := norm_mul_le _ _
      _ ≤ ‖Q s‖ * κ := mul_le_mul_of_nonneg_left (hJ s hs) (norm_nonneg _)
      _ = κ * ‖Q s‖ := mul_comm _ _

end QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder
