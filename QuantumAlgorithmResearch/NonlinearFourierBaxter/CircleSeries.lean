import QuantumAlgorithmResearch.NonlinearFourierBaxter.Wiener
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
open MeasureTheory

namespace L19

noncomputable section

/-- The additive boundary circle parameterized by angle. -/
abbrev Boundary := AddCircle (2 * Real.pi)

private instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The continuous boundary function of an absolutely convergent Fourier series. -/
def circleSeries (a : ℤ → ℂ) : C(Boundary, ℂ) := ∑' j, a j • fourier j

private theorem summable_series_norm (a : ℤ → ℂ) (ha : Summable fun j => ‖a j‖) :
    Summable fun j : ℤ => ‖(a j • fourier j : C(Boundary, ℂ))‖ := by
  simpa only [norm_smul, fourier_norm, mul_one] using ha

/-- Evaluating the continuous series commutes with its sum. -/
theorem circleSeries_apply (a : ℤ → ℂ) (ha : Summable fun j => ‖a j‖) (x : Boundary) :
    circleSeries a x = ∑' j, a j * fourier j x := by
  show (ContinuousMap.evalCLM ℂ x) (∑' j, a j • fourier j) = _
  rw [(ContinuousMap.evalCLM ℂ x).map_tsum (summable_series_norm a ha).of_norm]
  rfl

/-- Taking a fixed boundary Fourier coefficient is a continuous linear map. -/
def boundaryCoeff (n : ℤ) : C(Boundary, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => fourierCoeff f n
      map_add' := fun f g => congrFun
        (fourierCoeff.add
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) n
      map_smul' := fun c f => fourierCoeff.const_smul f c n }
    1 (fun f => by
      change ‖fourierCoeff f n‖ ≤ 1 * ‖f‖
      rw [fourierCoeff, one_mul]
      have h (x : Boundary) : ‖fourier (-n) x • f x‖ ≤ ‖f‖ := by
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
        exact ContinuousMap.norm_coe_le_norm f x
      simpa using (norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
        (Filter.Eventually.of_forall h)))

/-- Taking a boundary Fourier coefficient recovers the original sequence. -/
theorem fourierCoeff_circleSeries (a : ℤ → ℂ) (ha : Summable fun j => ‖a j‖) (n : ℤ) :
    fourierCoeff (circleSeries a) n = a n := by
  change boundaryCoeff n (∑' j, a j • fourier j) = a n
  rw [(boundaryCoeff n).map_tsum (summable_series_norm a ha).of_norm]
  simp only [map_smul]
  have h (j : ℤ) : a j • boundaryCoeff n (fourier j) = if j = n then a n else 0 := by
    change a j • fourierCoeff (fourier j : C(Boundary, ℂ)) n = _
    rw [fourierCoeff_fourier]
    by_cases hj : j = n
    · subst j
      simp
    · simp [hj, Ne.symm hj]
  simp_rw [h]
  exact (hasSum_ite_eq n (a n)).tsum_eq

/-- The Fourier series gives a multiplicative boundary evaluation for Wiener convolution. -/
theorem circleSeries_convolve (w : Weight) (a b : ℤ → ℂ)
    (ha : Summable (inputMass w a)) (hb : Summable (inputMass w b)) :
    circleSeries (convolve a b) = circleSeries a * circleSeries b := by
  have hnorm (c : ℤ → ℂ) (hc : Summable (inputMass w c)) : Summable fun j => ‖c j‖ :=
    hc.of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
      le_mul_of_one_le_right (norm_nonneg _) (w.one_le j)
  have hconv := hnorm _ (convolve_bound w a b ha hb).1
  ext z
  rw [ContinuousMap.mul_apply, circleSeries_apply _ hconv, circleSeries_apply _ (hnorm a ha),
    circleSeries_apply _ (hnorm b hb)]
  let f : ℤ → ℂ := fun j => a j * fourier j z
  let g : ℤ → ℂ := fun j => b j * fourier j z
  have hf : Summable fun j => ‖f j‖ := by
    simpa [f, norm_mul, fourier_apply, Circle.norm_coe] using hnorm a ha
  have hg : Summable fun j => ‖g j‖ := by
    simpa [g, norm_mul, fourier_apply, Circle.norm_coe] using hnorm b hb
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  let F : ℤ × ℤ → ℂ := fun p => f p.1 * g p.2
  have hF : Summable F := summable_mul_of_summable_norm hf hg
  have hE := e.summable_iff.mpr hF
  change (∑' j, convolve a b j * fourier j z) = (∑' j, f j) * (∑' j, g j)
  rw [tsum_mul_tsum_of_summable_norm hf hg, ← e.tsum_eq F]
  change (∑' j, convolve a b j * fourier j z) = ∑' p, (F ∘ e) p
  rw [hE.tsum_prod]
  apply tsum_congr
  intro j
  rw [convolve, ← tsum_mul_right]
  apply tsum_congr
  intro i
  have he : fourier j z = fourier i z * fourier (j - i) z := by
    rw [← fourier_add, add_sub_cancel]
  simp only [Function.comp_apply, F, f, g, e, Equiv.coe_fn_mk, he]
  ring

/-- Reflection on the coefficient side is pointwise complex conjugation on the boundary. -/
theorem circleSeries_reflect (w : Weight) (a : ℤ → ℂ) (ha : Summable (inputMass w a))
    (z : Boundary) : circleSeries (reflect a) z = star (circleSeries a z) := by
  have hnorm (c : ℤ → ℂ) (hc : Summable (inputMass w c)) : Summable fun j => ‖c j‖ :=
    hc.of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
      le_mul_of_one_le_right (norm_nonneg _) (w.one_le j)
  rw [circleSeries_apply _ (hnorm _ (reflect_mass w a ha).1),
    circleSeries_apply _ (hnorm a ha), tsum_star]
  let f : ℤ → ℂ := fun j => reflect a j * fourier j z
  rw [show (∑' j, reflect a j * fourier j z) = ∑' j, f (-j) from
    ((Equiv.neg ℤ).tsum_eq f).symm]
  apply tsum_congr
  intro j
  simp [f, reflect, mul_comm]

/-- The squared mass of any finite set of Fourier coefficients is bounded by
the square of any uniform bound on the boundary function. -/
theorem finite_bessel (f : C(Boundary, ℂ)) (J : Finset ℤ) (σ : ℝ)
    (hf : ∀ z, ‖f z‖ ≤ σ) :
    ∑ j ∈ J, ‖fourierCoeff f j‖ ^ 2 ≤ σ ^ 2 := by
  let v := f.toLp 2 AddCircle.haarAddCircle ℂ
  have hv : fourierCoeff v = fourierCoeff f := funext (fourierCoeff_toLp f)
  have hs := hasSum_sq_fourierCoeff v
  rw [hv] at hs
  refine (hs.summable.sum_le_tsum J (fun j _ => sq_nonneg _)).trans ?_
  rw [hs.tsum_eq]
  have hae : ∀ᵐ z ∂AddCircle.haarAddCircle, (v : Boundary → ℂ) z = f z :=
    ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle f
  have hInt : Integrable (fun _ : Boundary => σ ^ 2) AddCircle.haarAddCircle := integrable_const _
  have hle : ∀ᵐ z ∂AddCircle.haarAddCircle, ‖v z‖ ^ 2 ≤ σ ^ 2 := by
    filter_upwards [hae] with z hz
    rw [hz]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf z) _
  simpa using integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    hInt hle

end

end L19
