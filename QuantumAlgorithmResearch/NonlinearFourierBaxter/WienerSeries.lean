import QuantumAlgorithmResearch.NonlinearFourierBaxter.Pinned
import QuantumAlgorithmResearch.NonlinearFourierBaxter.CircleSeries

namespace L19

noncomputable section

/-- Absolute summability in the weighted Wiener norm allows both
coefficientwise summation and evaluation of the sum on the boundary. -/
theorem wiener_series (w : Weight) (a : ℕ → ℤ → ℂ)
    (ha : ∀ k, WienerSummable w (a k))
    (h : Summable fun k => wienerNorm w (a k)) :
    WienerSummable w (fun j => ∑' k, a k j) ∧
      ∀ z, circleSeries (fun j => ∑' k, a k j) z = ∑' k, circleSeries (a k) z := by
  let m : ℕ × ℤ → ℝ := fun p => inputMass w (a p.1) p.2
  have hmass : Summable m :=
    (summable_prod_of_nonneg (fun p => inputMass_nonneg w (a p.1) p.2)).2 ⟨ha, h⟩
  let e := Equiv.prodComm ℤ ℕ
  have hflip : Summable (m ∘ e) := e.summable_iff.mpr hmass
  have hn (j : ℤ) : Summable fun k => ‖a k j‖ :=
    (hflip.prod_factor j).of_nonneg_of_le (fun _ => norm_nonneg _) fun k =>
      le_mul_of_one_le_right (norm_nonneg _) (w.one_le j)
  have hle (j : ℤ) : inputMass w (fun i => ∑' k, a k i) j ≤ ∑' k, (m ∘ e) (j, k) := by
    change ‖∑' k, a k j‖ * w.value j ≤ ∑' k, ‖a k j‖ * w.value j
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hn j)) (w.nonneg j)
  have hs : WienerSummable w (fun j => ∑' k, a k j) :=
    hflip.prod.of_nonneg_of_le (inputMass_nonneg w _) hle
  have hnorm (b : ℤ → ℂ) (hb : WienerSummable w b) : Summable fun j => ‖b j‖ :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
      le_mul_of_one_le_right (norm_nonneg _) (w.one_le j)
  refine ⟨hs, fun z => ?_⟩
  rw [circleSeries_apply _ (hnorm _ hs)]
  have heval : (∑' k, circleSeries (a k) z) = ∑' k, ∑' j, a k j * fourier j z :=
    tsum_congr fun k => circleSeries_apply _ (hnorm _ (ha k)) z
  rw [heval]
  simp_rw [← tsum_mul_right]
  let f : ℕ × ℤ → ℂ := fun p => a p.1 p.2 * fourier p.2 z
  have hnf : Summable fun p => ‖f p‖ := hmass.of_nonneg_of_le
    (fun _ => norm_nonneg _) fun p => by
      rw [show ‖f p‖ = ‖a p.1 p.2‖ by simp [f, fourier_apply, Circle.norm_coe]]
      exact le_mul_of_one_le_right (norm_nonneg _) (w.one_le p.2)
  have hf := hnf.of_norm
  have hflipF := e.summable_iff.mpr hf
  change (∑' j : ℤ, ∑' k : ℕ, (f ∘ e) (j, k)) = ∑' k : ℕ, ∑' j : ℤ, f (k, j)
  rw [← hflipF.tsum_prod, show (∑' p, (f ∘ e) p) = ∑' p, f p from e.tsum_eq f,
    hf.tsum_prod]

/-- The convolution power uses the zero-frequency unit as its zeroth term. -/
def convolutionPower (a : ℤ → ℂ) : ℕ → ℤ → ℂ
  | 0 => e₀
  | k + 1 => convolve a (convolutionPower a k)

/-- The zero-frequency unit has weighted mass one. -/
theorem wiener_unit (w : Weight) : WienerSummable w e₀ ∧ wienerNorm w e₀ = 1 := by
  have h (j : ℤ) : inputMass w e₀ j = if j = 0 then 1 else 0 := by
    by_cases hj : j = 0
    · subst j
      simp [inputMass, e₀, w.zero]
    · simp [inputMass, e₀, hj]
  exact ⟨(hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun j => (h j).symm,
    (tsum_congr h).trans (hasSum_ite_eq 0 (1 : ℝ)).tsum_eq⟩

/-- Submultiplicativity controls every convolution power. -/
theorem convolutionPower_bound (w : Weight) (a : ℤ → ℂ) (ha : WienerSummable w a) (k : ℕ) :
    WienerSummable w (convolutionPower a k) ∧
      wienerNorm w (convolutionPower a k) ≤ wienerNorm w a ^ k := by
  induction k with
  | zero => exact ⟨(wiener_unit w).1, by rw [convolutionPower, (wiener_unit w).2, pow_zero]⟩
  | succ k hk =>
    have hc := convolve_bound w a (convolutionPower a k) ha hk.1
    exact ⟨hc.1, hc.2.trans (by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hk.2 (tsum_nonneg (inputMass_nonneg w a)))⟩

/-- Convolution powers evaluate to ordinary scalar powers on the circle. -/
theorem circleSeries_convolutionPower (w : Weight) (a : ℤ → ℂ) (ha : WienerSummable w a)
    (k : ℕ) (z : Boundary) : circleSeries (convolutionPower a k) z = circleSeries a z ^ k := by
  induction k with
  | zero =>
    rw [convolutionPower, pow_zero, circleSeries_apply _ (by
      refine (hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun j => ?_
      by_cases hj : j = 0 <;> simp [e₀, hj])]
    rw [tsum_eq_single 0]
    · simp [e₀]
    · intro j hj
      simp [e₀, hj]
  | succ k hk =>
    rw [convolutionPower, circleSeries_convolve w a _ ha (convolutionPower_bound w a ha k).1,
      ContinuousMap.mul_apply, hk, pow_succ']

/-- Scaling all Fourier coefficients scales their weighted norm by the
absolute value of the scalar. -/
theorem wiener_smul_mass (w : Weight) (a : ℤ → ℂ) (ha : WienerSummable w a) (c : ℂ) :
    WienerSummable w (c • a) ∧ wienerNorm w (c • a) = ‖c‖ * wienerNorm w a := by
  have h (j : ℤ) : inputMass w (c • a) j = ‖c‖ * inputMass w a j := by
    simp [inputMass, mul_assoc]
  exact ⟨(ha.mul_left ‖c‖).congr fun j => (h j).symm,
    (tsum_congr h).trans tsum_mul_left⟩

/-- Scaling the coefficients commutes with boundary evaluation. -/
theorem circleSeries_smul_apply (w : Weight) (a : ℤ → ℂ) (ha : WienerSummable w a)
    (c : ℂ) (z : Boundary) : circleSeries (c • a) z = c * circleSeries a z := by
  have hn (b : ℤ → ℂ) (hb : WienerSummable w b) : Summable fun j => ‖b j‖ :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
      le_mul_of_one_le_right (norm_nonneg _) (w.one_le j)
  rw [circleSeries_apply _ (hn _ (wiener_smul_mass w a ha c).1),
    circleSeries_apply _ (hn _ ha), ← tsum_mul_left]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

end

end L19
