import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramDyadicGridBudget
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramFFTOriginal
set_option backward.isDefEq.respectTransparency false
/-! The original zero-floor Fourier program consumes the explicit Nat grid.
Only the sample selection is discrete here; finite arithmetic is not asserted. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G483: canonical coefficient approximation at this computed, not chosen, k. -/
theorem strict_gram_dyadic_grid_endpoint : ∀ (d u t : ℕ) (p : Fin (d + 1) → ℂ), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  let k := strictGramDyadicGrid d u t
  let out := strictGramDyadicOutput p u t
  1 ≤ k ∧ 2 * d < 2 ^ k ∧
  2 ^ k ≤ 1048576 * (d + 1) * (3 * (d + 1).size + u + t + 5) * 2 ^ ((u + 2) / 2) ∧
  ∃ Q : Polynomial ℂ, Q.natDegree ≤ d ∧
    0 < (Q.eval 0).re ∧ (Q.eval 0).im = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) ∧
    out.natDegree ≤ d ∧
    (∀ l : Fin (d + 1), ‖out.coeff l.val - Q.coeff l.val‖ ≤ 1 / (2 : ℝ) ^ t) := by
  intro d u t p hd hP
  let δ := 1 / (2 : ℝ)^(u+1)
  let δ0 := 1 / (2 : ℝ)^u
  let ε := 1 / (2 : ℝ)^t
  let M := generalFloorScale p
  let k := strictGramDyadicGrid d u t
  let τ := ε / (2*M)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ0 : 0 < δ0 := by dsimp only [δ0]; positivity
  have hδle : δ ≤ δ0 := by
    apply one_div_le_one_div_of_le (by positivity : 0 < (2 : ℝ)^u)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ u)
  have hδ1 : δ ≤ 1 :=
    (div_le_one (by positivity : 0 < (2 : ℝ)^(u+1))).mpr (one_le_pow₀ (by norm_num))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 :=
    (div_le_one (by positivity : 0 < (2 : ℝ)^t)).mpr (one_le_pow₀ (by norm_num))
  have hP1 : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 := by
    intro z hz
    exact (hP z hz).trans (sub_le_self 1 hδ0.le)
  have hstrict : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1-δ := by
    intro z hz
    exact (hP z hz).trans (sub_le_sub_left hδle 1)
  have hg := strict_gram_dyadic_grid_size d u t
  have hb : strictGramFFTErrorBound d M δ k ≤ τ :=
    (strict_gram_dyadic_grid_budget d u t p hd hP1).2
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM : 0 < M := by linarith
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτhalf : τ ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*M)).mpr
    nlinarith only [hε1, hM2]
  obtain ⟨Q, hQd, hQre, hQim, hQclosed, hQcircle, hout, hcoeff, _hres⟩ :=
    strict_gram_fft_original_certificate d k p δ τ hd hδ hδ1 hstrict hg.1 hg.2.1 hτ.le hτhalf hb
  have hsqrt : Real.sqrt M ≤ M := by
    have hh := Real.sqrt_le_sqrt (show M ≤ M^2 by nlinarith only [hM2])
    simpa only [Real.sqrt_sq hM.le] using hh
  have hscale : 2*Real.sqrt M*τ ≤ ε := by
    calc
      _ ≤ 2*M*τ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hτ.le
      _ = ε := by dsimp only [τ]; field_simp
  refine ⟨hg.1, hg.2.1, hg.2.2, Q, hQd, hQre, hQim, hQclosed, hQcircle, hout, ?_⟩
  intro l
  exact (hcoeff l).trans hscale

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
