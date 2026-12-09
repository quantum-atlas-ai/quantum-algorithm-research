import QuantumAlgorithmResearch.GibbsParentHamiltonian.ConvolvedClockDensity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Strict harmonic-clock lower bound from the actual positive convolution density. -/
open MeasureTheory Set Polynomial
open scoped BigOperators ENNReal
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The actual dimensionless thermal clock charges every nonempty open interval,
uniformly in the sense that no positive-temperature restriction is needed. -/
theorem harmonicClock_isOpenPosMeasure {β : ℝ} (hβ : 0 < β) :
    Measure.IsOpenPosMeasure (physicalConvolvedTimeLaw β) := by
  rw [physicalConvolvedTimeLaw_eq_unit_withDensity hβ]
  let f := fun t : ℝ => ENNReal.ofReal (2 * (sechConvAlpha 1 * sechTimeDensity 1 t))
  have hc : Continuous (fun t : ℝ => 2 * (sechConvAlpha 1 * sechTimeDensity 1 t)) :=
    continuous_const.mul (continuous_const.mul (sechTimeDensity_continuous (by norm_num)))
  have hpos (t : ℝ) : f t ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (mul_pos
      (sechConvAlpha_pos (by norm_num : (0:ℝ)<1)) (sechTimeDensity_pos (by norm_num) t)))).ne'
  have ha : volume ≪ volume.withDensity f :=
    withDensity_absolutelyContinuous' hc.measurable.ennreal_ofReal.aemeasurable (ae_of_all _ hpos)
  have hle : volume.withDensity f ≤ volume.withDensity
      (fun t : ℝ => ENNReal.ofReal (2 * sechGaussianConvolution 1 t)) :=
    withDensity_mono (ae_of_all _ fun t => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (sechConvAlpha_mul_le_sechGaussianConvolution (by norm_num) t)
        (by norm_num)))
  exact ⟨fun U hU hne hzero => (hU.measure_ne_zero volume hne)
    (ha (le_zero_iff.mp ((hle U).trans hzero.le)))⟩

/-- A phase variable traverses an infinite subset of the circle at any nonzero frequency. -/
theorem harmonicClock_phase_has_nonroot (p : ℂ[X]) (hp : p ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    ∃ t : ℝ, p.eval ((Circle.exp (ω*t) : Circle) : ℂ) ≠ 0 := by
  classical
  by_contra! h
  have hinj : InjOn (fun x : ℝ => (Circle.exp x : ℂ)) (Icc 0 Real.pi) := by
    intro x hx y hy hxy
    exact Circle.exp_injOn_Icc (by linarith [Real.pi_pos]) hx hy (Subtype.ext hxy)
  have hinf := (Icc_infinite Real.pi_pos).image hinj
  apply (Polynomial.finite_setOf_isRoot hp).not_infinite
  apply hinf.mono
  rintro _ ⟨t, _, rfl⟩
  have he : ω*(t/ω) = t := by field_simp
  simpa only [Set.mem_setOf_eq, IsRoot, he] using! h (t/ω)

/-- Strict positivity for every nonzero polynomial, proved rather than assumed. -/
theorem harmonicClock_integral_sq_pos {β ω : ℝ} (hβ : 0 < β) (hω : ω ≠ 0)
    (p : ℂ[X]) (hp : p ≠ 0) :
    0 < ∫ t : ℝ, ‖p.eval (Circle.exp (ω*t) : ℂ)‖^2 ∂physicalConvolvedTimeLaw β := by
  letI := physicalConvolvedTimeLaw_probability hβ
  letI := harmonicClock_isOpenPosMeasure hβ
  let f := fun z : ℂ => ‖p.eval z‖^2
  have hfc : Continuous f := p.continuous.norm.pow 2
  have hc : Continuous (fun t : ℝ => f (Circle.exp (ω*t) : ℂ)) :=
    hfc.comp (continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hfc.continuousOn
  have hi : Integrable (fun t : ℝ => f (Circle.exp (ω*t) : ℂ)) (physicalConvolvedTimeLaw β) :=
    Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun t => hC _ (by simp only [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe, le_refl]))
  obtain ⟨t, ht⟩ := harmonicClock_phase_has_nonroot p hp hω
  exact integral_pos_of_integrable_nonneg_nonzero hc hi (fun _ => sq_nonneg _)
    (x := t) (pow_ne_zero _ (norm_ne_zero_iff.mpr ht))

/-- The monic degree-s polynomial killing any s phases, with repeated nodes allowed. -/
noncomputable def harmonicClock_annihilator {s : ℕ} (z : Fin s → ℂ) : ℂ[X] :=
  ∏ j, (X-C (z j))

theorem harmonicClock_annihilator_spec {s : ℕ} (z : Fin s → ℂ) :
    (harmonicClock_annihilator z).natDegree = s ∧ harmonicClock_annihilator z ≠ 0 ∧
      ∀ j, (harmonicClock_annihilator z).eval (z j) = 0 := by
  classical
  unfold harmonicClock_annihilator
  refine ⟨by simp, Finset.prod_ne_zero_iff.mpr (fun j _ => X_sub_C_ne_zero _), ?_⟩
  intro j
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

open scoped ComplexConjugate
private def phaseMomentPair (u : Circle) (i j : ℕ) : ℂ :=
  (u:ℂ)^i * conj ((u:ℂ)^j)

private theorem phaseMomentPair_sub (u : Circle) (i j : ℕ) :
    phaseMomentPair u i j = (↑(u ^ ((i:ℤ) - j)) : ℂ) := by
  rw [zpow_sub, Circle.coe_mul, Circle.coe_inv_eq_conj]
  simp only [phaseMomentPair, zpow_natCast, Circle.coe_pow]

private theorem harmonicClock_sq_expansion (p : ℂ[X]) (m : ℕ) (hd : p.natDegree ≤ m)
    (u : Circle) :
    (↑(‖p.eval (u:ℂ)‖^2) : ℂ) =
    ∑ k ∈ (Finset.range (m+1)) ×ˢ (Finset.range (m+1)),
      (p.coeff k.1 * conj (p.coeff k.2)) * phaseMomentPair u k.1 k.2 := by
  have he : p.eval (u:ℂ) = ∑ i ∈ Finset.range (m+1), p.coeff i * (u:ℂ)^i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := m+1) (by omega)]
    simp [eval_finsetSum]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, he]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_product,
    phaseMomentPair]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Matching positive powers of the phase already matches the full Toeplitz
block; real weights need not be nonnegative for this implication. -/
private theorem harmonicClock_match_pairs {μ : Measure ℝ} (u : ℝ → Circle)
    (m s : ℕ) (z : Fin s → Circle) (w : Fin s → ℝ)
    (hm : ∀ n : ℕ, n ≤ m → (∫ t, (u t : ℂ)^n ∂μ) = ∑ k, (w k : ℂ) * (z k : ℂ)^n)
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    (∫ t, phaseMomentPair (u t) i j ∂μ) = ∑ k, (w k : ℂ) * phaseMomentPair (z k) i j := by
  simp only [phaseMomentPair_sub]
  by_cases h : j ≤ i
  · have h' : (i:ℤ)-j = ((i-j : ℕ):ℤ) := by omega
    simpa only [h', zpow_natCast, Circle.coe_pow] using hm (i-j) (by omega)
  · have h' : (i:ℤ)-j = -((j-i : ℕ):ℤ) := by omega
    simp only [h', zpow_neg, Circle.coe_inv_eq_conj, zpow_natCast, Circle.coe_pow,
      integral_conj, hm (j-i) (by omega), map_sum, map_mul, Complex.conj_ofReal]

/-- Moment matching is exact for every squared modulus of a polynomial of degree at most m. -/
theorem harmonicClock_poly_sq_of_moment_match {μ : Measure ℝ} [IsFiniteMeasure μ]
    (u : ℝ → Circle) (hu : Continuous u) (m s : ℕ) (z : Fin s → Circle) (w : Fin s → ℝ)
    (hm : ∀ n : ℕ, n ≤ m → (∫ t, (u t : ℂ)^n ∂μ) = ∑ k, (w k : ℂ) * (z k : ℂ)^n)
    (p : ℂ[X]) (hd : p.natDegree ≤ m) :
    (∫ t, ‖p.eval (u t : ℂ)‖^2 ∂μ) = ∑ k, w k * ‖p.eval (z k : ℂ)‖^2 := by
  classical
  let T := (Finset.range (m+1)) ×ˢ (Finset.range (m+1))
  let c := fun k : ℕ × ℕ => p.coeff k.1 * conj (p.coeff k.2)
  have hI (k : ℕ × ℕ) : Integrable (fun t => c k * phaseMomentPair (u t) k.1 k.2) μ := by
    apply Integrable.const_mul
    have h0 := continuous_subtype_val.comp hu
    have hc := (h0.pow k.1).mul (Complex.continuous_conj.comp (h0.pow k.2))
    exact Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun t => by
      change ‖(u t : ℂ)^k.1 * conj ((u t : ℂ)^k.2)‖ ≤ 1
      simp only [norm_mul, norm_pow, Complex.norm_conj, Circle.norm_coe, one_pow, mul_one, le_refl])
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← integral_complex_ofReal]
  simp only [harmonicClock_sq_expansion p m hd]
  change (∫ t, ∑ k ∈ T, c k * phaseMomentPair (u t) k.1 k.2 ∂μ) =
    ∑ a, (w a : ℂ) * ∑ k ∈ T, c k * phaseMomentPair (z a) k.1 k.2
  rw [integral_finsetSum T (fun k _ => hI k)]
  simp_rw [integral_const_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := T)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hks := Finset.mem_product.mp hk
  rw [harmonicClock_match_pairs u m s z w hm (by have := Finset.mem_range.mp hks.1; omega)
    (by have := Finset.mem_range.mp hks.2; omega), Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Sharp lower bound on positive harmonic moment quadrature for the true
thermal clock at all positive temperatures. No distinctness or sign assumption
on the nodes/real weights is necessary. This does not assert observability by
an arbitrary fixed physical generator. -/
theorem harmonicClock_card_lower_bound {β ω : ℝ} (hβ : 0 < β) (hω : ω ≠ 0)
    (m s : ℕ) (z : Fin s → Circle) (w : Fin s → ℝ)
    (hm : ∀ n : ℕ, n ≤ m →
      (∫ t, (Circle.exp (ω*t) : ℂ)^n ∂physicalConvolvedTimeLaw β) =
        ∑ k, (w k : ℂ) * (z k : ℂ)^n) :
    m+1 ≤ s := by
  letI := physicalConvolvedTimeLaw_probability hβ
  by_contra! hs
  let p := harmonicClock_annihilator (fun k => (z k : ℂ))
  obtain ⟨hd, hn, hz⟩ := harmonicClock_annihilator_spec (fun k => (z k : ℂ))
  have hpos := harmonicClock_integral_sq_pos hβ hω p hn
  have he := harmonicClock_poly_sq_of_moment_match (μ := physicalConvolvedTimeLaw β)
    (fun t => Circle.exp (ω*t)) (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
    m s z w hm p (hd.le.trans (by omega))
  simp only [p, hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Finset.sum_const_zero] at he
  linarith

#print axioms harmonicClock_card_lower_bound

end QuantumAlgorithmResearch.GibbsParentHamiltonian
