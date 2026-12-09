import QuantumAlgorithmResearch.GibbsParentHamiltonian.VarianceClockFourthMoment

/-! A signed Hermite comparison for the exponentially growing physical fourth derivative.
Only two cosh integrals are used. There is no unsigned fourth-moment overestimate. -/
open MeasureTheory
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Signed quadrature defect of the fourth primitive cosh(cu)/c^4. -/
noncomputable def varianceClockTiltJ (c m : ℝ) :=
  (m - Real.cosh (c*varianceClockRadius))/c^4

private theorem exp_abs_majorize (x : ℝ) {η : ℝ} (hη : 0 < η) :
    Real.exp |x| ≤ Real.cosh x + η + (Real.cosh (2*x)-1)/(8*η) := by
  have hE : Real.exp |x| = Real.cosh x + |Real.sinh x| := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx,abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx),Real.cosh_add_sinh]
    · rw [abs_of_neg (lt_of_not_ge hx),abs_of_nonpos (Real.sinh_nonpos_iff.mpr (le_of_not_ge hx)),
        ← Real.cosh_neg x, ← Real.sinh_neg x,Real.cosh_add_sinh]
  rw [hE,Real.cosh_two_mul]
  have hb : |Real.sinh x| ≤ η + (Real.sinh x)^2/(4*η) := by
    have hh : |Real.sinh x| - η ≤ (Real.sinh x)^2/(4*η) := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [sq_nonneg (|Real.sinh x| - 2*η), sq_abs (Real.sinh x)]
    linarith
  have hR : (Real.cosh x^2+Real.sinh x^2-1)/(8*η) = Real.sinh x^2/(4*η) := by
    rw [show Real.cosh x^2+Real.sinh x^2-1 = 2*Real.sinh x^2 by linarith [Real.cosh_sq_sub_sinh_sq x]]
    ring
  rw [hR]
  linarith

private theorem defect_smul (a : ℝ) (f : ℝ → ℝ) :
    varianceClockHermiteDefect (fun u => a*f u) = a*varianceClockHermiteDefect f := by
  simp only [varianceClockHermiteDefect,integral_const_mul]
  ring

private theorem defect_add {f g : ℝ → ℝ} (hf : Integrable f (physicalConvolvedTimeLaw 1))
    (hg : Integrable g (physicalConvolvedTimeLaw 1)) :
    varianceClockHermiteDefect (fun u => f u + g u) = varianceClockHermiteDefect f + varianceClockHermiteDefect g := by
  simp only [varianceClockHermiteDefect,integral_add hf hg]
  ring

private theorem defect_sub {f g : ℝ → ℝ} (hf : Integrable f (physicalConvolvedTimeLaw 1))
    (hg : Integrable g (physicalConvolvedTimeLaw 1)) :
    varianceClockHermiteDefect (fun u => f u - g u) = varianceClockHermiteDefect f - varianceClockHermiteDefect g := by
  simp only [varianceClockHermiteDefect,integral_sub hf hg]
  ring

/-- Exponentially tilted signed Peano budget. The cosh integral values M1,M2
may be computed from the physical clock MGF at c and 2c respectively. -/
theorem varianceClockHermiteDefect_abs_le_tilted {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hi : Integrable f (physicalConvolvedTimeLaw 1)) {A c η M1 M2 : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (hη : 0 < η)
    (h1 : Integrable (fun u : ℝ => Real.cosh (c*u)) (physicalConvolvedTimeLaw 1))
    (h2 : Integrable (fun u : ℝ => Real.cosh ((2*c)*u)) (physicalConvolvedTimeLaw 1))
    (hm1 : (∫ u, Real.cosh (c*u) ∂physicalConvolvedTimeLaw 1) = M1)
    (hm2 : (∫ u, Real.cosh ((2*c)*u) ∂physicalConvolvedTimeLaw 1) = M2)
    (h4 : ∀ u, |iteratedDeriv 4 f u| ≤ A*Real.exp (c*|u|)) :
    |varianceClockHermiteDefect f| ≤ A*(varianceClockTiltJ c M1 + η*(5/1536) +
      (varianceClockTiltJ (2*c) M2 - 5/1536)/(8*η)) := by
  let μ := physicalConvolvedTimeLaw 1
  let P := fun u : ℝ => (1/24:ℝ)*u^4
  let D := fun s u : ℝ => (s^4)⁻¹ * Real.cosh (s*u)
  let α := (8*η)⁻¹
  let g := fun u : ℝ => (D c u + η*P u) + α*(D (2*c) u - P u)
  have hP : ContDiff ℝ 4 P := by dsimp only [P]; fun_prop
  have hD (s : ℝ) : ContDiff ℝ 4 (D s) := by dsimp only [D]; fun_prop
  have hP4 (u) : iteratedDeriv 4 P u = 1 := by
    dsimp only [P]
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  have hD4 (s u : ℝ) (hs : 0 < s) : iteratedDeriv 4 (D s) u = Real.cosh (s*u) := by
    dsimp only [D]
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul Real.contDiff_cosh,
      show iteratedDeriv 4 Real.cosh = Real.cosh from Real.iteratedDeriv_even_cosh 2]
    field_simp
  have c1 : ContDiff ℝ 4 (fun u => η*P u) := contDiff_const.mul hP
  have c2 : ContDiff ℝ 4 (fun u => D (2*c) u - P u) := (hD _).sub hP
  have c3 : ContDiff ℝ 4 (fun u => α*(D (2*c) u - P u)) := contDiff_const.mul c2
  have c4 : ContDiff ℝ 4 (fun u => D c u + η*P u) := (hD c).add c1
  have hg : ContDiff ℝ 4 g := c4.add c3
  have hj (u : ℝ) : iteratedDeriv 4 g u =
      Real.cosh (c*u) + η + (Real.cosh (2*(c*u))-1)/(8*η) := by
    dsimp only [g]
    rw [iteratedDeriv_fun_add c4.contDiffAt c3.contDiffAt,iteratedDeriv_fun_add (hD _).contDiffAt c1.contDiffAt,
      iteratedDeriv_const_mul_field η P,iteratedDeriv_const_mul_field α (fun v => D (2*c) v-P v),iteratedDeriv_fun_sub (hD _).contDiffAt hP.contDiffAt,
      hP4,hD4 c u hc,hD4 (2*c) u (by positivity)]
    dsimp [α]; ring
  have hPi : Integrable P μ := (varianceClock_unit_pow_integrable 4).const_mul _
  have hD1 : Integrable (D c) μ := h1.const_mul _
  have hD2 : Integrable (D (2*c)) μ := h2.const_mul _
  have hgi : Integrable g μ := (hD1.add (hPi.const_mul η)).add ((hD2.sub hPi).const_mul α)
  have hbound := varianceClockHermiteDefect_abs_le_majorant hf (contDiff_const.mul hg)
    hi (hgi.const_mul A) (fun u => by
      rw [iteratedDeriv_const_mul_field, hj]
      have he := exp_abs_majorize (c*u) hη
      rw [abs_mul,abs_of_pos hc] at he
      exact (h4 u).trans (mul_le_mul_of_nonneg_left he hA))
  have hDJ (s m : ℝ) (hm : (∫ u,Real.cosh (s*u) ∂μ) = m) :
      varianceClockHermiteDefect (D s) = varianceClockTiltJ s m := by
    dsimp only [D,varianceClockHermiteDefect,varianceClockTiltJ]
    rw [integral_const_mul,hm,mul_neg,Real.cosh_neg]
    ring
  have hlin : varianceClockHermiteDefect g = varianceClockTiltJ c M1 + η*(5/1536) +
      (varianceClockTiltJ (2*c) M2 - 5/1536)/(8*η) := by
    dsimp only [g]
    rw [defect_add (f := fun u => D c u + η*P u) (g := fun u => α*(D (2*c) u-P u))
      (hD1.add (hPi.const_mul η)) ((hD2.sub hPi).const_mul α),
      defect_add (f := D c) (g := fun u => η*P u) hD1 (hPi.const_mul η),
      defect_smul η P,defect_smul α (fun u => D (2*c) u - P u),defect_sub hD2 hPi,
      hDJ c M1 hm1,hDJ (2*c) M2 hm2,show varianceClockHermiteDefect P=5/1536 from varianceClock_defect_quartic_unit]
    dsimp [α]; ring
  simpa only [defect_smul,hlin] using hbound

#print axioms varianceClockHermiteDefect_abs_le_tilted
end QuantumAlgorithmResearch.GibbsParentHamiltonian
