import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWParameterCondition
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWParameterSchedule
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem rhw_parameter_plan_value (d k s : ℕ) (a : GaussianDyadicArray d) :
    (rhwParameterPlan d k s a).value=
      ⟨rhwDyadicCondition d a,rhwDyadicGuard d s a,
        rhwDyadicIterations d (rhwDyadicGuard d s a) a,
        rhwFixedPrecision d k (rhwDyadicGuard d s a) a⟩ := by
  simp only [rhwParameterPlan,rhw_parameter_condition_value,rhw_parameter_schedule_value,
    rhwDyadicGuard,rhwDyadicIterations,rhwFixedPrecision]

private theorem plan_fee (d k s : ℕ) (a : GaussianDyadicArray d) :
    (rhwParameterPlan d k s a).charge≤rhwParameterBudget d k s a := by
  let C := rhwParameterInputWords d a
  let V := C+k.size+s.size+16
  let c := rhwParameterCondition d a
  let p := rhwParameterSchedule d k s c.value
  have hC : 16≤C := (rhw_parameter_input_envelope d a).1
  have hd : d.size≤C := (rhw_parameter_input_envelope d a).2.2
  have hc : c.value.size≤8*C := (rhw_parameter_condition_certificate d a).2.2.1
  have hcost := (rhw_parameter_condition_certificate d a).2.2.2
  have hs := (rhw_parameter_schedule_certificate d k s c.value).2.2.2.2
  have hU : d.size+k.size+s.size+c.value.size+16≤9*V := by dsimp only [V]; omega
  have hs' : p.charge≤(2:ℕ)^24*(9*V)^2 := hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU 2))
  have hc' : c.charge≤(2:ℕ)^24*V^3 := hcost.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [V]; omega) 3))
  have hV : 1≤V := by dsimp only [V]; omega
  have h23 : V^2≤V^3 := pow_le_pow_right₀ hV (by decide)
  change c.charge+p.charge≤(2:ℕ)^36*V^3
  nlinarith only [hc',hs',h23,Nat.zero_le (V^3)]

/-- G652: all guard/stopping/precision values and their own selection fee. -/
theorem rhw_parameter_plan_certificate : ∀ (d k s : ℕ) (a : GaussianDyadicArray d),
  let r := rhwParameterPlan d k s a
  let g := rhwDyadicGuard d s a
  r.value=⟨rhwDyadicCondition d a,g,rhwDyadicIterations d g a,rhwFixedPrecision d k g a⟩ ∧
    r.charge≤rhwParameterBudget d k s a := by
  intro d k s a
  exact ⟨rhw_parameter_plan_value d k s a,plan_fee d k s a⟩

theorem rhw_planned_run_value (d k s : ℕ) (a : GaussianDyadicArray d) :
    (rhwPlannedRun d k s a).value=rhwFixedGuardedRun d k s a := by
  simp only [rhwPlannedRun,rhw_parameter_plan_value,rhw_kernel_loop_value,
    rhwFixedGuardedRun,rhwFixedRun]

theorem rhw_planned_run_charge (d k s : ℕ) (a : GaussianDyadicArray d) :
    (rhwPlannedRun d k s a).charge≤rhwParameterBudget d k s a+
      rhwKernelLoopBound d k (rhwDyadicGuard d s a) (rhwDyadicIterations d (rhwDyadicGuard d s a) a) a := by
  simp only [rhwPlannedRun,rhw_parameter_plan_value]
  exact Nat.add_le_add (rhw_parameter_plan_certificate d k s a).2
    (rhw_kernel_loop_certificate d k (rhwDyadicGuard d s a) _ a).2

/-- G653: the selected parameters truly supply the old fixed result and its accuracy. -/
theorem rhw_planned_run_certificate : ∀ (d k s : ℕ) (a : GaussianDyadicArray d),
  let g := rhwDyadicGuard d s a
  let out := rhwPlannedRun d k s a
  out.value=rhwFixedGuardedRun d k s a ∧
    out.charge≤rhwParameterBudget d k s a+rhwKernelLoopBound d k g (rhwDyadicIterations d g a) a ∧
    0<(rhwFixedPhaseWords out.value).first ∧
    1/(2*(rhwDyadicCondition d a:ℝ)^2)≤rhwFixedValue out.value (Sum.inl ⟨0,by omega⟩) ∧
    |rhwDyadicWordAngle (rhwFixedPhaseWords out.value)-rhwHankelAngle d k (rhwDyadicCoefficients a)|≤1/(2:ℝ)^s := by
  intro d k s a
  dsimp only
  refine ⟨rhw_planned_run_value d k s a,rhw_planned_run_charge d k s a,?_⟩
  rw [rhw_planned_run_value]
  have h := rhw_fixed_guarded_certificate d k s a
  exact ⟨h.2.1,h.1,h.2.2⟩


/-- In particular, solver selection has no numeric input-exponent dependence. -/
theorem rhw_parameter_encoding_budget (d k s : ℕ) (a : GaussianDyadicArray d) :
    rhwParameterBudget d k s a≤
      (2:ℕ)^36*(gaussianArrayPayload a+d.size+k.size+s.size+32)^3 := by
  have h := rhw_parameter_input_payload d a
  unfold rhwParameterBudget
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
