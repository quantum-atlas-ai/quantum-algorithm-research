import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRationalRatioLaurent
set_option backward.isDefEq.respectTransparency false
/-! Both target guards and the existing seventeen-entry denominator builder
are charged. Evaluating the rational function is not part of this builder fee. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem rational_fee_join (g c B : ℕ) (hg : g≤64*B) (hc : c≤(2:ℕ)^130*B) :
    g+c≤(2:ℕ)^132*B := by
  norm_num only [Nat.reducePow] at hc ⊢
  omega

theorem strict_rational_ratio_charge_eq (d u t : ℕ) (input : GaussianDyadicArray d) :
    (strictRationalRatioRun d u t input).charge=(strictRootSafeTargetRun u t).charge+
      (strictRootSafeRun d u (t+strictRootSafeGuard u) input).charge := by
  dsimp only [strictRationalRatioRun]
  rw [strict_root_safe_target_value]

/-- G544: the same finite denominator and its own paid construction envelope. -/
theorem strict_rational_ratio_resource_endpoint : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let T := t+strictRootSafeGuard u+strictRootSafeGuard u
  let k := strictGramUniformGrid d u (T+2)
  let A := strictFiniteRetainedA d u T
  let L := gaussianArrayPayload input
  let r := strictRationalRatioRun d u t input
  r.denominator.previous.output=(strictFiniteRetainedRun d u T input).output ∧
  2^k≤1048576*(d+1)*(4*(d+1).size+u+T+9)*2^((u+2)/2) ∧
  r.denominator.previous.output.coefficients.toArray.size=d+1 ∧
  r.charge≤(2:ℕ)^132*(L^2+2^k*A^7) ∧
  r.charge≤(2:ℕ)^152*(L^2+(d+1)*(4*(d+1).size+u+T+9)*2^((u+2)/2)*A^7) := by
  intro d u t input hd hP
  let T := t+strictRootSafeGuard u+strictRootSafeGuard u
  let k := strictGramUniformGrid d u (T+2)
  let A := strictFiniteRetainedA d u T
  let L := gaussianArrayPayload input
  let B := L^2+2^k*A^7
  let C := (d+1)*(4*(d+1).size+u+T+9)*2^((u+2)/2)
  let r := strictRationalRatioRun d u t input
  have hr := strict_root_safe_resource_endpoint d u (t+strictRootSafeGuard u) input hd hP
  have hA : 16≤A := by dsimp [A,strictFiniteRetainedA]; omega
  have hguard : u+t+4≤A := by dsimp [A,strictFiniteRetainedA,T]; omega
  have hpow : (u+t+4)^2≤A^2 := Nat.pow_le_pow_left hguard 2
  have h27 : A^2≤A^7 := pow_le_pow_right₀ (by omega) (by decide)
  have hscale : A^7≤2^k*A^7 := Nat.le_mul_of_pos_left _ (by positivity)
  have htop : (u+t+4)^2≤B := by dsimp only [B]; omega
  have hg : (strictRootSafeTargetRun u t).charge≤64*B :=
    (strict_root_safe_target_charge u t).trans (Nat.mul_le_mul_left 64 htop)
  have hc : (strictRootSafeRun d u (t+strictRootSafeGuard u) input).charge≤(2:ℕ)^130*B := hr.2.2.2.2.2.1
  have hfee : r.charge≤(2:ℕ)^132*B :=
    (strict_rational_ratio_charge_eq d u t input).trans_le (rational_fee_join _ _ B hg hc)
  refine ⟨?_,hr.1,r.denominator.previous.output.coefficients.size_toArray,hfee,?_⟩
  · dsimp only [strictRationalRatioRun]
    rw [strict_root_safe_target_value]
    exact strict_root_safe_output_eq d u (t+strictRootSafeGuard u) input
  · have hN : 2^k≤1048576*C := by simpa only [C,Nat.mul_assoc] using hr.1
    have hm := Nat.mul_le_mul_right (A^7) hN
    apply hfee.trans
    change (2:ℕ)^132*(L^2+2^k*A^7)≤(2:ℕ)^152*(L^2+C*A^7)
    norm_num only [Nat.reducePow]
    nlinarith only [hm]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
