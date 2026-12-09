import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioBudgets
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators
theorem paid_finite_ratio_actual_fft_fee (d u t : ℕ) (input : GaussianDyadicArray d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let p := (paidFiniteRatioPlan d u t).value
    let f := strictRetainedFirst d p input
    let s := strictRetainedSecond d p input
    let q := strictRetainedThird d p input
    let l := paidRatioFourth d p input
    f.previous.previous.binary.charge+s.previous.previous.binary.charge+q.previous.previous.binary.charge+l.previous.previous.binary.charge+
    (f.previous.previous.controlCharge+s.previous.previous.controlCharge+q.previous.previous.controlCharge+l.previous.previous.controlCharge) ≤
      (2:ℕ)^40*2^(strictFiniteRatioGrid d u t)*(paidFiniteRatioA d u t)^3 := by
  let p := (paidFiniteRatioPlan d u t).value
  let A := paidFiniteRatioA d u t
  have h := paid_finite_ratio_plan_certificate d u t
  have hA : 16≤A := by dsimp [A,paidFiniteRatioA]; omega
  have hk : p.k=strictFiniteRatioGrid d u t := congrArg GaussianParameterValues.k (paid_finite_ratio_plan_value d u t)
  have hkA : p.k≤A := by dsimp [A,paidFiniteRatioA]; omega
  have hi := paid_finite_ratio_actual_stage_budgets d u t input hP
  have hwide : 16≤4*A := by omega
  have ha : p.first≤32*(4*A) := by have hb : p.first≤32*A := h.2.2.2.2.2.2.2.1; omega
  have hq : p.log≤32*(4*A) := by have hb : p.log≤32*A := h.2.2.2.2.2.2.2.2.1; omega
  have hc : p.half≤32*(4*A) := by have hb : p.half≤32*A := h.2.2.2.2.2.2.2.2.2.1; omega
  have hb : p.first+p.last≤32*(4*A) := by have hh : p.first+p.last≤32*A := h.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hkw : p.k≤4*A := by omega
  have h1 := (strict_retained_live_fft_coarse_fee (4*A) p.first p.k (128*A) (strictRetainedPadding d p input).values
    hwide ha hkw (by omega) hi.1).1
  have h2 := (strict_retained_live_fft_coarse_fee (4*A) p.log p.k (128*A) (strictRetainedLogs d p input).2.previous.values
    hwide hq hkw (by omega) hi.2.2.1).2
  have h3 := (strict_retained_live_fft_coarse_fee (4*A) p.half p.k (128*A) (strictRetainedBins d p input).values
    hwide hc hkw (by omega) hi.2.2.2.1).1
  have h4 := (strict_retained_live_fft_coarse_fee (4*A) (p.first+p.last) p.k (293*A) (paidRatioProductValues d p input)
    hwide hb hkw (by omega) hi.2.2.2.2.2.2).2
  change (strictRetainedFirst d p input).previous.previous.binary.charge+
    (strictRetainedSecond d p input).previous.previous.binary.charge+
    (strictRetainedThird d p input).previous.previous.binary.charge+
    (paidRatioFourth d p input).previous.previous.binary.charge+
    ((strictRetainedFirst d p input).previous.previous.controlCharge+
     (strictRetainedSecond d p input).previous.previous.controlCharge+
     (strictRetainedThird d p input).previous.previous.controlCharge+
     (paidRatioFourth d p input).previous.previous.controlCharge) ≤ _
  have ht : (strictRetainedFirst d p input).previous.previous.binary.charge+
    (strictRetainedSecond d p input).previous.previous.binary.charge+
    (strictRetainedThird d p input).previous.previous.binary.charge+
    (paidRatioFourth d p input).previous.previous.binary.charge+
    ((strictRetainedFirst d p input).previous.previous.controlCharge+
     (strictRetainedSecond d p input).previous.previous.controlCharge+
     (strictRetainedThird d p input).previous.previous.controlCharge+
     (paidRatioFourth d p input).previous.previous.controlCharge) ≤ (2:ℕ)^40*2^p.k*A^3 := by
    change (strictRetainedFirst d p input).previous.previous.binary.charge+(strictRetainedFirst d p input).previous.previous.controlCharge≤_ at h1
    change (strictRetainedSecond d p input).previous.previous.binary.charge+(strictRetainedSecond d p input).previous.previous.controlCharge≤_ at h2
    change (strictRetainedThird d p input).previous.previous.binary.charge+(strictRetainedThird d p input).previous.previous.controlCharge≤_ at h3
    change (paidRatioFourth d p input).previous.previous.binary.charge+(paidRatioFourth d p input).previous.previous.controlCharge≤_ at h4
    simp only [mul_pow] at h1 h2 h3 h4
    norm_num only [Nat.reducePow] at h1 h2 h3 h4 ⊢
    nlinarith only [h1,h2,h3,h4]
  exact ht.trans_eq (by rw [hk])


end QuantumAlgorithmResearch.QSPZeroMarginDeflation
