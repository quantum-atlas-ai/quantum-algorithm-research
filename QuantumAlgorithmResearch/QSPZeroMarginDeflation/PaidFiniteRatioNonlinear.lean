import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioBudgets
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

private theorem paid_fee_parameters (d u t : ℕ) :
    let p := (paidFiniteRatioPlan d u t).value
    let A := paidFiniteRatioA d u t
    p.first≤32*A ∧ p.log≤32*A ∧ p.half≤32*A ∧ p.last≤32*A ∧
    p.first+p.last≤32*A ∧ p.k≤A ∧ p.s+2≤A := by
  have h := paid_finite_ratio_plan_certificate d u t
  have hs := congrArg GaussianParameterValues.s (paid_finite_ratio_plan_value d u t)
  have hu : u+2≤paidFiniteRatioA d u t := by dsimp [paidFiniteRatioA]; omega
  dsimp only at h ⊢
  change (paidFiniteRatioPlan d u t).value.s=u at hs
  omega

theorem paid_finite_ratio_actual_table_fee (d u t : ℕ) (input : GaussianDyadicArray d) :
    (paidFiniteRatioRun d u t input).ledger.tableCharge≤
      (2:ℕ)^84*2^(strictFiniteRatioGrid d u t)*(paidFiniteRatioA d u t)^5 := by
  let p := (paidFiniteRatioPlan d u t).value
  let A := paidFiniteRatioA d u t
  have h := paid_fee_parameters d u t
  have hA : 16≤A := by dsimp [A,paidFiniteRatioA]; omega
  have hk : p.k≤A := h.2.2.2.2.2.1
  have he : p.k=strictFiniteRatioGrid d u t := congrArg GaussianParameterValues.k (paid_finite_ratio_plan_value d u t)
  have h1 := (strict_retained_generated_table_fees A p.first p.k hA h.1 hk).1
  have h2 := (strict_retained_generated_table_fees A p.log p.k hA h.2.1 hk).1
  have h3 := (strict_retained_generated_table_fees A p.half p.k hA h.2.2.1 hk).1
  have h4 := (strict_retained_generated_table_fees A (p.first+p.last) p.k hA h.2.2.2.2.1 hk).1
  change (gaussianTableExpStorage p.first p.k).previous.tableCharge+
    (gaussianTableExpStorage p.log p.k).previous.tableCharge+
    (gaussianTableExpStorage p.half p.k).previous.tableCharge+
    (gaussianTableExpStorage (p.first+p.last) p.k).previous.tableCharge≤_
  calc
    _ ≤ 4*((2:ℕ)^82*2^p.k*A^5) := by omega
    _ = (2:ℕ)^84*2^p.k*A^5 := by norm_num; ring
    _ = _ := by rw [he]

theorem paid_finite_ratio_actual_log_fee (d u t : ℕ) (input : GaussianDyadicArray d) :
    (paidFiniteRatioRun d u t input).ledger.logCharge≤
      (2:ℕ)^72*2^(strictFiniteRatioGrid d u t)*(paidFiniteRatioA d u t)^5 := by
  let p := (paidFiniteRatioPlan d u t).value
  let A := paidFiniteRatioA d u t
  have h := paid_fee_parameters d u t
  have hA : 16≤A := by dsimp [A,paidFiniteRatioA]; omega
  change (strictFiniteRetainedLogArray (p.first+p.first) p.log (strictRetainedLogInputs d p input)).2.previous.charge≤_
  rw [show p.first+p.first=2*p.first by omega]
  have hf := strict_retained_log_array_fee A p.first p.log p.k (strictRetainedLogInputs d p input)
    hA h.1 h.2.1 h.2.2.2.2.2.1 (strict_retained_log_inputs_size d p input)
  apply hf.trans
  have he : p.k=strictFiniteRatioGrid d u t := congrArg GaussianParameterValues.k (paid_finite_ratio_plan_value d u t)
  rw [he]

/-- The negative-conjugate real budget prices this producer's actual nonlinear child. -/
theorem paid_finite_ratio_actual_split_algebra_fee (d u t : ℕ) (input : GaussianDyadicArray d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let r := paidFiniteRatioRun d u t input
    r.ledger.splitExpCharge+r.ledger.algebraCharge≤
      (2:ℕ)^118*2^(strictFiniteRatioGrid d u t)*(paidFiniteRatioA d u t)^7 := by
  let r := paidFiniteRatioRun d u t input
  let p := (paidFiniteRatioPlan d u t).value
  let A := paidFiniteRatioA d u t
  let xs := paidRatioNegativeValues d p input
  have h := paid_fee_parameters d u t
  have hA : 16≤A := by dsimp [A,paidFiniteRatioA]; omega
  have hkA : p.k≤A := h.2.2.2.2.2.1
  have hk : p.k=strictFiniteRatioGrid d u t := congrArg GaussianParameterValues.k (paid_finite_ratio_plan_value d u t)
  have hb := (paid_finite_ratio_actual_stage_budgets d u t input hP).2.2.2.2.1
  have hwords (j : Fin (2^p.k)) : GaussianScalarBits xs[j.val] (128*A) := (hb j).1
  have hreal (j : Fin (2^p.k)) : |(gaussianScalarDecode p.half xs[j.val]).re|≤((p.s+2:ℕ):ℝ) := (hb j).2
  have hf := strict_retained_split_array_fee A p.half (p.s+2) p.last p.k xs
    hA h.2.2.1 h.2.2.2.1 h.2.2.2.2.2.2 hkA hwords hreal
  have hp1 := (strict_retained_generated_table_fees A p.first p.k hA h.1 hkA).2
  have hp2 := (strict_retained_generated_table_fees A p.log p.k hA h.2.1 hkA).2
  have hp3 := (strict_retained_generated_table_fees A p.half p.k hA h.2.2.1 hkA).2
  have hp4 := (strict_retained_generated_table_fees A (p.first+p.last) p.k hA h.2.2.2.2.1 hkA).2
  have heq : r.ledger.splitExpCharge+r.ledger.algebraCharge=strictRetainedSplitArrayFees p.half (p.s+2) p.last xs+
      ((gaussianTableExpStorage p.first p.k).previous.previous.piCharge+
       (gaussianTableExpStorage p.log p.k).previous.previous.piCharge+
       (gaussianTableExpStorage p.half p.k).previous.previous.piCharge+
       (gaussianTableExpStorage (p.first+p.last) p.k).previous.previous.piCharge) := by
    dsimp only [r,p,xs,paidFiniteRatioRun,paidRatioNegativeValues,paidRatioNegativeRuns,
      strictRetainedThird,strictRetainedSecond,strictRetainedBins,strictRetainedLogs,strictRetainedLogInputs,strictRetainedFirst,strictRetainedPadding,
      strictRetainedSplitArrayFees,gaussianScanNatAdd]
    omega
  have hpi : (gaussianTableExpStorage p.first p.k).previous.previous.piCharge+
      (gaussianTableExpStorage p.log p.k).previous.previous.piCharge+
      (gaussianTableExpStorage p.half p.k).previous.previous.piCharge+
      (gaussianTableExpStorage (p.first+p.last) p.k).previous.previous.piCharge≤(2:ℕ)^62*A^5 := by
    norm_num only [Nat.reducePow] at hp1 hp2 hp3 hp4 ⊢
    omega
  have hN : 1≤(2:ℕ)^p.k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h57 : A^5≤A^7 := pow_le_pow_right₀ (by omega : 1≤A) (by decide)
  have hNA : A^5≤2^p.k*A^7 := h57.trans (Nat.le_mul_of_pos_left _ (by omega))
  dsimp only
  rw [heq]
  have ht : strictRetainedSplitArrayFees p.half (p.s+2) p.last xs+
      ((gaussianTableExpStorage p.first p.k).previous.previous.piCharge+
       (gaussianTableExpStorage p.log p.k).previous.previous.piCharge+
       (gaussianTableExpStorage p.half p.k).previous.previous.piCharge+
       (gaussianTableExpStorage (p.first+p.last) p.k).previous.previous.piCharge)≤(2:ℕ)^118*2^p.k*A^7 := by
    norm_num only [Nat.reducePow] at hf hpi ⊢
    nlinarith only [hf,hpi,hNA]
  exact ht.trans_eq (by rw [hk])

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
