import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioComponents
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators
def paidRatioFFTCharge (d : ℕ) (p : GaussianParameterValues) (input : GaussianDyadicArray d) : ℕ :=
  let f := strictRetainedFirst d p input
  let s := strictRetainedSecond d p input
  let q := strictRetainedThird d p input
  let l := paidRatioFourth d p input
  f.previous.previous.binary.charge+s.previous.previous.binary.charge+q.previous.previous.binary.charge+l.previous.previous.binary.charge+
    (f.previous.previous.controlCharge+s.previous.previous.controlCharge+q.previous.previous.controlCharge+l.previous.previous.controlCharge)

/-- An identity of this producer's own fees, before applying any upper bound. -/
theorem paid_ratio_selected_point_decomposition (d u t : ℕ) (input : GaussianDyadicArray d) :
    let p := (paidFiniteRatioPlan d u t).value
    let r := paidFiniteRatioRun d u t input
    r.ledger.selectedCharge+r.ledger.pointControlCharge = (paidFiniteRatioPlan d u t).charge+
      paidRatioOtherCharge d p input+paidRatioFFTCharge d p input+
      ((∑ j : Fin (2^p.k), (strictRetainedDefects d p input)[j.val].charge)+strictRetainedCopyCharge d p input)+
      (paidRatioNegativeCharge p.k (strictRetainedThird d p input).previous.previous.binary.run.values+
       paidRatioProductCharge p.k (strictRetainedFirst d p input).previous.previous.binary.run.values
         (paidRatioExponential d p input).previous.previous.previous.previous.previous.previous.values) := by
  dsimp only [paidFiniteRatioRun,paidRatioOtherCharge,paidRatioFFTCharge,
    paidRatioSetupCharge,paidRatioMoveCharge,paidRatioExtract,
    paidRatioNegativeCharge,paidRatioProductCharge,paidRatioNegativeRuns,paidRatioNegativeValues,
    paidRatioExponential,paidRatioProductRuns,paidRatioProductValues,paidRatioFourth,
    strictRetainedDefects,strictRetainedCopyCharge,strictRetainedCopies,
    strictRetainedPadding,strictRetainedFirst,strictRetainedLogs,strictRetainedLogInputs,
    strictRetainedSecond,strictRetainedBins,strictRetainedThird,gaussianScanNatAdd]
  omega


theorem paid_ratio_selected_point_fee (d u t : ℕ) (input : GaussianDyadicArray d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let r := paidFiniteRatioRun d u t input
    r.ledger.selectedCharge+r.ledger.pointControlCharge≤(2:ℕ)^64*((gaussianArrayPayload input)^2+
      2^(strictFiniteRatioGrid d u t)*(paidFiniteRatioA d u t)^5) := by
  let p := (paidFiniteRatioPlan d u t).value
  let A := paidFiniteRatioA d u t
  let N := (2:ℕ)^(strictFiniteRatioGrid d u t)
  let L := gaussianArrayPayload input
  have hA : 16≤A := by dsimp [A,paidFiniteRatioA]; omega
  have hN : 1≤N := Nat.one_le_iff_ne_zero.mpr (by dsimp [N]; positivity)
  have ho : paidRatioOtherCharge d p input≤(2:ℕ)^44*(L^2+N*A^2) := paid_finite_ratio_actual_other_fee d u t input hP
  have hf : paidRatioFFTCharge d p input≤(2:ℕ)^40*N*A^3 := paid_finite_ratio_actual_fft_fee d u t input hP
  have hp : (∑ j : Fin (2^p.k), (strictRetainedDefects d p input)[j.val].charge)+strictRetainedCopyCharge d p input≤(2:ℕ)^37*N*A^2 :=
    paid_finite_ratio_actual_point_copy_fee d u t input hP
  have hn : paidRatioNegativeCharge p.k (strictRetainedThird d p input).previous.previous.binary.run.values+
      paidRatioProductCharge p.k (strictRetainedFirst d p input).previous.previous.binary.run.values
        (paidRatioExponential d p input).previous.previous.previous.previous.previous.previous.values≤(2:ℕ)^34*N*A^2 :=
    paid_finite_ratio_actual_negative_product_fee d u t input hP
  have hplan : (paidFiniteRatioPlan d u t).charge≤(2:ℕ)^18*A^2 :=
    (paid_finite_ratio_plan_certificate d u t).2.2.2.2.2.2.2.2.2.2.2.2.2
  have h25 : A^2≤A^5 := pow_le_pow_right₀ (by omega : 1≤A) (by decide)
  have h35 : A^3≤A^5 := pow_le_pow_right₀ (by omega : 1≤A) (by decide)
  have hN25 := Nat.mul_le_mul_left N h25
  have hN35 := Nat.mul_le_mul_left N h35
  have hA2N : A^2≤N*A^2 := Nat.le_mul_of_pos_left _ (by omega)
  dsimp only
  rw [paid_ratio_selected_point_decomposition]
  change (paidFiniteRatioPlan d u t).charge+paidRatioOtherCharge d p input+paidRatioFFTCharge d p input+
    ((∑ j : Fin (2^p.k), (strictRetainedDefects d p input)[j.val].charge)+strictRetainedCopyCharge d p input)+
    (paidRatioNegativeCharge p.k (strictRetainedThird d p input).previous.previous.binary.run.values+
     paidRatioProductCharge p.k (strictRetainedFirst d p input).previous.previous.binary.run.values
       (paidRatioExponential d p input).previous.previous.previous.previous.previous.previous.values)≤(2:ℕ)^64*(L^2+N*A^5)
  norm_num only [Nat.reducePow] at ho hf hp hn hplan ⊢
  nlinarith only [ho,hf,hp,hn,hplan,hN25,hN35,hA2N]

/-- G533: all six original actual fee groups. -/
theorem paid_finite_ratio_component_bounds : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let k := strictFiniteRatioGrid d u t
  let A := paidFiniteRatioA d u t
  let L := gaussianArrayPayload input
  let r := paidFiniteRatioRun d u t input
  ∀ c ∈ [r.ledger.selectedCharge,r.ledger.pointControlCharge,r.ledger.logCharge,
    r.ledger.splitExpCharge,r.ledger.algebraCharge,r.ledger.tableCharge],
    c≤(2:ℕ)^144*(L^2+2^k*A^7) := by
  intro d u t input _hd hP
  let k := strictFiniteRatioGrid d u t
  let A := paidFiniteRatioA d u t
  let L := gaussianArrayPayload input
  let r := paidFiniteRatioRun d u t input
  let N := (2:ℕ)^k
  let B := L^2+N*A^7
  have hA : 16≤A := by dsimp [A,paidFiniteRatioA]; omega
  have h57 : A^5≤A^7 := pow_le_pow_right₀ (by omega : 1≤A) (by decide)
  have hN57 : N*A^5≤N*A^7 := Nat.mul_le_mul_left N h57
  have hB5 : L^2+N*A^5≤B := by dsimp [B]; omega
  have hN5 : N*A^5≤B := by dsimp [B]; omega
  have hN7 : N*A^7≤B := by dsimp [B]; omega
  have lift5 (c : ℕ) (hc : c≤(2:ℕ)^144) : c*N*A^5≤(2:ℕ)^144*B := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul hc hN5
  have hsp : r.ledger.selectedCharge+r.ledger.pointControlCharge≤(2:ℕ)^64*(L^2+N*A^5) :=
    paid_ratio_selected_point_fee d u t input hP
  have hsp' : r.ledger.selectedCharge+r.ledger.pointControlCharge≤(2:ℕ)^144*B :=
    hsp.trans (Nat.mul_le_mul (by decide : (2:ℕ)^64≤2^144) hB5)
  have hl : r.ledger.logCharge≤(2:ℕ)^72*N*A^5 := paid_finite_ratio_actual_log_fee d u t input
  have ht : r.ledger.tableCharge≤(2:ℕ)^84*N*A^5 := paid_finite_ratio_actual_table_fee d u t input
  have he : r.ledger.splitExpCharge+r.ledger.algebraCharge≤(2:ℕ)^118*N*A^7 :=
    paid_finite_ratio_actual_split_algebra_fee d u t input hP
  have he' : r.ledger.splitExpCharge+r.ledger.algebraCharge≤(2:ℕ)^144*B := by
    apply he.trans
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul (by decide : (2:ℕ)^118≤2^144) hN7
  have h1 : r.ledger.selectedCharge≤(2:ℕ)^144*B := by omega
  have h2 : r.ledger.pointControlCharge≤(2:ℕ)^144*B := by omega
  have h3 : r.ledger.logCharge≤(2:ℕ)^144*B := hl.trans (lift5 _ (by decide))
  have h4 : r.ledger.splitExpCharge≤(2:ℕ)^144*B := by omega
  have h5 : r.ledger.algebraCharge≤(2:ℕ)^144*B := by omega
  have h6 : r.ledger.tableCharge≤(2:ℕ)^144*B := ht.trans (lift5 _ (by decide))
  change ∀ c ∈ [r.ledger.selectedCharge,r.ledger.pointControlCharge,r.ledger.logCharge,
    r.ledger.splitExpCharge,r.ledger.algebraCharge,r.ledger.tableCharge],c≤(2:ℕ)^144*B
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6


/-- G534: same nineteen actual entries, no reference ledger. -/
theorem paid_finite_ratio_scan_bound : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let k := strictFiniteRatioGrid d u t
  let A := paidFiniteRatioA d u t
  let L := gaussianArrayPayload input
  let r := paidFiniteRatioRun d u t input
  r.entries.length=19 ∧ r.entries.sum=r.ledger.retainedCharge ∧
    r.ledger.retainedCharge≤(2:ℕ)^152*(L^2+2^k*A^7) := by
  intro d u t input hd hP
  let r := paidFiniteRatioRun d u t input
  let B := (gaussianArrayPayload input)^2+2^(strictFiniteRatioGrid d u t)*(paidFiniteRatioA d u t)^7
  have hg := paid_finite_ratio_component_bounds d u t input hd hP
  change ∀ c ∈ [r.ledger.selectedCharge,r.ledger.pointControlCharge,r.ledger.logCharge,
    r.ledger.splitExpCharge,r.ledger.algebraCharge,r.ledger.tableCharge],c≤(2:ℕ)^144*B at hg
  have h1 := hg r.ledger.selectedCharge (by simp only [List.mem_cons,true_or])
  have h2 := hg r.ledger.pointControlCharge (by simp only [List.mem_cons,or_true,true_or])
  have h3 := hg r.ledger.logCharge (by simp only [List.mem_cons,or_true,true_or])
  have h4 := hg r.ledger.splitExpCharge (by simp only [List.mem_cons,or_true,true_or])
  have h5 := hg r.ledger.algebraCharge (by simp only [List.mem_cons,or_true,true_or])
  have h6 := hg r.ledger.tableCharge (by simp only [List.mem_cons,or_true,true_or])
  have hsum : r.ledger.retainedCharge = r.ledger.selectedCharge+r.ledger.pointControlCharge+
      r.ledger.logCharge+r.ledger.splitExpCharge+r.ledger.algebraCharge+r.ledger.tableCharge := rfl
  refine ⟨rfl,(paid_finite_ratio_execution_certificate d u t input).2.2.2.2.2,?_⟩
  change r.ledger.retainedCharge≤(2:ℕ)^152*B
  rw [hsum]
  norm_num only [Nat.reducePow] at h1 h2 h3 h4 h5 h6 ⊢
  omega



/-- G535: original comparison R, actual finite array and its own paid sample bound. -/
theorem paid_finite_ratio_resource_endpoint : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  ∃ R : Polynomial ℂ, strictRatioOuterSpec (gaussianDyadicDecode (gaussianArrayInput input)) R ∧
  ∀ t : ℕ,
    let k := strictFiniteRatioGrid d u t
    let A := paidFiniteRatioA d u t
    let L := gaussianArrayPayload input
    let r := paidFiniteRatioRun d u t input
    1≤k ∧ 2*d<2^k ∧
    2^k≤1048576*(d+1)*(3*(d+1).size+2*u+t+15)*2^((u+2)/2) ∧
    r.output.precision≤16*A ∧ r.output.coefficients.toArray.size=d+1 ∧
    gaussianArrayPayload r.output≤64*(d+1)*A ∧
    (∀ j : Fin (d+1), r.output.coefficients[j.val].1.natAbs.size≤r.output.precision+2*u+4 ∧
      r.output.coefficients[j.val].2.natAbs.size≤r.output.precision+2*u+4) ∧
    (∀ j : Fin (d+1), ‖gaussianScalarDecode r.output.precision r.output.coefficients[j.val]-
      strictRatioFFTFourier (gaussianDyadicDecode (gaussianArrayInput input)) R (j.val:ℤ)‖≤1/(2:ℝ)^t) ∧
    r.entries.length=19 ∧ r.entries.sum=r.ledger.retainedCharge ∧
    r.ledger.retainedCharge≤(2:ℕ)^172*(L^2+
      (d+1)*(3*(d+1).size+2*u+t+15)*2^((u+2)/2)*A^7) := by
  intro d u input hd hP
  obtain ⟨R,hR,hall⟩ := paid_finite_ratio_common_factor d u input hd hP
  refine ⟨R,hR,?_⟩
  intro t
  let k := strictFiniteRatioGrid d u t
  let A := paidFiniteRatioA d u t
  let L := gaussianArrayPayload input
  let C := (d+1)*(3*(d+1).size+2*u+t+15)*2^((u+2)/2)
  have hg := strict_finite_ratio_grid_size d u t
  have h := hall t
  have hs := paid_finite_ratio_scan_bound d u t input hd hP
  refine ⟨hg.1,hg.2.1,hg.2.2,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,hs.1,hs.2.1,?_⟩
  have hN : (2:ℕ)^k≤1048576*C := by simpa only [C,Nat.mul_assoc] using hg.2.2
  apply hs.2.2.trans
  change (2:ℕ)^152*(L^2+2^k*A^7)≤(2:ℕ)^172*(L^2+C*A^7)
  have hm := Nat.mul_le_mul_right (A^7) hN
  norm_num only [Nat.reducePow]
  nlinarith only [hm]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
