import QuantumAlgorithmResearch.NonlinearFourierBaxter.Iterates
import QuantumAlgorithmResearch.NonlinearFourierBaxter.CircleSeries
import QuantumAlgorithmResearch.NonlinearFourierBaxter.WienerSeries
import Mathlib.Tactic.LinearCombination

namespace L19

noncomputable section

private theorem wiener_unweighted (w : Weight) (a : ℤ → ℂ) (ha : WienerSummable w a) :
    Summable fun j => ‖a j‖ :=
  ha.of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
    le_mul_of_one_le_right (norm_nonneg _) (w.one_le j)

private theorem wiener_add (w : Weight) (a b : ℤ → ℂ)
    (ha : WienerSummable w a) (hb : WienerSummable w b) : WienerSummable w (a + b) := by
  refine (ha.add hb).of_nonneg_of_le (inputMass_nonneg w _) fun j => ?_
  simp only [inputMass, Pi.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (w.nonneg j)

private theorem wiener_sub (w : Weight) (a b : ℤ → ℂ)
    (ha : WienerSummable w a) (hb : WienerSummable w b) : WienerSummable w (a - b) := by
  refine (ha.add hb).of_nonneg_of_le (inputMass_nonneg w _) fun j => ?_
  simp only [inputMass, Pi.sub_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (w.nonneg j)

private theorem wiener_smul (w : Weight) (a : ℤ → ℂ)
    (ha : WienerSummable w a) (c : ℂ) : WienerSummable w (c • a) :=
  (ha.mul_left ‖c‖).congr fun j => by simp [inputMass, mul_assoc]

private theorem circle_eq_coeff (w : Weight) (a b : ℤ → ℂ)
    (ha : WienerSummable w a) (hb : WienerSummable w b)
    (h : ∀ z, circleSeries a z = circleSeries b z) : a = b := by
  funext j
  have he : circleSeries a = circleSeries b := ContinuousMap.ext h
  rw [← fourierCoeff_circleSeries a (wiener_unweighted w a ha),
    ← fourierCoeff_circleSeries b (wiener_unweighted w b hb), he]

private theorem circle_add_apply (w : Weight) (a b : ℤ → ℂ)
    (ha : WienerSummable w a) (hb : WienerSummable w b) (z : Boundary) :
    circleSeries (a + b) z = circleSeries a z + circleSeries b z := by
  rw [circleSeries_apply _ (wiener_unweighted w _ (wiener_add w a b ha hb)),
    circleSeries_apply _ (wiener_unweighted w _ ha), circleSeries_apply _ (wiener_unweighted w _ hb)]
  have hs (c : ℤ → ℂ) (hc : WienerSummable w c) :
      Summable fun j => c j * fourier j z := by
    apply Summable.of_norm
    simpa [norm_mul, fourier_apply, Circle.norm_coe] using wiener_unweighted w c hc
  simpa only [Pi.add_apply, add_mul] using (hs a ha).tsum_add (hs b hb)

private theorem circle_sub_apply (w : Weight) (a b : ℤ → ℂ)
    (ha : WienerSummable w a) (hb : WienerSummable w b) (z : Boundary) :
    circleSeries (a - b) z = circleSeries a z - circleSeries b z := by
  rw [circleSeries_apply _ (wiener_unweighted w _ (wiener_sub w a b ha hb)),
    circleSeries_apply _ (wiener_unweighted w _ ha), circleSeries_apply _ (wiener_unweighted w _ hb)]
  have hs (c : ℤ → ℂ) (hc : WienerSummable w c) :
      Summable fun j => c j * fourier j z := by
    apply Summable.of_norm
    simpa [norm_mul, fourier_apply, Circle.norm_coe] using wiener_unweighted w c hc
  simpa only [Pi.sub_apply, sub_mul] using (hs a ha).tsum_sub (hs b hb)

private theorem cut_convolve_smul (r a : ℤ → ℂ) (c : ℂ) :
    convolve r (c • a) = c • convolve r a := by
  funext j
  simp only [convolve, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
  apply tsum_congr
  intro i
  ring

private theorem cut_project_smul (P : ℤ → Prop) (c : ℂ) (a : ℤ → ℂ) :
    project P (c • a) = c • project P a := by
  funext j
  by_cases h : P j <;> simp [project, h]

private theorem convolution_zero_of_support (a b : ℤ → ℂ) (p q j : ℤ)
    (ha : ∀ i < p, a i = 0) (hb : ∀ i < q, b i = 0) (hj : j < p + q) :
    convolve a b j = 0 := by
  unfold convolve
  trans (∑' _ : ℤ, (0 : ℂ))
  · apply tsum_congr
    intro i
    by_cases h : i < p
    · rw [ha i h, zero_mul]
    · rw [hb (j - i) (by omega), mul_zero]
  · simp

/-- Boundary data for a normalized Wiener outer factor and its analytic inverse.
The scattering off-diagonal is the convolution of the reflection symbol with
the diagonal \(A\). -/
structure WienerOuter (w : Weight) (r : ℤ → ℂ) where
  A : ℤ → ℂ
  inv : ℤ → ℂ
  summable_A : WienerSummable w A
  summable_inv : WienerSummable w inv
  analytic_A : ∀ i < 0, A i = 0
  analytic_inv : ∀ i < 0, inv i = 0
  origin : ∃ c : ℝ, 0 < c ∧ A 0 = c
  inverse_at : ∀ z, circleSeries inv z * circleSeries A z = 1
  unitary_at : ∀ z, ‖circleSeries A z‖ ^ 2 + ‖circleSeries (convolve r A) z‖ ^ 2 = 1

/-- The coordinate data of a normalized left and right Wiener cut.
The two product equations give exactly the bottom-right and top-right entries
of the boundary matrix product \(G_L G_R\). -/
structure WienerCut (w : Weight) (r : ℤ → ℂ) (o : WienerOuter w r) (n : ℤ) where
  AL : ℤ → ℂ
  BL : ℤ → ℂ
  AR : ℤ → ℂ
  BR : ℤ → ℂ
  summable_AL : WienerSummable w AL
  summable_BL : WienerSummable w BL
  summable_AR : WienerSummable w AR
  summable_BR : WienerSummable w BR
  analytic_AL : ∀ i < 0, AL i = 0
  analytic_AR : ∀ i < 0, AR i = 0
  support_BL : ∀ i > n, BL i = 0
  support_BR : ∀ i ≤ n, BR i = 0
  origin_left : ∃ c : ℝ, 0 < c ∧ AL 0 = c
  origin_right : ∃ c : ℝ, 0 < c ∧ AR 0 = c
  unitary_left : ∀ z, ‖circleSeries AL z‖ ^ 2 + ‖circleSeries BL z‖ ^ 2 = 1
  unitary_right : ∀ z, ‖circleSeries AR z‖ ^ 2 + ‖circleSeries BR z‖ ^ 2 = 1
  product_A : ∀ z, circleSeries AL z * circleSeries AR z -
    star (circleSeries BL z) * circleSeries BR z = circleSeries o.A z
  product_B : ∀ z, star (circleSeries AL z) * circleSeries BR z +
    circleSeries BL z * circleSeries AR z = circleSeries (convolve r o.A) z

private theorem norm_star_product (a : ℂ) : star a * a = (‖a‖ ^ 2 : ℝ) := by
  simp [Complex.mul_conj, mul_comm, Complex.normSq_eq_norm_sq]

private theorem cut_quotients (w : Weight) (r : ℤ → ℂ) (hr : WienerSummable w r)
    (o : WienerOuter w r) (n : ℤ) (c : WienerCut w r o n) :
    convolve o.inv c.AR = reflect c.AL + convolve r (reflect c.BL) ∧
      convolve o.inv c.BR = convolve r c.AL - c.BL := by
  have hB := (reflect_mass w c.BL c.summable_BL).1
  have hA := (reflect_mass w c.AL c.summable_AL).1
  have hunit (z : Boundary) :
      star (circleSeries c.AL z) * circleSeries c.AL z +
        star (circleSeries c.BL z) * circleSeries c.BL z = 1 := by
    rw [norm_star_product, norm_star_product, ← Complex.ofReal_add, c.unitary_left]
    rfl
  have hprodB (z : Boundary) : star (circleSeries c.AL z) * circleSeries c.BR z +
      circleSeries c.BL z * circleSeries c.AR z = circleSeries r z * circleSeries o.A z := by
    rw [c.product_B z, circleSeries_convolve w r o.A hr o.summable_A, ContinuousMap.mul_apply]
  constructor
  · refine circle_eq_coeff w _ _ (convolve_bound w _ _ o.summable_inv c.summable_AR).1
      (wiener_add w _ _ hA (convolve_bound w _ _ hr hB).1) ?_
    intro z
    rw [circleSeries_convolve w _ _ o.summable_inv c.summable_AR, ContinuousMap.mul_apply,
      circle_add_apply w _ _ hA (convolve_bound w _ _ hr hB).1,
      circleSeries_convolve w _ _ hr hB, ContinuousMap.mul_apply,
      circleSeries_reflect w _ c.summable_AL, circleSeries_reflect w _ c.summable_BL]
    linear_combination
      circleSeries o.inv z * star (circleSeries c.AL z) * (c.product_A z) +
      circleSeries o.inv z * star (circleSeries c.BL z) * (hprodB z) -
      circleSeries o.inv z * circleSeries c.AR z * (hunit z) +
      (star (circleSeries c.AL z) + circleSeries r z * star (circleSeries c.BL z)) *
        (o.inverse_at z)
  · refine circle_eq_coeff w _ _ (convolve_bound w _ _ o.summable_inv c.summable_BR).1
      (wiener_sub w _ _ (convolve_bound w _ _ hr c.summable_AL).1 c.summable_BL) ?_
    intro z
    rw [circleSeries_convolve w _ _ o.summable_inv c.summable_BR, ContinuousMap.mul_apply,
      circle_sub_apply w _ _ (convolve_bound w _ _ hr c.summable_AL).1 c.summable_BL,
      circleSeries_convolve w _ _ hr c.summable_AL, ContinuousMap.mul_apply]
    linear_combination
      circleSeries o.inv z * circleSeries c.AL z * (hprodB z) -
      circleSeries o.inv z * circleSeries c.BL z * (c.product_A z) -
      circleSeries o.inv z * circleSeries c.BR z * (hunit z) +
      (circleSeries r z * circleSeries c.AL z - circleSeries c.BL z) * (o.inverse_at z)

private theorem reflect_convolution (w : Weight) (a b : ℤ → ℂ)
    (ha : WienerSummable w a) (hb : WienerSummable w b) :
    reflect (convolve a b) = convolve (reflect a) (reflect b) := by
  have hC := (convolve_bound w a b ha hb).1
  have ha' := (reflect_mass w a ha).1
  have hb' := (reflect_mass w b hb).1
  apply circle_eq_coeff w _ _ (reflect_mass w _ hC).1 (convolve_bound w _ _ ha' hb').1
  intro z
  rw [circleSeries_reflect w _ hC, circleSeries_convolve w _ _ ha hb,
    ContinuousMap.mul_apply, circleSeries_convolve w _ _ ha' hb', ContinuousMap.mul_apply,
    circleSeries_reflect w _ ha, circleSeries_reflect w _ hb, star_mul, mul_comm]

/-- The boundary factorization forces the normalized left coordinates to
solve the pinned equation. Its terminal ratio is the original word inverse. -/
theorem inverseWord_of_wiener_outer_cut (w : Weight) (r : ℤ → ℂ)
    (hr : WienerSummable w r) (hm : wienerNorm w r < 1)
    (o : WienerOuter w r) (n : ℤ) (c : WienerCut w r o n) :
    c.BL n / c.AL 0 = inverseWord r n := by
  obtain ⟨q, hq, hAL⟩ := c.origin_left
  have hne : c.AL 0 ≠ 0 := hAL ▸ Complex.ofReal_ne_zero.mpr hq.ne'
  let d := (c.AL 0)⁻¹
  let X : ℤ → ℂ := d • c.AL
  let Y : ℤ → ℂ := d • c.BL
  have hX := wiener_smul w c.AL c.summable_AL d
  obtain ⟨ha, hb⟩ := cut_quotients w r hr o n c
  have hBL : c.BL = cutT r n c.AL := by
    funext j
    by_cases hj : j ≤ n
    · have hzero := convolution_zero_of_support o.inv c.BR 0 (n + 1) j
        o.analytic_inv (fun i hi => c.support_BR i (by omega)) (by omega)
      rw [hb] at hzero
      change convolve r c.AL j - c.BL j = 0 at hzero
      simp [cutT, project, hj, sub_eq_zero.mp hzero]
    · simp [cutT, project, hj, c.support_BL j (lt_of_not_ge hj)]
  have hY : Y = cutT r n X := by
    simp only [X, Y, cutT, cut_convolve_smul, cut_project_smul]
    exact congrArg (d • ·) hBL
  have hpos (j : ℤ) (hj : 0 < j) : c.AL j + convolve (reflect r) c.BL j = 0 := by
    have hzero := convolution_zero_of_support o.inv c.AR 0 0 (-j)
      o.analytic_inv c.analytic_AR (by omega)
    have he := congrArg reflect ha
    have hR (k : ℤ) : reflect (reflect c.AL + convolve r (reflect c.BL)) k =
        c.AL k + reflect (convolve r (reflect c.BL)) k := by simp [reflect]
    have hh := congrFun he j
    rw [hR, reflect_convolution w r _ hr (reflect_mass w c.BL c.summable_BL).1] at hh
    have hRR : reflect (reflect c.BL) = c.BL := by funext k; simp [reflect]
    rw [hRR] at hh
    exact hh.symm.trans (by simp [reflect, hzero])
  have hp : X = e₀ - cutC r n X := by
    funext j
    rw [cutC, ← hY]
    by_cases hj : 0 < j
    · have he := congrArg (d * ·) (hpos j hj)
      simp only [mul_add, mul_zero] at he
      simpa [X, Y, e₀, project, hj, hj.ne', cut_convolve_smul, smul_eq_mul] using
        eq_neg_of_add_eq_zero_left he
    · by_cases hz : j = 0
      · subst j
        simp [X, d, e₀, project, hne]
      · have hneg : j < 0 := by omega
        simp [X, e₀, project, hj, hz, c.analytic_AL j hneg]
  obtain ⟨Z, hZ, hu⟩ := pinned_exists_inverseWord w r hr hm n
  have hXZ := pinned_unique w r X Z n hr hX hZ.1 hm hp hZ.2.1
  have hfinal : cutT r n X n = inverseWord r n := by
    rw [hXZ]
    exact hZ.2.2.2
  rw [← hY] at hfinal
  simpa [Y, d, smul_eq_mul, div_eq_mul_inv, mul_comm] using hfinal

private theorem convolution_zero_of_upper_support (a b : ℤ → ℂ) (p q j : ℤ)
    (ha : ∀ i > p, a i = 0) (hb : ∀ i > q, b i = 0) (hj : j > p + q) :
    convolve a b j = 0 := by
  unfold convolve
  have h (i : ℤ) : a i * b (j - i) = 0 := by
    by_cases hi : i > p
    · rw [ha i hi, zero_mul]
    · rw [hb (j - i) (by omega), mul_zero]
  simp only [h, tsum_zero]

private theorem convolution_origin (a b : ℤ → ℂ) (sign : ℤ)
    (hs : sign = 1 ∨ sign = -1)
    (ha : ∀ j, sign * j < 0 → a j = 0)
    (hb : ∀ j, sign * j < 0 → b j = 0) :
    convolve a b 0 = a 0 * b 0 := by
  rw [convolve, tsum_eq_single 0]
  · simp
  · intro j hj
    have h : sign * j < 0 ∨ sign * (0 - j) < 0 := by
      rcases hs with rfl | rfl <;> simp <;> omega
    rcases h with h | h
    · rw [ha j h, zero_mul]
    · rw [hb (0 - j) h, mul_zero]

private theorem pair_product_norm (a b c d : ℂ) :
    ‖a * c - star b * d‖ ^ 2 + ‖star a * d + b * c‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_mul, ← norm_star_product,
    star_sub, star_add, star_mul, star_star]
  ring

private theorem unit_circleSeries (z : Boundary) : circleSeries e₀ z = 1 := by
  have h : Summable fun j => ‖e₀ j‖ := (hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun j => by
    by_cases hj : j = 0 <;> simp [e₀, hj]
  rw [circleSeries_apply _ h, tsum_eq_single 0]
  · simp [e₀]
  · intro j hj
    simp [e₀, hj]

/-- The pinned solution constructs a normalized Wiener cut of any given
normalized Wiener outer factor. Both halves are unitary and the scattering
matrix product recovers the same outer data. -/
theorem wienerCut_exists (w : Weight) (r : ℤ → ℂ) (hr : WienerSummable w r)
    (hm : wienerNorm w r < 1) (o : WienerOuter w r) (n : ℤ) :
    Nonempty (WienerCut w r o n) := by
  obtain ⟨X, ⟨hX, hpinned, _, _⟩, _⟩ := pinned_exists_inverseWord w r hr hm n
  let Y := cutT r n X
  let Q := X + convolve (reflect r) Y
  let S := convolve r X - Y
  have hY := (cutT_bound w r X n hr hX).1
  have hRX := (convolve_bound w r X hr hX).1
  have hr' := (reflect_mass w r hr).1
  have hRY := (convolve_bound w (reflect r) Y hr' hY).1
  have hQ := wiener_add w _ _ hX hRY
  have hS := wiener_sub w _ _ hRX hY
  have hXpos (j : ℤ) (hj : j < 0) : X j = 0 := by
    have h := congrFun hpinned j
    simpa [e₀, cutC, project, hj.ne, hj.not_gt] using h
  have hX0 : X 0 = 1 := by simpa [e₀, cutC, project] using congrFun hpinned 0
  have hYcut (j : ℤ) (hj : j > n) : Y j = 0 := by simp [Y, cutT, project, hj.not_ge]
  have hQcut (j : ℤ) (hj : j > 0) : Q j = 0 := by
    have h := congrFun hpinned j
    have he : X j = -convolve (reflect r) Y j := by
      simpa [e₀, cutC, project, hj, hj.ne', Y] using h
    simp [Q, he]
  have hScut (j : ℤ) (hj : j ≤ n) : S j = 0 := by simp [S, Y, cutT, project, hj]
  have hX' := (reflect_mass w X hX).1
  have hY' := (reflect_mass w Y hY).1
  have hS' := (reflect_mass w S hS).1
  have hQ' := (reflect_mass w Q hQ).1
  let V := convolve X (reflect X) + convolve Y (reflect Y)
  have hXX := (convolve_bound w X (reflect X) hX hX').1
  have hYY := (convolve_bound w Y (reflect Y) hY hY').1
  have hV := wiener_add w _ _ hXX hYY
  have hQx (z : Boundary) :
      circleSeries Q z = circleSeries X z + star (circleSeries r z) * circleSeries Y z := by
    rw [circle_add_apply w _ _ hX hRY, circleSeries_convolve w _ _ hr' hY,
      ContinuousMap.mul_apply, circleSeries_reflect w r hr]
  have hSx (z : Boundary) :
      circleSeries S z = circleSeries r z * circleSeries X z - circleSeries Y z := by
    rw [circle_sub_apply w _ _ hRX hY, circleSeries_convolve w _ _ hr hX, ContinuousMap.mul_apply]
  have hVx (z : Boundary) :
      circleSeries V z = (‖circleSeries X z‖ ^ 2 + ‖circleSeries Y z‖ ^ 2 : ℝ) := by
    rw [circle_add_apply w _ _ hXX hYY, circleSeries_convolve w _ _ hX hX',
      circleSeries_convolve w _ _ hY hY', ContinuousMap.mul_apply, ContinuousMap.mul_apply,
      circleSeries_reflect w X hX, circleSeries_reflect w Y hY]
    rw [mul_comm (circleSeries X z), mul_comm (circleSeries Y z),
      norm_star_product, norm_star_product, Complex.ofReal_add]
  have hVe : V = convolve Q (reflect X) - convolve (reflect S) Y := by
    have hQX := (convolve_bound w Q (reflect X) hQ hX').1
    have hSY := (convolve_bound w (reflect S) Y hS' hY).1
    refine circle_eq_coeff w _ _ hV (wiener_sub w _ _ hQX hSY) fun z => ?_
    rw [hVx, circle_sub_apply w _ _ hQX hSY, circleSeries_convolve w _ _ hQ hX',
      circleSeries_convolve w _ _ hS' hY, ContinuousMap.mul_apply, ContinuousMap.mul_apply,
      circleSeries_reflect w X hX, circleSeries_reflect w S hS, hQx, hSx]
    simp only [Complex.ofReal_add, ← norm_star_product, star_sub, star_mul]
    ring
  have hXcut (j : ℤ) (hj : j > 0) : reflect X j = 0 := by
    simp [reflect, hXpos _ (by omega : -j < 0)]
  have hScut' (j : ℤ) (hj : j > -n - 1) : reflect S j = 0 := by
    simp [reflect, hScut _ (by omega : -j ≤ n)]
  have hVcut (j : ℤ) (hj : j > 0) : V j = 0 := by
    rw [hVe]
    have h₁ := convolution_zero_of_upper_support Q (reflect X) 0 0 j hQcut hXcut (by omega)
    have h₂ := convolution_zero_of_upper_support (reflect S) Y (-n - 1) n j hScut' hYcut (by omega)
    simp [h₁, h₂]
  have hVreal : reflect V = V := by
    refine circle_eq_coeff w _ _ (reflect_mass w V hV).1 hV fun z => ?_
    rw [circleSeries_reflect w V hV, hVx]
    simp
  have hVneg (j : ℤ) (hj : j < 0) : V j = 0 := by
    rw [← hVreal]
    simp [reflect, hVcut _ (by omega : -j > 0)]
  have hQ0 : V 0 = Q 0 := by
    rw [hVe]
    have h₁ := convolution_origin Q (reflect X) (-1) (Or.inr rfl)
      (fun j hj => hQcut j (by omega)) (fun j hj => hXcut j (by omega))
    have h₂ := convolution_zero_of_upper_support (reflect S) Y (-n - 1) n 0 hScut' hYcut (by omega)
    simp [h₁, h₂, reflect, hX0]
  have hxx0 (a : ℤ → ℂ) : convolve a (reflect a) 0 = (∑' j, ‖a j‖ ^ 2 : ℝ) := by
    rw [convolve, Complex.ofReal_tsum]
    apply tsum_congr
    intro j
    simp [reflect, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let d : ℝ := (∑' j, ‖X j‖ ^ 2) + ∑' j, ‖Y j‖ ^ 2
  have hzero : V 0 = (d : ℂ) := by
    change convolve X (reflect X) 0 + convolve Y (reflect Y) 0 = (d : ℂ)
    rw [hxx0, hxx0, ← Complex.ofReal_add]
  have hd : 0 < d := by
    have hsq : Summable fun j => ‖X j‖ ^ 2 := by
      simpa [reflect, norm_mul, pow_two] using summable_convolution_terms w X (reflect X) hX hX' 0
    have h := hsq.le_tsum 0 (fun j _ => sq_nonneg ‖X j‖)
    simp only [hX0, norm_one, one_pow] at h
    have hy : 0 ≤ ∑' j, ‖Y j‖ ^ 2 := tsum_nonneg fun j => sq_nonneg _
    dsimp [d]
    linarith
  have hVe₀ : V = (d : ℂ) • e₀ := by
    funext j
    rcases lt_trichotomy j 0 with hj | rfl | hj
    · simp [hVneg j hj, e₀, hj.ne]
    · simp [hzero, e₀]
    · simp [hVcut j hj, e₀, hj.ne']
  let s : ℝ := (Real.sqrt d)⁻¹
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hd)
  have hsstar : star (s : ℂ) = (s : ℂ) := by simp
  have hs2 : s ^ 2 * d = 1 := by
    rw [show s ^ 2 = (Real.sqrt d ^ 2)⁻¹ by simp [s], Real.sq_sqrt hd.le,
      inv_mul_cancel₀ hd.ne']
  let AL := (s : ℂ) • X
  let BL := (s : ℂ) • Y
  let AR := (s : ℂ) • convolve o.A (reflect Q)
  let BR := (s : ℂ) • convolve o.A S
  have hAR := (convolve_bound w o.A (reflect Q) o.summable_A hQ').1
  have hBR := (convolve_bound w o.A S o.summable_A hS).1
  have hVc (z : Boundary) : circleSeries V z = (d : ℂ) := by
    rw [hVe₀, circleSeries_smul_apply w e₀ (wiener_unit w).1, unit_circleSeries z, mul_one]
  have hnorm (z : Boundary) : ‖circleSeries X z‖ ^ 2 + ‖circleSeries Y z‖ ^ 2 = d :=
    Complex.ofReal_injective ((hVx z).symm.trans (hVc z))
  have heL (z : Boundary) : circleSeries AL z = (s : ℂ) * circleSeries X z ∧
      circleSeries BL z = (s : ℂ) * circleSeries Y z :=
    ⟨circleSeries_smul_apply w X hX _ z, circleSeries_smul_apply w Y hY _ z⟩
  have heR (z : Boundary) :
      circleSeries AR z = (s : ℂ) * (circleSeries o.A z * star (circleSeries Q z)) ∧
      circleSeries BR z = (s : ℂ) * (circleSeries o.A z * circleSeries S z) := by
    constructor
    · rw [circleSeries_smul_apply w _ hAR, circleSeries_convolve w _ _ o.summable_A hQ',
        ContinuousMap.mul_apply, circleSeries_reflect w _ hQ]
    · rw [circleSeries_smul_apply w _ hBR, circleSeries_convolve w _ _ o.summable_A hS,
        ContinuousMap.mul_apply]
  have hunitL (z : Boundary) : ‖circleSeries AL z‖ ^ 2 + ‖circleSeries BL z‖ ^ 2 = 1 := by
    rw [(heL z).1, (heL z).2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs, mul_pow, mul_pow, ← mul_add, hnorm, hs2]
  have hscalar (z : Boundary) : (s : ℂ) ^ 2 *
      (star (circleSeries X z) * circleSeries X z +
        star (circleSeries Y z) * circleSeries Y z) = 1 := by
    rw [norm_star_product, norm_star_product, ← Complex.ofReal_add, hnorm, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, hs2, Complex.ofReal_one]
  have hprodA (z : Boundary) : circleSeries AL z * circleSeries AR z -
      star (circleSeries BL z) * circleSeries BR z = circleSeries o.A z := by
    rw [(heL z).1, (heL z).2, (heR z).1, (heR z).2, hQx, hSx]
    simp only [star_mul, star_add, star_star, hsstar]
    linear_combination circleSeries o.A z * (hscalar z)
  have hprodB (z : Boundary) : star (circleSeries AL z) * circleSeries BR z +
      circleSeries BL z * circleSeries AR z = circleSeries (convolve r o.A) z := by
    rw [(heL z).1, (heL z).2, (heR z).1, (heR z).2, hQx, hSx,
      circleSeries_convolve w _ _ hr o.summable_A, ContinuousMap.mul_apply]
    simp only [star_mul, star_add, star_star, hsstar]
    linear_combination circleSeries r z * circleSeries o.A z * (hscalar z)
  have hunitR (z : Boundary) : ‖circleSeries AR z‖ ^ 2 + ‖circleSeries BR z‖ ^ 2 = 1 := by
    have h := pair_product_norm (circleSeries AL z) (circleSeries BL z)
      (circleSeries AR z) (circleSeries BR z)
    rw [hprodA z, hprodB z, o.unitary_at z, hunitL z, one_mul] at h
    exact h.symm
  have hpositiveQ (j : ℤ) (hj : j < 0) : reflect Q j = 0 := by
    simp [reflect, hQcut _ (by omega : -j > 0)]
  refine ⟨⟨AL, BL, AR, BR, wiener_smul w X hX _, wiener_smul w Y hY _,
    wiener_smul w _ hAR _, wiener_smul w _ hBR _, ?_, ?_, ?_, ?_,
    ⟨s, hs, by simp [AL, hX0]⟩, ?_, hunitL, hunitR, hprodA, hprodB⟩⟩
  · intro j hj
    simp [AL, hXpos j hj]
  · intro j hj
    have ht := convolution_zero_of_support o.A (reflect Q) 0 0 j o.analytic_A hpositiveQ (by omega)
    simp [AR, ht]
  · intro j hj
    simp [BL, hYcut j hj]
  · intro j hj
    have ht := convolution_zero_of_support o.A S 0 (n + 1) j o.analytic_A
      (fun j hj => hScut j (by omega)) (by omega)
    simp [BR, ht]
  · obtain ⟨c, hc, hc0⟩ := o.origin
    have hx : Q 0 = (d : ℂ) := hQ0.symm.trans hzero
    have hco := convolution_origin o.A (reflect Q) 1 (Or.inl rfl)
      (fun j hj => o.analytic_A j (by simpa using hj))
      (fun j hj => hpositiveQ j (by simpa using hj))
    exact ⟨s * (c * d), by positivity, by simp [AR, hco, hc0, reflect, hx]⟩

end

end L19
