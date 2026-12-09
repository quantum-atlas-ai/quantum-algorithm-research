import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLifetime
set_option backward.isDefEq.respectTransparency false
/-! Original log work lists bound every actual scalar node and live radix call. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private def log_live_reference_nodes (e u b : ℕ) : List (ℕ × ℕ) :=
  let m : ℕ := u.size
  let me : ℕ := m + e
  let me1 : ℕ := me + 1
  let h : ℕ := me1.size
  let s : ℕ := b + 2
  let nh : ℕ := s + h
  let n : ℕ := nh + 2
  let D : ℕ := (2 : ℕ) ^ m
  let A : ℕ := D - u
  let a : GaussianLogIntegerState := gaussianLogIntegerRun A D n
  let c : GaussianLogIntegerState := gaussianLogIntegerRun 1 2 n
  let mc : ℤ := (m : ℤ)
  let ec : ℤ := (e : ℤ)
  let w : ℤ := mc - ec
  let an : ℤ := (a.numerator : ℤ)
  let ad : ℤ := (a.denominator : ℤ)
  let cn : ℤ := (c.numerator : ℤ)
  let cd : ℤ := (c.denominator : ℤ)
  let ac : ℤ := an * cd
  let wc : ℤ := w * cn
  let wca : ℤ := wc * ad
  let neg : ℤ := -ac
  let numerator : ℤ := neg + wca
  let denominator : ℕ := a.denominator * c.denominator
  let scale : ℕ := (2 : ℕ) ^ b
  let scaleCast : ℤ := (scale : ℤ)
  let scaled : ℤ := scaleCast * numerator
  let quotient : ℤ := scaled / (denominator : ℤ)
  let lm : ℕ := a.multiplications + c.multiplications
  let muls : ℕ := lm + 5
  let la : ℕ := a.additions + c.additions
  let adds : ℕ := la + 2
  let returned := gaussianLogResultWords ⟨(quotient, 0), n, ⟨muls, adds, 1⟩⟩
  show List (ℕ × ℕ) from [(m.size + 1, m.size + 1),
    (me.size + 1, me.size + 1),
    (me1.size + 1, me1.size + 1),
    (h.size + 1, h.size + 1),
    (s.size + 1, s.size + 1),
    (nh.size + 1, nh.size + 1),
    (n.size + 1, n.size + 1),
    (D.size + 1, D.size + 1),
    (A.size + 1, A.size + 1),
    (gaussianLogStateWords a, (gaussianLogLoopLive A D n).peak),
    (gaussianLogStateWords c, (gaussianLogLoopLive 1 2 n).peak),
    (mc.natAbs.size + 1, mc.natAbs.size + 1),
    (ec.natAbs.size + 1, ec.natAbs.size + 1),
    (w.natAbs.size + 1, w.natAbs.size + 1),
    (an.natAbs.size + 1, an.natAbs.size + 1),
    (ad.natAbs.size + 1, ad.natAbs.size + 1),
    (cn.natAbs.size + 1, cn.natAbs.size + 1),
    (cd.natAbs.size + 1, cd.natAbs.size + 1),
    (ac.natAbs.size + 1, (gaussianScanIntMulLive an cd).peak),
    (wc.natAbs.size + 1, (gaussianScanIntMulLive w cn).peak),
    (wca.natAbs.size + 1, (gaussianScanIntMulLive wc ad).peak),
    (neg.natAbs.size + 1, neg.natAbs.size + 1),
    (numerator.natAbs.size + 1, numerator.natAbs.size + 1),
    (denominator.size + 1, (gaussianScanNatMulLive a.denominator c.denominator).peak),
    (scale.size + 1, scale.size + 1),
    (scaleCast.natAbs.size + 1, scaleCast.natAbs.size + 1),
    (scaled.natAbs.size + 1, (gaussianScanIntMulLive scaleCast numerator).peak),
    (quotient.natAbs.size + 1, (gaussianScanIntDivLive scaled denominator).peak),
    (lm.size + 1, lm.size + 1),
    (muls.size + 1, muls.size + 1),
    (la.size + 1, la.size + 1),
    (adds.size + 1, adds.size + 1),
    (returned, returned)]

private theorem log_live_peak_reference (e u b : ℕ) :
    (gaussianIntegerLogLive e u b).peak = e.size + u.size + b.size + 3 +
      gaussianNumericSequencePeak (log_live_reference_nodes e u b) := by
  dsimp only [gaussianIntegerLogLive, log_live_reference_nodes]
  simp only [gaussian_log_loop_live_previous, gaussian_scan_log_loop_value,
    gaussian_scan_nat_mul_live_previous, gaussian_scan_nat_mul_value,
    gaussian_scan_int_mul_live_previous, gaussian_scan_int_mul_value,
    gaussian_scan_int_div_live_previous, gaussian_scan_int_div_value,
    gaussianScanNatSize, gaussianScanNatAdd, gaussian_scan_pow2_value, gaussianScanNatSub,
    gaussianScanNatCast, gaussianScanIntSub, gaussianScanIntNeg, gaussianScanIntAdd, List.cons_append, List.nil_append]

private theorem scan_log_counters (A D n : ℕ) :
    (gaussianLogIntegerRun A D n).multiplications = 6 * n ∧
    (gaussianLogIntegerRun A D n).additions = n := by
  induction n with
  | zero => simp [gaussianLogIntegerRun]
  | succ n ih =>
    change (gaussianLogIntegerRun A D n).multiplications + 6 = 6 * (n + 1) ∧
      (gaussianLogIntegerRun A D n).additions + 1 = n + 1
    rw [ih.1, ih.2]
    constructor <;> omega

private theorem scan_nat_product_bits (x y : ℕ) (a b : ℕ)
    (hx : x.size ≤ a) (hy : y.size ≤ b) : (x * y).size ≤ a + b := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) a b
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

private theorem scan_nat_sum_bits (x y a b : ℕ) (hx : x.size ≤ a) (hy : y.size ≤ b) :
    (x + y).size ≤ max a b + 1 := by
  have h := gaussian_integer_add_bits (x : ℤ) (y : ℤ) a b
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [← Nat.cast_add, Int.natAbs_natCast] using h

private theorem scan_log_work_index (A D n W : ℕ) (hn : 0 < n)
    (h : ∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork A D i, z.size ≤ W) : n.size ≤ W := by
  cases n with
  | zero => omega
  | succ n => exact h (n + 1) (by omega) _ (by simp [gaussianLogIntegerWork])

private theorem log_live_state_bound (A D n W : ℕ)
    (h : ∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork A D i, z.size ≤ W) :
    gaussianLogStateWords (gaussianLogIntegerRun A D n) ≤ 6 * (W + 16) := by
  cases n with
  | zero => simp [gaussianLogIntegerRun, gaussianLogStateWords]; omega
  | succ n =>
    have hp : (gaussianLogIntegerRun A D (n + 1)).power.size ≤ W :=
      h (n + 1) (le_refl _) _ (by simp [gaussianLogIntegerWork, gaussianLogIntegerRun])
    have hf : (gaussianLogIntegerRun A D (n + 1)).factorial.size ≤ W :=
      h (n + 1) (le_refl _) _ (by simp [gaussianLogIntegerWork, gaussianLogIntegerRun])
    have hd : (gaussianLogIntegerRun A D (n + 1)).denominator.size ≤ W :=
      h (n + 1) (le_refl _) _ (by simp [gaussianLogIntegerWork, gaussianLogIntegerRun])
    have hn : (gaussianLogIntegerRun A D (n + 1)).numerator.size ≤ W :=
      h (n + 1) (le_refl _) _ (by simp [gaussianLogIntegerWork, gaussianLogIntegerRun])
    have hj := h (n + 1) (le_refl _) (n + 1) (by simp [gaussianLogIntegerWork])
    have hm : (gaussianLogIntegerRun A D (n + 1)).multiplications.size ≤ W + 3 := by
      rw [(scan_log_counters A D (n + 1)).1]
      exact (scan_nat_product_bits 6 (n + 1) 3 W (by decide) hj).trans (by omega)
    have ha : (gaussianLogIntegerRun A D (n + 1)).additions.size ≤ W := by
      rw [(scan_log_counters A D (n + 1)).2]; exact hj
    dsimp only [gaussianLogStateWords]
    omega

private theorem log_live_nodes_bound (e u b W : ℕ) (hw : GaussianLogWorkBounded e u b W) :
    ∀ x ∈ log_live_reference_nodes e u b,
      x.1 ≤ 6 * (W + 16) ∧ x.2 ≤ 8 * (gaussianLogTerms e u (b + 2) + 1) * (W + 16) + 8192 * (W + 16) ^ 2 := by
  let n := gaussianLogTerms e u (b + 2)
  let a := gaussianLogIntegerRun (2 ^ u.size - u) (2 ^ u.size) n
  let c := gaussianLogIntegerRun 1 2 n
  let w := (u.size : ℤ) - e
  let ac := (a.numerator : ℤ) * c.denominator
  let wc := w * c.numerator
  let wca := wc * a.denominator
  let num := -ac + wca
  let den := a.denominator * c.denominator
  let scale := (2 : ℕ) ^ b
  let quotient := ((scale : ℤ) * num) / (den : ℤ)
  -- Normalize the finite work list once, before extracting its fields.
  -- In particular casts of products/powers require lemmas, not defeq search
  -- through the recursive log state.
  have hd := hw.2.2
  simp only [gaussianIntegerLogWork, List.forall_mem_cons] at hd
  rcases hd with ⟨hm, he, hu, hwbits, han, had, hcn, hcd, hac,
    hwc, hwca, _hneg, hnum, hden', hscale', hscaled', hquot'⟩
  simp only [Int.natAbs_natCast] at hm he hu han had hcn hcd
  change w.natAbs.size ≤ W at hwbits
  change ac.natAbs.size ≤ W at hac
  change wc.natAbs.size ≤ W at hwc
  change wca.natAbs.size ≤ W at hwca
  change num.natAbs.size ≤ W at hnum
  have hden : den.size ≤ W := by
    simpa only [← Nat.cast_mul, Int.natAbs_natCast] using hden'
  have hscale : scale.size ≤ W := by
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = (2 : ℕ) by decide] using hscale'
  have hscaled : ((scale : ℤ) * num).natAbs.size ≤ W := by
    simpa only [scale, Nat.cast_pow, Nat.cast_ofNat] using hscaled'
  have hquot : quotient.natAbs.size ≤ W := by
    simpa only [quotient, scale, den, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hquot'.1
  have hbval : b + 1 ≤ W := by
    change (2 ^ b).size ≤ W at hscale
    simpa only [Nat.size_pow, show (2 : ℕ).size = 2 by decide, Nat.reduceSub, one_mul] using hscale
  have hb : b.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega : b ≤ W)
  have hnpos : 0 < n := by dsimp [n, gaussianLogTerms]; omega
  have hn : n.size ≤ W := scan_log_work_index _ _ n W hnpos hw.1
  have hma : a.multiplications.size ≤ W + 3 := by
    rw [show a.multiplications = 6 * n from (scan_log_counters _ _ n).1]
    have h := scan_nat_product_bits 6 n 3 W (by decide) hn
    omega
  have hmc : c.multiplications.size ≤ W + 3 := by
    rw [show c.multiplications = 6 * n from (scan_log_counters 1 2 n).1]
    have h := scan_nat_product_bits 6 n 3 W (by decide) hn
    omega
  have haa : a.additions.size ≤ W := by rw [show a.additions = n from (scan_log_counters _ _ n).2]; exact hn
  have hca : c.additions.size ≤ W := by rw [show c.additions = n from (scan_log_counters 1 2 n).2]; exact hn
  have hms : (a.multiplications + c.multiplications).size ≤ W + 4 := by
    have h := scan_nat_sum_bits _ _ (W + 3) (W + 3) hma hmc
    simpa only [max_self] using h
  have has : (a.additions + c.additions).size ≤ W + 1 := by
    have h := scan_nat_sum_bits _ _ W W haa hca
    simpa only [max_self] using h
  have hmout : (a.multiplications + c.multiplications + 5).size ≤ W + 8 := by
    have h := scan_nat_sum_bits _ 5 (W + 4) 3 hms (by decide)
    omega
  have haout : (a.additions + c.additions + 2).size ≤ W + 8 := by
    have h := scan_nat_sum_bits _ 2 (W + 1) 2 has (by decide)
    omega
  have hD : (2 ^ u.size).size ≤ W := hw.1 0 (by omega) _ (by simp [gaussianLogIntegerWork])
  have hA : (2 ^ u.size - u).size ≤ W := hw.1 0 (by omega) _ (by simp [gaussianLogIntegerWork])
  have hme : (u.size + e).size ≤ W + 1 := by
    simpa only [max_self] using scan_nat_sum_bits u.size e W W hm he
  have hme1 : (u.size + e + 1).size ≤ W + 2 := by
    have h := scan_nat_sum_bits (u.size + e) 1 (W + 1) 1 hme (by decide); omega
  have hh : (u.size + e + 1).size.size ≤ W + 2 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans hme1
  have hbs : (b + 2).size ≤ W + 3 := by
    have h := scan_nat_sum_bits b 2 W 2 hb (by decide); omega
  have hnh : (b + 2 + (u.size + e + 1).size).size ≤ W :=
    (Nat.size_le_size (show b + 2 + (u.size + e + 1).size ≤ n by dsimp [n, gaussianLogTerms]; omega)).trans hn
  let V := W + 16
  let P := 8 * (n + 1) * V + 8192 * V ^ 2
  have hsimple : 6 * V ≤ P := by dsimp only [P, V]; nlinarith only [Nat.zero_le n, Nat.zero_le W]
  have simple (s : ℕ) (hs : s ≤ 6 * V) : s ≤ 6 * V ∧ s ≤ P := ⟨hs, hs.trans hsimple⟩
  have haWords := log_live_state_bound (2 ^ u.size - u) (2 ^ u.size) n W hw.1
  have hcWords := log_live_state_bound 1 2 n W hw.2.1
  have haPeak : (gaussianLogLoopLive (2 ^ u.size - u) (2 ^ u.size) n).peak ≤ P := by
    apply (gaussian_log_loop_live_peak _ _ _ _ hw.1).trans
    dsimp only [P, V]; gcongr <;> omega
  have hcPeak : (gaussianLogLoopLive 1 2 n).peak ≤ P := by
    apply (gaussian_log_loop_live_peak _ _ _ _ hw.2.1).trans
    dsimp only [P, V]; gcongr <;> omega
  have imulbound (x y : ℤ) (hx : x.natAbs.size ≤ W) (hy : y.natAbs.size ≤ W) : (gaussianScanIntMulLive x y).peak ≤ P := by
    have hp := gaussian_scan_int_mul_live_peak x y
    have harg : x.natAbs.size + y.natAbs.size + 4 ≤ 2 * (W + 16) := by omega
    have hh := Nat.pow_le_pow_left harg 2
    dsimp only [P, V]
    nlinarith only [hp, hh, Nat.zero_le ((n + 1) * (W + 16)), Nat.zero_le ((W + 16) ^ 2)]
  have nmulbound (x y : ℕ) (hx : x.size ≤ W) (hy : y.size ≤ W) : (gaussianScanNatMulLive x y).peak ≤ P := by
    have hp := (gaussian_scan_nat_mul_live_certificate x y).2.1
    have harg : x.size + y.size + 4 ≤ 2 * (W + 16) := by omega
    have hh := Nat.pow_le_pow_left harg 2
    dsimp only [P, V]
    nlinarith only [hp, hh, Nat.zero_le ((n + 1) * (W + 16)), Nat.zero_le ((W + 16) ^ 2)]
  have divbound (x : ℤ) (y : ℕ) (hx : x.natAbs.size ≤ W) (hy : y.size ≤ W) : (gaussianScanIntDivLive x y).peak ≤ P := by
    have hp := gaussian_scan_int_div_live_peak x y
    have harg : x.natAbs.size + y.size + 4 ≤ 2 * (W + 16) := by omega
    have hh := Nat.pow_le_pow_left harg 2
    dsimp only [P, V]
    nlinarith only [hp, hh, Nat.zero_le ((n + 1) * (W + 16)), Nat.zero_le ((W + 16) ^ 2)]
  have m1 := imulbound a.numerator c.denominator (by simpa only [Int.natAbs_natCast] using han) (by simpa only [Int.natAbs_natCast] using hcd)
  have m2 := imulbound w c.numerator hwbits (by simpa only [Int.natAbs_natCast] using hcn)
  have m3 := imulbound wc a.denominator hwc (by simpa only [Int.natAbs_natCast] using had)
  have m4 := nmulbound a.denominator c.denominator had hcd
  have m5 := imulbound scale num (by simpa only [Int.natAbs_natCast] using hscale) hnum
  have dv := divbound ((scale : ℤ) * num) den hscaled hden
  dsimp only [n, a, c, w, ac, wc, wca, num, den, scale, quotient, V, P, gaussianLogTerms] at *
  intro x hx
  simp only [log_live_reference_nodes, List.mem_cons, List.not_mem_nil, or_false,
    Int.natAbs_natCast, Int.natAbs_neg, gaussianLogResultWords, Int.natAbs_zero, Nat.size_zero, Nat.size_one] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · exact ⟨haWords, haPeak⟩
  · exact ⟨hcWords, hcPeak⟩
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · exact ⟨by omega, m1⟩
  · exact ⟨by omega, m2⟩
  · exact ⟨by omega, m3⟩
  · apply simple; omega
  · apply simple; omega
  · exact ⟨by omega, m4⟩
  · apply simple; omega
  · apply simple; omega
  · exact ⟨by omega, m5⟩
  · exact ⟨by omega, dv⟩
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega
  · apply simple; omega

/-- G374: complete numerical log residency without multiplying scratch by n. -/
theorem gaussian_integer_log_live_peak (e u b W : ℕ) (hw : GaussianLogWorkBounded e u b W) :
    (gaussianIntegerLogLive e u b).peak ≤
      16 * (gaussianLogTerms e u (b + 2) + 1) * (W + 16) + 32768 * (W + 16) ^ 2 := by
  have hs := gaussian_numeric_sequence_peak_bound (log_live_reference_nodes e u b) (6 * (W + 16))
    (8 * (gaussianLogTerms e u (b + 2) + 1) * (W + 16) + 8192 * (W + 16) ^ 2)
    (log_live_nodes_bound e u b W hw)
  have hlen : (log_live_reference_nodes e u b).length = 33 := rfl
  rw [hlen] at hs
  have he : e.size ≤ W := by simpa only [Int.natAbs_natCast] using hw.2.2 (e : ℤ) (by simp [gaussianIntegerLogWork])
  have hu : u.size ≤ W := by simpa only [Int.natAbs_natCast] using hw.2.2 (u : ℤ) (by simp [gaussianIntegerLogWork])
  have hbval : b + 1 ≤ W := by
    have h := hw.2.2 ((2 : ℤ) ^ b) (by simp [gaussianIntegerLogWork])
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl, Nat.size_pow] using h
  have hb : b.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega : b ≤ W)
  rw [log_live_peak_reference]
  nlinarith only [hs, he, hu, hb, Nat.zero_le (gaussianLogTerms e u (b + 2))]

theorem gaussian_integer_log_live_certificate : ∀ (e u b W : ℕ), GaussianLogWorkBounded e u b W →
  let r := gaussianIntegerLogLive e u b
  r.previous = gaussianScanIntegerLog e u b ∧ r.previous.value = gaussianCountedIntegerLog e u b ∧
  r.previous.charge ≤ 131072 * (gaussianLogTerms e u (b + 2) + 1) * (W + 16) ^ 2 ∧
  r.peak ≤ 16 * (gaussianLogTerms e u (b + 2) + 1) * (W + 16) + 32768 * (W + 16) ^ 2
 := by
  intro e u b W hw
  have heq := gaussian_integer_log_live_previous e u b
  refine ⟨heq, ?_, ?_, gaussian_integer_log_live_peak e u b W hw⟩
  · rw [heq]; exact gaussian_scan_integer_log_value e u b
  · rw [heq]; exact (gaussian_scan_integer_log_certificate e u b).2 W hw

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
