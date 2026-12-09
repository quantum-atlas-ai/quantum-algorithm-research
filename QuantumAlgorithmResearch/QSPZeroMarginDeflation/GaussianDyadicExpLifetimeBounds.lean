import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLifetimeFinish
set_option backward.isDefEq.respectTransparency false
/-! Actual exp work lists bound retained stage results and one active scratch. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem exp_lifetime_last_power (x : GaussianDyadicScalar) (D n W : ℕ) (hn : 0 < n)
    (hw : ∀ i : ℕ, i < n → ∀ z ∈ gaussianExpIntegerWork x D i, z.natAbs.size ≤ W) :
    GaussianScalarBits (gaussianExpIntegerRun x D n).power W := by
  cases n with
  | zero => omega
  | succ n =>
    have h := hw n (Nat.lt_succ_self n)
    change GaussianScalarBits (gaussianIntegerMul (gaussianExpIntegerRun x D n).power x) W
    exact ⟨h _ (by simp [gaussianExpIntegerWork]), h _ (by simp [gaussianExpIntegerWork])⟩

private def exp_lifetime_nodes (a B b : ℕ) (x : GaussianDyadicScalar) : List (ℕ × ℕ) :=
  let n := gaussianExpTerms B (b + 2)
  let h := gaussianExpScale B
  let D := 2 ^ (a + h)
  let r := gaussianExpIntegerRun x D n
  let q := gaussianIntegerSquareRun ⟨r.numerator, r.denominator⟩ h
  let out := gaussianExpResultWords (gaussianScanExpFinish b n h r q).value
  show List (ℕ × ℕ) from [(gaussianExpSetupWords ⟨n, h, D⟩, (gaussianExpSetupLive a B b).peak),
    (gaussianExpStateWords r, (gaussianExpLoopLive x D n).peak),
    (gaussianSquareStateWords q, (gaussianSquareLoopLive ⟨r.numerator, r.denominator⟩ h).peak),
    (out, (gaussianExpFinishLive b n h r q).peak), (out, out)]

private theorem exp_lifetime_peak_reference (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianIntegerExpLive a x B b).peak =
      a.size + x.1.natAbs.size + x.2.natAbs.size + B.size + b.size + 8 + gaussianNumericSequencePeak (exp_lifetime_nodes a B b x) := by
  simp only [gaussianIntegerExpLive, exp_lifetime_nodes, gaussian_exp_setup_live_previous,
    gaussian_scan_exp_setup_value, gaussian_exp_loop_live_previous, gaussian_scan_exp_loop_value,
    gaussian_square_loop_live_previous, gaussian_scan_square_loop_value, gaussian_exp_finish_live_previous]

private theorem exp_lifetime_nodes_bound (a B b W : ℕ) (x : GaussianDyadicScalar)
    (hw : GaussianExpWorkBounded a x B b W) :
    let n := gaussianExpTerms B (b + 2)
    let h := gaussianExpScale B
    ∀ z ∈ exp_lifetime_nodes a B b x, z.1 ≤ 7 * (W + 32) ∧
      z.2 ≤ 32 * (n + h + 2) * (W + 32) + 262144 * (W + 32) ^ 2 := by
  let n := gaussianExpTerms B (b + 2)
  let h := gaussianExpScale B
  let D := 2 ^ (a + h)
  let r := gaussianExpIntegerRun x D n
  let q := gaussianIntegerSquareRun ⟨r.numerator, r.denominator⟩ h
  have hparam := gaussian_exp_lifetime_parameters a B b W x hw
  change a + h + 1 ≤ W ∧ b + 1 ≤ W ∧ n.size ≤ W ∧ B.size ≤ W at hparam
  obtain ⟨ha, hb, hn, hB⟩ := hparam
  have hh : h.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hnpos : 0 < n := by dsimp only [n, gaussianExpTerms]; omega
  have hhpos : 0 < h := by dsimp only [h, gaussianExpScale]; omega
  have hz := hw.1 0 hnpos
  have hx : GaussianScalarBits x W :=
    ⟨hz x.1 (by simp [gaussianExpIntegerWork]), hz x.2 (by simp [gaussianExpIntegerWork])⟩
  have hD : D.size ≤ W := by simpa only [D, Nat.size_pow] using ha
  have hrm : r.multiplications.size ≤ W + 4 := by
    rw [show r.multiplications = 8 * n from (gaussian_exp_loop_counter_values x D n).1]
    exact gaussian_exp_lifetime_counter_bits 8 n W (by decide) hn
  have hra : r.additions.size ≤ W + 4 := by
    rw [show r.additions = 4 * n from (gaussian_exp_loop_counter_values x D n).2]
    exact gaussian_exp_lifetime_counter_bits 4 n W (by decide) hn
  have hqm : q.multiplications.size ≤ W + 4 := by
    rw [show q.multiplications = 5 * h from (gaussian_square_loop_counter_values ⟨r.numerator, r.denominator⟩ h).1]
    exact gaussian_exp_lifetime_counter_bits 5 h W (by decide) hh
  have hqa : q.additions.size ≤ W + 4 := by
    rw [show q.additions = 2 * h from (gaussian_square_loop_counter_values ⟨r.numerator, r.denominator⟩ h).2]
    exact gaussian_exp_lifetime_counter_bits 2 h W (by decide) hh

  have hq0 := hw.2.1 0 hhpos
  have hrr : r.numerator.1.natAbs.size ≤ W :=
    hq0 r.numerator.1 (by simp [gaussianIntegerSquareWork, gaussianIntegerSquareRun, r, D, n, h])
  have hri : r.numerator.2.natAbs.size ≤ W :=
    hq0 r.numerator.2 (by simp [gaussianIntegerSquareWork, gaussianIntegerSquareRun, r, D, n, h])
  have hrd : r.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using hq0 (r.denominator : ℤ)
      (by simp [gaussianIntegerSquareWork, gaussianIntegerSquareRun, r, D, n, h])
  have hpower := exp_lifetime_last_power x D n W hnpos hw.1
  have hrw : gaussianExpStateWords r ≤ 7 * (W + 16) := by
    obtain ⟨hpr, hpi⟩ := hpower
    change r.power.1.natAbs.size ≤ W at hpr
    change r.power.2.natAbs.size ≤ W at hpi
    dsimp only [gaussianExpStateWords, gaussianExpStateScan]
    omega
  have hfin : ∀ z ∈ [q.value.numerator.1, q.value.numerator.2, (q.value.denominator : ℤ),
      (2 : ℤ) ^ b, (2 : ℤ) ^ b * q.value.numerator.1, (2 : ℤ) ^ b * q.value.numerator.2,
      ((2 : ℤ) ^ b * q.value.numerator.1) / (q.value.denominator : ℤ),
      ((2 : ℤ) ^ b * q.value.numerator.2) / (q.value.denominator : ℤ)], z.natAbs.size ≤ W := by
    simpa only [gaussianIntegerExpWork, gaussianIntegerExpFraction] using hw.2.2
  have hqw : gaussianSquareStateWords q ≤ 5 * (W + 16) := by
    have hr := hfin q.value.numerator.1 (by simp)
    have hi := hfin q.value.numerator.2 (by simp)
    have hd : q.value.denominator.size ≤ W := by
      simpa only [Int.natAbs_natCast] using hfin (q.value.denominator : ℤ) (by simp)
    dsimp only [gaussianSquareStateWords, gaussianSquareStateScan]
    omega
  have hout : gaussianExpResultWords (gaussianScanExpFinish b n h r q).value ≤ 7 * (W + 32) := by
    have hm0 := gaussian_exp_lifetime_nat_add_bits r.multiplications q.multiplications (W + 4) hrm hqm
    have hm := gaussian_exp_lifetime_nat_add_bits (r.multiplications + q.multiplications) 2 (W + 5) hm0
      (by rw [show (2 : ℕ).size = 2 by decide]; omega)
    have had := gaussian_exp_lifetime_nat_add_bits r.additions q.additions (W + 4) hra hqa
    have hor := hfin (((2 : ℤ) ^ b * q.value.numerator.1) / (q.value.denominator : ℤ)) (by simp)
    have hoi := hfin (((2 : ℤ) ^ b * q.value.numerator.2) / (q.value.denominator : ℤ)) (by simp)
    simp only [gaussianScanExpFinish, gaussian_scan_pow2_value, gaussianScanNatCast,
      gaussian_scan_int_mul_value, gaussian_scan_int_div_value, gaussianScanNatAdd,
      Nat.cast_pow, Nat.cast_ofNat, gaussianExpResultWords, show (2 : ℕ).size = 2 by decide]
    omega
  let V := W + 32
  let K := 32 * (n + h + 2) * V + 262144 * V ^ 2
  have hV : 1 ≤ V := by dsimp only [V]; omega
  have hsimple : 64 * (W + 16) ≤ K := by
    dsimp only [K, V]
    nlinarith only [Nat.zero_le n, Nat.zero_le h, Nat.zero_le ((W + 32) ^ 2)]
  have hsetup := gaussian_exp_setup_live_peak a B b W ha hb hn hB
  have hsetupWords : gaussianExpSetupWords ⟨n, h, D⟩ ≤ 7 * V := by
    dsimp only [gaussianExpSetupWords, V]; omega
  have hrPeak : (gaussianExpLoopLive x D n).peak ≤ K := by
    have ht := gaussian_exp_loop_live_peak x D n W hx hD hw.1
    have harg : W + n.size + 16 ≤ 2 * V := by dsimp only [V]; omega
    have hbnd := ht.trans (Nat.add_le_add (Nat.mul_le_mul_left _ harg)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg 2)))
    dsimp only [K]
    nlinarith only [hbnd, Nat.zero_le ((h + 1) * V)]
  have hqPeak : (gaussianSquareLoopLive ⟨r.numerator, r.denominator⟩ h).peak ≤ K := by
    have ht := gaussian_square_loop_live_peak ⟨r.numerator, r.denominator⟩ h W ⟨⟨hrr, hri⟩, hrd⟩ hw.2.1
    have harg : W + h.size + 16 ≤ 2 * V := by dsimp only [V]; omega
    have hbnd := ht.trans (Nat.add_le_add (Nat.mul_le_mul_left _ harg)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg 2)))
    dsimp only [K]
    nlinarith only [hbnd, Nat.zero_le ((n + 1) * V)]
  have hfPeak := gaussian_exp_finish_live_peak b n h W r q hrw hqw hb hn hh hrm hra hqm hqa hfin
  have hfinish : (gaussianExpFinishLive b n h r q).peak ≤ K := by
    dsimp only [K, V]
    nlinarith only [hfPeak, Nat.zero_le ((n + h + 2) * (W + 32)), Nat.zero_le ((W + 32) ^ 2)]
  have houtK : gaussianExpResultWords (gaussianScanExpFinish b n h r q).value ≤ K :=
    hout.trans (by dsimp only [K, V]; nlinarith only [Nat.zero_le n, Nat.zero_le h, Nat.zero_le ((W + 32) ^ 2)])
  dsimp only
  intro z hz
  change z ∈ [(gaussianExpSetupWords ⟨n, h, D⟩, (gaussianExpSetupLive a B b).peak),
    (gaussianExpStateWords r, (gaussianExpLoopLive x D n).peak),
    (gaussianSquareStateWords q, (gaussianSquareLoopLive ⟨r.numerator, r.denominator⟩ h).peak),
    (gaussianExpResultWords (gaussianScanExpFinish b n h r q).value, (gaussianExpFinishLive b n h r q).peak),
    (gaussianExpResultWords (gaussianScanExpFinish b n h r q).value, gaussianExpResultWords (gaussianScanExpFinish b n h r q).value)] at hz
  change z.1 ≤ 7 * V ∧ z.2 ≤ K
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hsetupWords, hsetup.trans hsimple⟩
  · exact ⟨hrw.trans (by dsimp only [V]; omega), hrPeak⟩
  · exact ⟨hqw.trans (by dsimp only [V]; omega), hqPeak⟩
  · exact ⟨hout, hfinish⟩
  · exact ⟨hout, houtK⟩

theorem gaussian_exp_lifetime_peak (a B b W : ℕ) (x : GaussianDyadicScalar)
    (hw : GaussianExpWorkBounded a x B b W) :
    let n := gaussianExpTerms B (b + 2)
    let h := gaussianExpScale B
    (gaussianIntegerExpLive a x B b).peak ≤
      128 * (n + h + 2) * (W + 32) + 1048576 * (W + 32) ^ 2 := by
  have hs := gaussian_numeric_sequence_peak_bound (exp_lifetime_nodes a B b x) (7 * (W + 32))
    (32 * (gaussianExpTerms B (b + 2) + gaussianExpScale B + 2) * (W + 32) + 262144 * (W + 32) ^ 2)
    (exp_lifetime_nodes_bound a B b W x hw)
  have hlen : (exp_lifetime_nodes a B b x).length = 5 := rfl
  rw [hlen] at hs
  have hp := gaussian_exp_lifetime_parameters a B b W x hw
  have ha : a.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hb : b.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hn : 0 < gaussianExpTerms B (b + 2) := by dsimp only [gaussianExpTerms]; omega
  have hz := hw.1 0 hn
  have hx1 := hz x.1 (by simp [gaussianExpIntegerWork])
  have hx2 := hz x.2 (by simp [gaussianExpIntegerWork])
  dsimp only
  rw [exp_lifetime_peak_reference]
  nlinarith only [hs, ha, hb, hp.2.2.2, hx1, hx2, Nat.zero_le W,
    Nat.zero_le (gaussianExpTerms B (b + 2) + gaussianExpScale B), Nat.zero_le ((W + 32) ^ 2)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
