import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFullExpScans
set_option backward.isDefEq.respectTransparency false
/-! Complete scalar pi scans, preserving every original integer and counter.
The exposed word audits provide the arithmetic and control lengths. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_scan_atan_step_value (D n : ℕ) :
    (gaussianScanAtanStep D n (gaussianAtanIntegerRun D n)).value = gaussianAtanIntegerRun D (n + 1) := by
  simp only [gaussianScanAtanStep, gaussianScanNatAdd, gaussian_scan_nat_mul_value,
    gaussianScanNatCast, gaussian_scan_int_mul_value, gaussianScanIntAdd, gaussianScanIntNeg,
    gaussianAtanIntegerRun, two_mul]

/-- G264: all six state fields, not only the returned fraction. -/
theorem gaussian_scan_atan_loop_value (D n : ℕ) :
    (gaussianScanAtanLoop D n).value = gaussianAtanIntegerRun D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gaussianScanAtanLoop, ih, gaussian_scan_atan_step_value]

private theorem pi_scan_counts (D n : ℕ) :
    (gaussianAtanIntegerRun D n).multiplications = 7 * n ∧
    (gaussianAtanIntegerRun D n).additions = n := by
  induction n with
  | zero => simp [gaussianAtanIntegerRun]
  | succ n ih => simp only [gaussianAtanIntegerRun]; constructor <;> omega

private theorem pi_counter_bits (n W : ℕ) (hn : n.size ≤ W) : (7 * n).size ≤ W + 3 := by
  have h := gaussian_integer_mul_bits (7 : ℤ) (n : ℤ) 3 W (by decide)
    (by simpa only [Int.natAbs_natCast] using hn)
  norm_cast at h
  omega

private theorem pi_nmul_fee (x y W : ℕ) (hx : x.size ≤ W) (hy : y.size ≤ W) :
    (gaussianScanNatMul x y).charge ≤ 512 * (W + 1) ^ 2 := by
  calc
    _ ≤ 128 * (x.size + y.size + 2) ^ 2 := gaussian_scan_nat_mul_charge x y
    _ ≤ 128 * (2 * W + 2) ^ 2 := by gcongr; omega
    _ = _ := by ring

private theorem pi_imul_fee (x y : ℤ) (W : ℕ) (hx : x.natAbs.size ≤ W) (hy : y.natAbs.size ≤ W) :
    (gaussianScanIntMul x y).charge ≤ 512 * (W + 1) ^ 2 := by
  calc
    _ ≤ 128 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 := gaussian_scan_int_mul_charge x y
    _ ≤ 128 * (2 * W + 2) ^ 2 := by gcongr; omega
    _ = _ := by ring

/-- Proof-only expansion of the actual step, not a production side call. -/
private def pi_step_state (D n : ℕ) (r : GaussianAtanIntegerState) : GaussianAtanIntegerState :=
  let odd := n + n + 1
  let scale := D * D * odd
  ⟨odd * r.weight, scale * r.denominator, (scale : ℤ) * r.numerator + r.sign * (D * r.weight : ℕ),
    -r.sign, r.multiplications + 7, r.additions + 1⟩

private def pi_step_fee (D n : ℕ) (r : GaussianAtanIntegerState) : ℕ :=
  let odd := n + n + 1
  let scale := D * D * odd
  let term := D * r.weight
  (gaussianScanNatAdd n n).charge + (gaussianScanNatAdd (n + n) 1).charge +
    (gaussianScanNatMul D D).charge + (gaussianScanNatMul (D * D) odd).charge +
    (gaussianScanNatMul D r.weight).charge + (gaussianScanNatMul odd r.weight).charge +
    (gaussianScanNatMul scale r.denominator).charge + (gaussianScanNatCast scale).charge +
    (gaussianScanNatCast term).charge + (gaussianScanIntMul scale r.numerator).charge +
    (gaussianScanIntMul r.sign term).charge +
    (gaussianScanIntAdd ((scale : ℤ) * r.numerator) (r.sign * term)).charge +
    (gaussianScanIntNeg r.sign).charge + (gaussianScanNatAdd r.multiplications 7).charge +
    (gaussianScanNatAdd r.additions 1).charge +
    8 * (D.size + n.size + odd.size + gaussianAtanStateScan r +
      gaussianAtanStateScan (pi_step_state D n r) + 8)

private theorem pi_step_fee_eq (D n : ℕ) (r : GaussianAtanIntegerState) :
    (gaussianScanAtanStep D n r).charge = pi_step_fee D n r := by
  simp only [gaussianScanAtanStep, pi_step_fee, pi_step_state, gaussianScanNatAdd,
    gaussian_scan_nat_mul_value, gaussianScanNatCast, gaussian_scan_int_mul_value,
    gaussianScanIntAdd, gaussianScanIntNeg]

private theorem pi_step_charge (D n W : ℕ)
    (hw : ∀ z ∈ gaussianAtanIntegerWork D n, z.natAbs.size ≤ W) :
    (gaussianScanAtanStep D n (gaussianAtanIntegerRun D n)).charge ≤ 65536 * (W + 16) ^ 2 := by
  let r := gaussianAtanIntegerRun D n
  let out := gaussianAtanIntegerRun D (n + 1)
  let odd := n + n + 1
  let scale := D * D * odd
  let term := D * r.weight
  simp only [gaussianAtanIntegerWork, two_mul, List.forall_mem_cons] at hw
  rcases hw with ⟨hD, hj, hsquare, hscale, hweight, hden, hnum, hsign,
    hterm, hsigned, hscaled, houtnum, houtweight, houtden⟩
  simp only [Int.natAbs_natCast] at hD hj hsquare hscale hweight hden hterm houtweight houtden
  change odd.size ≤ W at hj
  change scale.size ≤ W at hscale
  change r.weight.size ≤ W at hweight
  change r.denominator.size ≤ W at hden
  change r.numerator.natAbs.size ≤ W at hnum
  change r.sign.natAbs.size ≤ W at hsign
  change term.size ≤ W at hterm
  change (r.sign * (term : ℤ)).natAbs.size ≤ W at hsigned
  change ((scale : ℤ) * r.numerator).natAbs.size ≤ W at hscaled
  have hn : n.size ≤ W := (Nat.size_le_size (by dsimp only [odd]; omega : n ≤ odd)).trans hj
  have hn1 : (n + 1).size ≤ W := (Nat.size_le_size (by dsimp only [odd]; omega : n + 1 ≤ odd)).trans hj
  have htwice : (n + n).size ≤ W := (Nat.size_le_size (Nat.le_succ (n + n))).trans hj
  have hm : r.multiplications.size ≤ W + 3 := by
    rw [show r.multiplications = 7 * n from (pi_scan_counts D n).1]
    exact pi_counter_bits n W hn
  have ha : r.additions.size ≤ W := by
    rw [show r.additions = n from (pi_scan_counts D n).2]; exact hn
  have hom : out.multiplications.size ≤ W + 3 := by
    rw [show out.multiplications = 7 * (n + 1) from (pi_scan_counts D (n + 1)).1]
    exact pi_counter_bits (n + 1) W hn1
  have hoa : out.additions.size ≤ W := by
    rw [show out.additions = n + 1 from (pi_scan_counts D (n + 1)).2]; exact hn1
  have how : out.weight.size ≤ W := by
    simpa only [out, gaussianAtanIntegerRun, two_mul] using houtweight
  have hod : out.denominator.size ≤ W := by
    simpa only [out, gaussianAtanIntegerRun, two_mul] using houtden.1
  have hon : out.numerator.natAbs.size ≤ W := by
    simpa only [out, gaussianAtanIntegerRun, two_mul] using houtnum
  have hos : out.sign.natAbs.size ≤ W := by
    simpa only [out, gaussianAtanIntegerRun, Int.natAbs_neg] using hsign
  have hout : pi_step_state D n r = out := by
    simp only [pi_step_state, out, gaussianAtanIntegerRun, two_mul]; rfl
  have hcopy : 8 * (D.size + n.size + odd.size + gaussianAtanStateScan r +
      gaussianAtanStateScan (pi_step_state D n r) + 8) ≤ 256 * (W + 16) := by
    rw [hout]
    dsimp only [gaussianAtanStateScan]
    omega
  have m1 := pi_nmul_fee D D W hD hD
  have m2 := pi_nmul_fee (D * D) odd W hsquare hj
  have m3 := pi_nmul_fee D r.weight W hD hweight
  have m4 := pi_nmul_fee odd r.weight W hj hweight
  have m5 := pi_nmul_fee scale r.denominator W hscale hden
  have m6 := pi_imul_fee (scale : ℤ) r.numerator W (by simpa only [Int.natAbs_natCast] using hscale) hnum
  have m7 := pi_imul_fee r.sign (term : ℤ) W hsign (by simpa only [Int.natAbs_natCast] using hterm)
  have hsq : (W + 1) ^ 2 ≤ (W + 16) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hlin : W + 16 ≤ (W + 16) ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ W + 16) (by decide : 1 ≤ 2)
  rw [pi_step_fee_eq]
  change pi_step_fee D n r ≤ _
  dsimp only [pi_step_fee, gaussianScanNatAdd, gaussianScanNatCast, gaussianScanIntAdd, gaussianScanIntNeg]
  simp only [show (1 : ℕ).size = 1 by decide, show (7 : ℕ).size = 3 by decide]
  dsimp only [odd, scale, term] at hcopy m2 m4 m5 m6 m7 hj hscale hterm hsigned hscaled
  nlinarith only [m1, m2, m3, m4, m5, m6, m7, hcopy, hn, htwice, hm, ha,
    hscale, hterm, hsigned, hscaled, hsign, hsq, hlin]

/-- G265: all loop data, indices and production counters are paid. -/
theorem gaussian_scan_atan_loop_charge (D n W : ℕ) (hD : D.size ≤ W)
    (hw : ∀ i : ℕ, i < n → ∀ z ∈ gaussianAtanIntegerWork D i, z.natAbs.size ≤ W) :
    (gaussianScanAtanLoop D n).charge ≤ 65536 * (n + 1) * (W + 16) ^ 2 := by
  induction n with
  | zero =>
    have hlin : W + 16 ≤ (W + 16) ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ W + 16) (by decide : 1 ≤ 2)
    simp only [gaussianScanAtanLoop, Nat.zero_add, mul_one]
    omega
  | succ n ih =>
    have hh := ih (fun i hi => hw i (by omega))
    have hs := pi_step_charge D n W (hw n (by omega))
    simp only [gaussianScanAtanLoop, gaussian_scan_atan_loop_value]
    nlinarith only [hh, hs]

theorem gaussian_scan_pi_value (k : ℕ) : (gaussianScanPi k).value = gaussianCountedPi k := by
  simp only [gaussianScanPi, gaussianScanNatAdd, gaussian_scan_atan_loop_value,
    gaussianScanPiFinish, gaussianScanNatCast, gaussian_scan_int_mul_value, gaussianScanIntSub,
    gaussian_scan_nat_mul_value, gaussianCountedPi]

private theorem pi_nat_sum_bits (x y W : ℕ) (hx : x.size ≤ W) (hy : y.size ≤ W) :
    (x + y).size ≤ W + 1 := by
  have h := gaussian_integer_add_bits (x : ℤ) (y : ℤ) W W
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [← Nat.cast_add, Int.natAbs_natCast, max_self] using h

private def pi_finish_fee (k : ℕ) (a c : GaussianAtanIntegerState) : ℕ :=
  let an := 16 * a.numerator
  let cn := 4 * c.numerator
  let ac := an * c.denominator
  let ca := cn * a.denominator
  let num := ac - ca
  (gaussianScanNatCast a.denominator).charge + (gaussianScanNatCast c.denominator).charge +
    (gaussianScanIntMul 16 a.numerator).charge + (gaussianScanIntMul an c.denominator).charge +
    (gaussianScanIntMul 4 c.numerator).charge + (gaussianScanIntMul cn a.denominator).charge +
    (gaussianScanIntSub ac ca).charge + (gaussianScanNatMul a.denominator c.denominator).charge +
    (gaussianScanNatAdd a.multiplications c.multiplications).charge +
    (gaussianScanNatAdd (a.multiplications + c.multiplications) 5).charge +
    (gaussianScanNatAdd a.additions c.additions).charge + (gaussianScanNatAdd (a.additions + c.additions) 1).charge +
    8 * (k.size + a.numerator.natAbs.size + a.denominator.size + c.numerator.natAbs.size +
      c.denominator.size + a.multiplications.size + c.multiplications.size + a.additions.size +
      c.additions.size + num.natAbs.size + (a.denominator * c.denominator).size +
      (a.multiplications + c.multiplications + 5).size + (a.additions + c.additions + 1).size + 16)

private theorem pi_finish_fee_eq (k : ℕ) (a c : GaussianAtanIntegerState) :
    (gaussianScanPiFinish k a c).charge = pi_finish_fee k a c := by
  simp only [gaussianScanPiFinish, pi_finish_fee, gaussianScanNatCast, gaussian_scan_int_mul_value,
    gaussianScanIntSub, gaussian_scan_nat_mul_value, gaussianScanNatAdd]

private theorem pi_finish_charge (k W : ℕ) (a c : GaussianAtanIntegerState)
    (hk : k.size ≤ W) (han : a.numerator.natAbs.size ≤ W) (had : a.denominator.size ≤ W)
    (hcn : c.numerator.natAbs.size ≤ W) (hcd : c.denominator.size ≤ W)
    (ham : a.multiplications.size ≤ W + 3) (hcm : c.multiplications.size ≤ W + 3)
    (haa : a.additions.size ≤ W + 3) (hca : c.additions.size ≤ W + 3) :
    (gaussianScanPiFinish k a c).charge ≤ 32768 * (W + 16) ^ 2 := by
  have had' : (a.denominator : ℤ).natAbs.size ≤ W := by simpa only [Int.natAbs_natCast] using had
  have hcd' : (c.denominator : ℤ).natAbs.size ≤ W := by simpa only [Int.natAbs_natCast] using hcd
  have ha : (16 * a.numerator).natAbs.size ≤ W + 5 := by
    have h := gaussian_integer_mul_bits 16 a.numerator 5 W (by decide) han
    omega
  have hc : (4 * c.numerator).natAbs.size ≤ W + 5 := by
    have h := gaussian_integer_mul_bits 4 c.numerator 3 W (by decide) hcn
    omega
  have hac : (16 * a.numerator * c.denominator).natAbs.size ≤ 2 * W + 5 := by
    have h := gaussian_integer_mul_bits (16 * a.numerator) c.denominator (W + 5) W ha hcd'
    omega
  have hcc : (4 * c.numerator * a.denominator).natAbs.size ≤ 2 * W + 5 := by
    have h := gaussian_integer_mul_bits (4 * c.numerator) a.denominator (W + 5) W hc had'
    omega
  have hnum : (16 * a.numerator * c.denominator - 4 * c.numerator * a.denominator).natAbs.size ≤ 2 * W + 6 := by
    have hneg : (-(4 * c.numerator * a.denominator)).natAbs.size ≤ 2 * W + 5 := by
      simpa only [Int.natAbs_neg] using hcc
    have h := gaussian_integer_add_bits (16 * a.numerator * c.denominator)
      (-(4 * c.numerator * a.denominator)) (2 * W + 5) (2 * W + 5) hac hneg
    simpa only [sub_eq_add_neg, max_self] using h
  have hden : (a.denominator * c.denominator).size ≤ 2 * W := by
    have h := gaussian_integer_mul_bits (a.denominator : ℤ) (c.denominator : ℤ) W W had' hcd'
    simpa only [← Nat.cast_mul, Int.natAbs_natCast, two_mul] using h
  have hm0 := pi_nat_sum_bits a.multiplications c.multiplications (W + 3) ham hcm
  have hm := pi_nat_sum_bits (a.multiplications + c.multiplications) 5 (W + 4) hm0
    (by rw [show (5 : ℕ).size = 3 by decide]; omega)
  have ha0 := pi_nat_sum_bits a.additions c.additions (W + 3) haa hca
  have hadd := pi_nat_sum_bits (a.additions + c.additions) 1 (W + 4) ha0 (by norm_num)
  have c16 : (16 : ℤ).natAbs.size ≤ W + 5 := by rw [show (16 : ℤ).natAbs.size = 5 by decide]; omega
  have c4 : (4 : ℤ).natAbs.size ≤ W + 5 := by rw [show (4 : ℤ).natAbs.size = 3 by decide]; omega
  have m1 := pi_imul_fee 16 a.numerator (W + 5) c16 (by omega)
  have m2 := pi_imul_fee (16 * a.numerator) c.denominator (W + 5) ha (by omega)
  have m3 := pi_imul_fee 4 c.numerator (W + 5) c4 (by omega)
  have m4 := pi_imul_fee (4 * c.numerator) a.denominator (W + 5) hc (by omega)
  have m5 := pi_nmul_fee a.denominator c.denominator W had hcd
  have hsq : (W + 5 + 1) ^ 2 ≤ (W + 16) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq1 : (W + 1) ^ 2 ≤ (W + 16) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hlin : W + 16 ≤ (W + 16) ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ W + 16) (by decide : 1 ≤ 2)
  rw [pi_finish_fee_eq]
  dsimp only [pi_finish_fee, gaussianScanNatCast, gaussianScanIntSub, gaussianScanNatAdd]
  simp only [show (5 : ℕ).size = 3 by decide, show (1 : ℕ).size = 1 by decide]
  nlinarith only [hk, han, had, hcn, hcd, ham, hcm, haa, hca, hac, hcc, hnum, hden,
    hm0, hm, ha0, hadd, m1, m2, m3, m4, m5, hsq, hsq1, hlin]

/-- G266: the complete counted pi value, with all declared scalar scans. -/
theorem gaussian_scan_pi_certificate (k : ℕ) :
    let r := gaussianScanPi k
    r.value = gaussianCountedPi k ∧ r.charge ≤ (2 : ℕ) ^ 30 * (k + 8) ^ 5 := by
  refine ⟨gaussian_scan_pi_value k, ?_⟩
  let S := k + 8
  let W := 16 * S ^ 2
  let n := k + 3
  let a := gaussianAtanIntegerRun 5 n
  let c := gaussianAtanIntegerRun 239 n
  have hS : 8 ≤ S := by dsimp only [S]; omega
  have h12 : S ≤ S ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ S) (by decide : 1 ≤ 2)
  have hSW : S ≤ W := by dsimp only [W]; nlinarith only [h12]
  have hnS : n + 1 ≤ S := by dsimp only [n, S]; omega
  have hk : k.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by dsimp only [S] at hSW; omega)
  have hn : n.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hp : gaussianPiBits k ≤ W := (gaussian_integer_pi_bits k).2.2.2
  have haW : gaussianAtanBits 5 n ≤ W :=
    (show gaussianAtanBits 5 n ≤ gaussianPiBits k by dsimp only [gaussianPiBits, n]; omega).trans hp
  have hcW : gaussianAtanBits 239 n ≤ W :=
    (show gaussianAtanBits 239 n ≤ gaussianPiBits k by dsimp only [gaussianPiBits, n]; omega).trans hp
  have hw5 := gaussian_atan_integer_work_bits 5 n
  have hw239 := gaussian_atan_integer_work_bits 239 n
  have hd5 : (5 : ℕ).size ≤ W := by rw [show (5 : ℕ).size = 3 by decide]; omega
  have hd239 : (239 : ℕ).size ≤ W := by rw [show (239 : ℕ).size = 8 by decide]; omega
  have l1 := gaussian_scan_atan_loop_charge 5 n W hd5 (fun i hi z hz => (hw5.2 i hi z hz).trans haW)
  have l2 := gaussian_scan_atan_loop_charge 239 n W hd239 (fun i hi z hz => (hw239.2 i hi z hz).trans hcW)
  have sa := hw5.1 n (le_refl _)
  have sc := hw239.1 n (le_refl _)
  have han : a.numerator.natAbs.size ≤ W := sa.2.2.1.trans haW
  have had : a.denominator.size ≤ W := sa.2.1.trans haW
  have hcn : c.numerator.natAbs.size ≤ W := sc.2.2.1.trans hcW
  have hcd : c.denominator.size ≤ W := sc.2.1.trans hcW
  have ham : a.multiplications.size ≤ W + 3 := by
    rw [show a.multiplications = 7 * n from (pi_scan_counts 5 n).1]; exact pi_counter_bits n W hn
  have hcm : c.multiplications.size ≤ W + 3 := by
    rw [show c.multiplications = 7 * n from (pi_scan_counts 239 n).1]; exact pi_counter_bits n W hn
  have haa : a.additions.size ≤ W + 3 := by
    rw [show a.additions = n from (pi_scan_counts 5 n).2]; omega
  have hca : c.additions.size ≤ W + 3 := by
    rw [show c.additions = n from (pi_scan_counts 239 n).2]; omega
  have hf := pi_finish_charge k W a c hk han had hcn hcd ham hcm haa hca
  have hU : W + 16 ≤ 32 * S ^ 2 := by dsimp only [W]; nlinarith only [hS, h12]
  have hc : 65536 * (n + 1) * (W + 16) ^ 2 ≤ (2 : ℕ) ^ 26 * S ^ 5 := by
    calc
      _ ≤ 65536 * S * (32 * S ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have h45 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ (by omega : 1 ≤ S) (by decide)
  have hfin : (gaussianScanPiFinish k a c).charge ≤ (2 : ℕ) ^ 25 * S ^ 5 := by
    calc
      _ ≤ 32768 * (W + 16) ^ 2 := hf
      _ ≤ 32768 * (32 * S ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU 2)
      _ = (2 : ℕ) ^ 25 * S ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h45
  have h15 : S ≤ S ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ S) (by decide : 1 ≤ 5)
  have hidx : (gaussianScanNatAdd k 3).charge ≤ 16 * S ^ 5 := by
    have hks : k.size ≤ S := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by dsimp only [S]; omega)
    dsimp only [gaussianScanNatAdd]
    rw [show (3 : ℕ).size = 2 by decide]
    nlinarith only [hks, hS, h15]
  have hl1 := l1.trans hc
  have hl2 := l2.trans hc
  dsimp only [gaussianScanPi]
  simp only [gaussianScanNatAdd, gaussian_scan_atan_loop_value]
  change 4 * (k.size + (3 : ℕ).size + 2) + (gaussianScanAtanLoop 5 n).charge +
    (gaussianScanAtanLoop 239 n).charge + (gaussianScanPiFinish k a c).charge ≤ (2 : ℕ) ^ 30 * S ^ 5
  dsimp only [gaussianScanNatAdd] at hidx
  norm_num at hl1 hl2 hfin ⊢
  nlinarith only [hl1, hl2, hfin, hidx, Nat.zero_le (S ^ 5)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
