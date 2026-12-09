import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedLogScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedResources
set_option backward.isDefEq.respectTransparency false
/-! The actual unified log interpretation preserves the full old state.
G192 bounds both loops, initialization and final scans; G193 supplies the
array certificate from the original input. Same-run FFT integration is
proved separately in GaussianDyadicLogScanPipeline. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- G190: value erasure retains every original data and production counter. -/
theorem gaussian_scan_log_loop_value (A D n : ℕ) :
    (gaussianScanLogLoop A D n).value = gaussianLogIntegerRun A D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gaussianScanLogLoop, ih, gaussian_scan_nat_mul_value, gaussianScanNatAdd,
      gaussianLogIntegerRun]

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

/-- The complete returned scalar/terms/arithmetic record has exact erasure. -/
theorem gaussian_scan_integer_log_value (e u b : ℕ) :
    (gaussianScanIntegerLog e u b).value = gaussianCountedIntegerLog e u b := by
  simp only [gaussianScanIntegerLog, gaussianScanNatSize, gaussianScanNatAdd,
    gaussian_scan_pow2_value, gaussianScanNatSub, gaussian_scan_log_loop_value,
    gaussianScanNatCast, gaussianScanIntSub, gaussian_scan_int_mul_value,
    gaussianScanIntNeg, gaussianScanIntAdd, gaussian_scan_nat_mul_value,
    gaussian_scan_int_div_value, gaussianCountedIntegerLog, gaussianLogTerms]
  rfl

private theorem scan_nat_product_bits (x y : ℕ) (a b : ℕ)
    (hx : x.size ≤ a) (hy : y.size ≤ b) : (x * y).size ≤ a + b := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) a b
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

private theorem scan_log_step_charge (A D n W : ℕ)
    (h : ∀ z ∈ gaussianLogIntegerWork A D (n + 1), z.size ≤ W) :
    (gaussianScanLogLoop A D (n + 1)).charge ≤
      (gaussianScanLogLoop A D n).charge + 8192 * (W + 8) ^ 2 := by
  let r := gaussianLogIntegerRun A D n
  let out := gaussianLogIntegerRun A D (n + 1)
  have hA : A.size ≤ W := h A (by simp [gaussianLogIntegerWork])
  have hD : D.size ≤ W := h D (by simp [gaussianLogIntegerWork])
  have hj : (n + 1).size ≤ W := h (n + 1) (by simp [gaussianLogIntegerWork])
  have hn : n.size ≤ W := (Nat.size_le_size (Nat.le_succ n)).trans hj
  have hp : r.power.size ≤ W := h _ (by simp [gaussianLogIntegerWork, r])
  have hf : r.factorial.size ≤ W := h _ (by simp [gaussianLogIntegerWork, r])
  have hd : r.denominator.size ≤ W := h _ (by simp [gaussianLogIntegerWork, r])
  have hs : r.numerator.size ≤ W := h _ (by simp [gaussianLogIntegerWork, r])
  have hpow : (r.power * A).size ≤ W := h _ (by simp [gaussianLogIntegerWork, r])
  have hfac : ((n + 1) * r.factorial).size ≤ W := h _ (by simp [gaussianLogIntegerWork, r])
  have hscale : ((n + 1) * D).size ≤ W := h _ (by simp [gaussianLogIntegerWork])
  have hden : ((n + 1) * D * r.denominator).size ≤ W := h _ (by simp [gaussianLogIntegerWork, r])
  have hterm : (r.factorial * (r.power * A)).size ≤ W := h _ (by simp [gaussianLogIntegerWork, r])
  have hscaled : ((n + 1) * D * r.numerator).size ≤ W := h _ (by simp [gaussianLogIntegerWork, r])
  have hnum : ((n + 1) * D * r.numerator + r.factorial * (r.power * A)).size ≤ W :=
    h _ (by simp [gaussianLogIntegerWork, r])
  have hmold : r.multiplications.size ≤ W + 3 := by
    rw [show r.multiplications = 6 * n from (scan_log_counters A D n).1]
    have hh := scan_nat_product_bits 6 n 3 W (by decide) hn
    omega
  have haold : r.additions.size ≤ W := by
    rw [show r.additions = n from (scan_log_counters A D n).2]
    exact hn
  have hmout : out.multiplications.size ≤ W + 3 := by
    rw [show out.multiplications = 6 * (n + 1) from (scan_log_counters A D (n + 1)).1]
    have hh := scan_nat_product_bits 6 (n + 1) 3 W (by decide) hj
    omega
  have haout : out.additions.size ≤ W := by
    rw [show out.additions = n + 1 from (scan_log_counters A D (n + 1)).2]
    exact hj
  have hcopy : gaussianScanLogStepCopy A D (n + 1) r out ≤ 128 * (W + 8) := by
    have hop : out.power.size ≤ W := by simpa only [out, gaussianLogIntegerRun] using hpow
    have hof : out.factorial.size ≤ W := by simpa only [out, gaussianLogIntegerRun] using hfac
    have hod : out.denominator.size ≤ W := by simpa only [out, gaussianLogIntegerRun] using hden
    have hos : out.numerator.size ≤ W := by simpa only [out, gaussianLogIntegerRun] using hnum
    dsimp only [gaussianScanLogStepCopy]
    omega
  have mulbound (x y : ℕ) (hx : x.size ≤ W) (hy : y.size ≤ W) :
      (gaussianScanNatMul x y).charge ≤ 512 * (W + 1) ^ 2 := by
    calc
      _ ≤ 128 * (x.size + y.size + 2) ^ 2 := gaussian_scan_nat_mul_charge x y
      _ ≤ 128 * (2 * W + 2) ^ 2 := by gcongr; omega
      _ = _ := by ring
  have addbound (x y : ℕ) (hx : x.size ≤ W + 3) (hy : y.size ≤ W + 3) :
      (gaussianScanNatAdd x y).charge ≤ 8 * (W + 4) := by
    dsimp only [gaussianScanNatAdd]
    omega
  have m1 := mulbound r.power A hp hA
  have m2 := mulbound (n + 1) r.factorial hj hf
  have m3 := mulbound (n + 1) D hj hD
  have m4 := mulbound ((n + 1) * D) r.denominator hscale hd
  have m5 := mulbound r.factorial (r.power * A) hf hpow
  have m6 := mulbound ((n + 1) * D) r.numerator hscale hs
  have a1 := addbound n 1 (by omega) (by norm_num)
  have a2 := addbound ((n + 1) * D * r.numerator) (r.factorial * (r.power * A))
    (by omega) (by omega)
  have a3 := addbound r.multiplications 6 hmold (by rw [show (6 : ℕ).size = 3 by decide]; omega)
  have a4 := addbound r.additions 1 (by omega) (by norm_num)
  have hsq : (W + 1) ^ 2 ≤ (W + 8) ^ 2 := by gcongr; omega
  have hlin : W + 8 ≤ (W + 8) ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ W + 8 by omega) (by decide : 1 ≤ 2)
  simp only [gaussianScanLogLoop, gaussian_scan_log_loop_value, gaussian_scan_nat_mul_value,
    gaussianScanNatAdd] at ⊢
  change (gaussianScanLogLoop A D n).charge +
    4 * (n.size + (1 : ℕ).size + 2) + (gaussianScanNatMul r.power A).charge +
    (gaussianScanNatMul (n + 1) r.factorial).charge + (gaussianScanNatMul (n + 1) D).charge +
    (gaussianScanNatMul ((n + 1) * D) r.denominator).charge +
    (gaussianScanNatMul r.factorial (r.power * A)).charge +
    (gaussianScanNatMul ((n + 1) * D) r.numerator).charge +
    4 * (((n + 1) * D * r.numerator).size + (r.factorial * (r.power * A)).size + 2) +
    4 * (r.multiplications.size + (6 : ℕ).size + 2) + 4 * (r.additions.size + (1 : ℕ).size + 2) +
    gaussianScanLogStepCopy A D (n + 1) r out ≤ _
  dsimp only [gaussianScanNatAdd] at a1 a2 a3 a4
  nlinarith only [m1, m2, m3, m4, m5, m6, a1, a2, a3, a4, hcopy, hsq, hlin]

/-- G191: the actual loop fees include all production counters and copies. -/
theorem gaussian_scan_log_loop_charge (A D n W : ℕ)
    (h : ∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork A D i, z.size ≤ W) :
    (gaussianScanLogLoop A D n).charge ≤ 8192 * (n + 1) * (W + 8) ^ 2 := by
  induction n with
  | zero =>
    have hA : A.size ≤ W := h 0 (by omega) A (by simp [gaussianLogIntegerWork])
    have hD : D.size ≤ W := h 0 (by omega) D (by simp [gaussianLogIntegerWork])
    have hlin : W + 8 ≤ (W + 8) ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ W + 8 by omega) (by decide : 1 ≤ 2)
    simp only [gaussianScanLogLoop, Nat.zero_add, mul_one]
    nlinarith only [hA, hD, hlin]
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hs := scan_log_step_charge A D n W (h (n + 1) (by omega))
    nlinarith only [hh, hs]

/-- Proof-only decomposition of the actual initializer fees. -/
private def scan_log_header_charge (e u b : ℕ) : ℕ :=
  let m := u.size
  let h := (m + e + 1).size
  (gaussianScanNatSize u).charge + (gaussianScanNatAdd m e).charge +
    (gaussianScanNatAdd (m + e) 1).charge + (gaussianScanNatSize (m + e + 1)).charge +
    (gaussianScanNatAdd b 2).charge + (gaussianScanNatAdd (b + 2) h).charge +
    (gaussianScanNatAdd (b + 2 + h) 2).charge + (gaussianScanNatPow2 m).charge +
    (gaussianScanNatSub (2 ^ m) u).charge + (gaussianScanNatCast m).charge +
    (gaussianScanNatCast e).charge

/-- Proof-only decomposition after value erasure; it describes the fees of
the same calls, rather than a second production execution. -/
private def scan_log_final_charge (e u b : ℕ) : ℕ :=
  let n := gaussianLogTerms e u (b + 2)
  let a := gaussianLogIntegerRun (2 ^ u.size - u) (2 ^ u.size) n
  let c := gaussianLogIntegerRun 1 2 n
  let w := (u.size : ℤ) - e
  let ac := (a.numerator : ℤ) * c.denominator
  let wc := w * c.numerator
  let wca := wc * a.denominator
  let numerator := -ac + wca
  let den := a.denominator * c.denominator
  let scale := (2 : ℕ) ^ b
  let quotient := ((scale : ℤ) * numerator) / (den : ℤ)
  let muls := a.multiplications + c.multiplications + 5
  let adds := a.additions + c.additions + 2
  (gaussianScanIntSub (u.size : ℤ) e).charge +
    (gaussianScanNatCast a.numerator).charge + (gaussianScanNatCast a.denominator).charge +
    (gaussianScanNatCast c.numerator).charge + (gaussianScanNatCast c.denominator).charge +
    (gaussianScanIntMul a.numerator c.denominator).charge +
    (gaussianScanIntMul w c.numerator).charge + (gaussianScanIntMul wc a.denominator).charge +
    (gaussianScanIntNeg ac).charge + (gaussianScanIntAdd (-ac) wca).charge +
    (gaussianScanNatMul a.denominator c.denominator).charge + (gaussianScanNatPow2 b).charge +
    (gaussianScanNatCast scale).charge + (gaussianScanIntMul scale numerator).charge +
    (gaussianScanIntDiv ((scale : ℤ) * numerator) den).charge +
    (gaussianScanNatAdd a.multiplications c.multiplications).charge +
    (gaussianScanNatAdd (a.multiplications + c.multiplications) 5).charge +
    (gaussianScanNatAdd a.additions c.additions).charge +
    (gaussianScanNatAdd (a.additions + c.additions) 2).charge +
    8 * (e.size + u.size + b.size + n.size + quotient.natAbs.size + muls.size + adds.size + 8)

private theorem scan_log_charge_decomposition (e u b : ℕ) :
    let n := gaussianLogTerms e u (b + 2)
    (gaussianScanIntegerLog e u b).charge =
      (gaussianScanLogLoop (2 ^ u.size - u) (2 ^ u.size) n).charge +
      (gaussianScanLogLoop 1 2 n).charge +
      scan_log_header_charge e u b + scan_log_final_charge e u b := by
  simp only [gaussianScanIntegerLog, gaussianScanNatSize, gaussianScanNatAdd,
    gaussian_scan_pow2_value, gaussianScanNatSub, gaussian_scan_log_loop_value,
    gaussianScanNatCast, gaussianScanIntSub, gaussian_scan_int_mul_value,
    gaussianScanIntNeg, gaussianScanIntAdd, gaussian_scan_nat_mul_value,
    gaussian_scan_int_div_value, scan_log_header_charge, scan_log_final_charge,
    gaussianLogTerms]
  ring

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

private theorem scan_log_header_bound (e u b W : ℕ) (hw : GaussianLogWorkBounded e u b W) :
    scan_log_header_charge e u b ≤ 512 * (W + 16) ^ 2 := by
  let m := u.size
  let n := gaussianLogTerms e u (b + 2)
  have hD : (2 ^ m).size ≤ W := hw.1 0 (by omega) _ (by simp [gaussianLogIntegerWork, m])
  have hU : u.size ≤ W := by
    have h := hw.2.2 (u : ℤ) (by simp [gaussianIntegerLogWork])
    simpa only [Int.natAbs_natCast] using h
  have hM : m.size ≤ W := by
    have h := hw.2.2 (m : ℤ) (by simp [gaussianIntegerLogWork, m])
    simpa only [Int.natAbs_natCast] using h
  have hE : e.size ≤ W := by
    have h := hw.2.2 (e : ℤ) (by simp [gaussianIntegerLogWork])
    simpa only [Int.natAbs_natCast] using h
  have hpow : ((2 : ℤ) ^ b).natAbs.size ≤ W := hw.2.2 _ (by simp [gaussianIntegerLogWork])
  have hbval : b + 1 ≤ W := by
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = (2 : ℕ) by decide,
      Nat.size_pow, show (2 : ℕ).size = 2 by decide,
      Nat.reduceSub, one_mul] using hpow
  have hmval : m + 1 ≤ W := by
    simpa only [Nat.size_pow, show (2 : ℕ).size = 2 by decide, Nat.reduceSub, one_mul] using hD
  have hB : b.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega : b ≤ W)
  have hme : (m + e).size ≤ W + 1 := by
    have h := scan_nat_sum_bits m e W W hM hE
    simpa only [max_self] using h
  have hme1 : (m + e + 1).size ≤ W + 2 := by
    have h := scan_nat_sum_bits (m + e) 1 (W + 1) 1 hme (by decide)
    omega
  have hs : (b + 2).size ≤ W + 3 := by
    have h := scan_nat_sum_bits b 2 W 2 hB (by decide)
    omega
  have hh : ((m + e + 1).size).size ≤ W + 2 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans hme1
  have hnpos : 0 < n := by dsimp [n, gaussianLogTerms]; omega
  have hn : n.size ≤ W := scan_log_work_index _ _ n W hnpos hw.1
  have hnh : (b + 2 + (m + e + 1).size).size ≤ W :=
    (Nat.size_le_size (show b + 2 + (m + e + 1).size ≤ n by dsimp [n, gaussianLogTerms, m]; omega)).trans hn
  have hlin : W + 16 ≤ (W + 16) ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ W + 16 by omega) (by decide : 1 ≤ 2)
  dsimp only [scan_log_header_charge, gaussianScanNatSize, gaussianScanNatAdd,
    gaussianScanNatPow2, gaussianScanNatSub, gaussianScanNatCast]
  change u.size + 1 + 4 * (m.size + e.size + 2) + 4 * ((m + e).size + (1 : ℕ).size + 2) +
    ((m + e + 1).size + 1) + 4 * (b.size + (2 : ℕ).size + 2) +
    4 * ((b + 2).size + ((m + e + 1).size).size + 2) +
    4 * ((b + 2 + (m + e + 1).size).size + (2 : ℕ).size + 2) +
    (m + m.size + 3) + 4 * ((2 ^ m).size + u.size + 2) + (m.size + 1) + (e.size + 1) ≤ _
  norm_num only [show (1 : ℕ).size = 1 by decide, show (2 : ℕ).size = 2 by decide]
  nlinarith only [hU, hM, hE, hbval, hmval, hB, hme, hme1, hs, hh, hnh, hD, hlin]

private theorem scan_log_imul_fee (W : ℕ) (x y : ℤ) (hx : x.natAbs.size ≤ W) (hy : y.natAbs.size ≤ W) :
    (gaussianScanIntMul x y).charge ≤ 512 * (W + 1) ^ 2 := by
  calc
    _ ≤ 128 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 := gaussian_scan_int_mul_charge x y
    _ ≤ 128 * (2 * W + 2) ^ 2 := by gcongr; omega
    _ = _ := by ring
private theorem scan_log_nmul_fee (W : ℕ) (x y : ℕ) (hx : x.size ≤ W) (hy : y.size ≤ W) :
    (gaussianScanNatMul x y).charge ≤ 512 * (W + 1) ^ 2 := by
  calc
    _ ≤ 128 * (x.size + y.size + 2) ^ 2 := gaussian_scan_nat_mul_charge x y
    _ ≤ 128 * (2 * W + 2) ^ 2 := by gcongr; omega
    _ = _ := by ring
private theorem scan_log_div_fee (W : ℕ) (x : ℤ) (D : ℕ) (hx : x.natAbs.size ≤ W) (hD : D.size ≤ W) :
    (gaussianScanIntDiv x D).charge ≤ 512 * (W + 1) ^ 2 := by
  calc
    _ ≤ 128 * (x.natAbs.size + D.size + 2) ^ 2 := gaussian_scan_int_div_charge x D
    _ ≤ 128 * (2 * W + 2) ^ 2 := by gcongr; omega
    _ = _ := by ring

private theorem scan_log_final_bound (e u b W : ℕ) (hw : GaussianLogWorkBounded e u b W) :
    scan_log_final_charge e u b ≤ 65536 * (W + 16) ^ 2 := by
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
  have m1 := scan_log_imul_fee W a.numerator c.denominator (by simpa only [Int.natAbs_natCast] using han)
    (by simpa only [Int.natAbs_natCast] using hcd)
  have m2 := scan_log_imul_fee W w c.numerator hwbits (by simpa only [Int.natAbs_natCast] using hcn)
  have m3 := scan_log_imul_fee W wc a.denominator hwc (by simpa only [Int.natAbs_natCast] using had)
  have m4 := scan_log_nmul_fee W a.denominator c.denominator had hcd
  have m5 := scan_log_imul_fee W scale num (by simpa only [Int.natAbs_natCast] using hscale) hnum
  have dv := scan_log_div_fee W ((scale : ℤ) * num) den hscaled hden
  have hsq : (W + 1) ^ 2 ≤ (W + 16) ^ 2 := by gcongr; omega
  have hlin : W + 16 ≤ (W + 16) ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ W + 16 by omega) (by decide : 1 ≤ 2)
  dsimp only [scan_log_final_charge]
  change (gaussianScanIntSub (u.size : ℤ) e).charge +
    (gaussianScanNatCast a.numerator).charge + (gaussianScanNatCast a.denominator).charge +
    (gaussianScanNatCast c.numerator).charge + (gaussianScanNatCast c.denominator).charge +
    (gaussianScanIntMul a.numerator c.denominator).charge +
    (gaussianScanIntMul w c.numerator).charge + (gaussianScanIntMul wc a.denominator).charge +
    (gaussianScanIntNeg ac).charge + (gaussianScanIntAdd (-ac) wca).charge +
    (gaussianScanNatMul a.denominator c.denominator).charge + (gaussianScanNatPow2 b).charge +
    (gaussianScanNatCast scale).charge + (gaussianScanIntMul scale num).charge +
    (gaussianScanIntDiv ((scale : ℤ) * num) den).charge +
    (gaussianScanNatAdd a.multiplications c.multiplications).charge +
    (gaussianScanNatAdd (a.multiplications + c.multiplications) 5).charge +
    (gaussianScanNatAdd a.additions c.additions).charge +
    (gaussianScanNatAdd (a.additions + c.additions) 2).charge +
    8 * (e.size + u.size + b.size + n.size + quotient.natAbs.size +
      (a.multiplications + c.multiplications + 5).size + (a.additions + c.additions + 2).size + 8) ≤ _
  dsimp only [gaussianScanIntSub, gaussianScanNatCast, gaussianScanIntNeg, gaussianScanIntAdd,
    gaussianScanNatPow2, gaussianScanNatAdd]
  simp only [Int.natAbs_natCast, Int.natAbs_neg]
  norm_num only [show (5 : ℕ).size = 3 by decide, show (2 : ℕ).size = 2 by decide]
  nlinarith only [m1, m2, m3, m4, m5, dv, hm, he, hu, han, had, hcn, hcd, hac, hwca,
    hbval, hb, hn, hma, hmc, haa, hca, hms, has, hmout, haout, hquot, hscale, hsq, hlin]

/-- G192: complete same-record erasure and log scan certificate. -/
theorem gaussian_scan_integer_log_certificate (e u b : ℕ) :
    let r := gaussianScanIntegerLog e u b
    r.value = gaussianCountedIntegerLog e u b ∧
    (∀ W : ℕ, GaussianLogWorkBounded e u b W →
      r.charge ≤ 131072 * (gaussianLogTerms e u (b + 2) + 1) * (W + 16) ^ 2) := by
  refine ⟨gaussian_scan_integer_log_value e u b, ?_⟩
  intro W hw
  let n := gaussianLogTerms e u (b + 2)
  have ha := gaussian_scan_log_loop_charge (2 ^ u.size - u) (2 ^ u.size) n W hw.1
  have hc := gaussian_scan_log_loop_charge 1 2 n W hw.2.1
  have hh := scan_log_header_bound e u b W hw
  have hf := scan_log_final_bound e u b W hw
  have hmono : (W + 8) ^ 2 ≤ (W + 16) ^ 2 := by gcongr; omega
  have hloop (x : ℕ) (hx : x ≤ 8192 * (n + 1) * (W + 8) ^ 2) :
      x ≤ 8192 * (n + 1) * (W + 16) ^ 2 := hx.trans (Nat.mul_le_mul_left _ hmono)
  have hha := hloop _ ha
  have hhc := hloop _ hc
  have hn : (W + 16) ^ 2 ≤ (n + 1) * (W + 16) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  rw [scan_log_charge_decomposition]
  change _ ≤ 131072 * (n + 1) * (W + 16) ^ 2
  nlinarith only [hha, hhc, hh, hf, hn]

/-- The actual input and returned words are among the bounded log data. -/
private theorem scan_log_input_output_bits (e u b W : ℕ)
    (hw : GaussianLogWorkBounded e u b W) :
    u.size ≤ W ∧ GaussianScalarBits (gaussianScanIntegerLog e u b).value.value W := by
  have hd := hw.2.2
  simp only [gaussianIntegerLogWork, List.forall_mem_cons] at hd
  rcases hd with ⟨_, _, hu, _, _, _, _, _, _, _, _, _, _, _, _, _, hq⟩
  refine ⟨by simpa only [Int.natAbs_natCast] using hu, ?_⟩
  rw [gaussian_scan_integer_log_value]
  exact ⟨hq.1, by simp [gaussianCountedIntegerLog]⟩

private theorem scan_log_cell_allowance (fee i e b u re im W Q : ℕ)
    (hf : fee ≤ 131072 * Q) (hi : i ≤ W) (he : e ≤ W) (hb : b ≤ W)
    (hu : u ≤ W) (hr : re ≤ W) (hm : im ≤ W) (hQ : W + 16 ≤ Q) :
    fee + 8 * (i + e + b + u + re + im + 8) ≤ 262144 * Q := by
  omega

/-- A general explicit-array envelope. The scalar calls are not repeated;
this proof only reads their values and fees through erasure. Empty arrays
are included, and the header is charged independently of their elements. -/
theorem gaussian_scan_log_array_charge (e b m T W : ℕ) (us : Vector ℕ m)
    (he : e.size ≤ W) (hb : b.size ≤ W) (hm : m.size ≤ W)
    (hw : ∀ j : Fin m, gaussianLogTerms e us[j.val] (b + 2) ≤ T ∧
      GaussianLogWorkBounded e us[j.val] b W) :
    (gaussianScanLogArray e b us).charge ≤
      262144 * (m + 1) * (T + 1) * (W + 16) ^ 2 := by
  let runs := us.map (fun u => gaussianScanIntegerLog e u b)
  let Q := (T + 1) * (W + 16) ^ 2
  have hQ : W + 16 ≤ Q := by
    have hsq : W + 16 ≤ (W + 16) ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀
        (show 1 ≤ W + 16 by omega) (by decide : 1 ≤ 2)
    exact hsq.trans (Nat.le_mul_of_pos_left _ (by omega))
  have point (j : Fin m) :
      runs[j.val].charge + 8 * (j.val.size + e.size + b.size + us[j.val].size +
        runs[j.val].value.value.1.natAbs.size + runs[j.val].value.value.2.natAbs.size + 8) ≤
        262144 * Q := by
    have hj : j.val.size ≤ W :=
      (Nat.size_le_size (Nat.le_of_lt j.isLt)).trans hm
    have hbits := scan_log_input_output_bits e us[j.val] b W (hw j).2
    have hf := (gaussian_scan_integer_log_certificate e us[j.val] b).2 W (hw j).2
    have hfee : runs[j.val].charge ≤ 131072 * Q := by
      simp only [runs, Vector.getElem_map]
      calc
        _ ≤ 131072 * (gaussianLogTerms e us[j.val] (b + 2) + 1) * (W + 16) ^ 2 := hf
        _ ≤ 131072 * (T + 1) * (W + 16) ^ 2 := by gcongr; exact (hw j).1
        _ = _ := by dsimp only [Q]; ring
    have hbits' : us[j.val].size ≤ W ∧ GaussianScalarBits runs[j.val].value.value W := by
      simpa only [runs, Vector.getElem_map] using hbits
    exact scan_log_cell_allowance _ _ _ _ _ _ _ W Q hfee hj he hb
      hbits'.1 hbits'.2.1 hbits'.2.2 hQ
  have hsum : (∑ j : Fin m, (runs[j.val].charge +
      8 * (j.val.size + e.size + b.size + us[j.val].size +
        runs[j.val].value.value.1.natAbs.size + runs[j.val].value.value.2.natAbs.size + 8))) ≤
      m * (262144 * Q) := by
    calc
      _ ≤ ∑ _j : Fin m, 262144 * Q := Finset.sum_le_sum (fun j _ => point j)
      _ = _ := by simp
  have hhead : e.size + b.size + m.size + 8 ≤ 262144 * Q := by
    omega
  change e.size + b.size + m.size + 8 + _ ≤ _
  calc
    _ ≤ 262144 * Q + m * (262144 * Q) := Nat.add_le_add hhead hsum
    _ = _ := by dsimp only [Q]; ring

/-- G193: the original valid input supplies every local word premise for
this actual log-array execution on its first-FFT defects. This is precisely
the log/array scope, not the surrounding nonlinear stages or full pipeline. -/
theorem gaussian_optimized_log_array_certificate (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let A := k + s + v + 16
    let q := generalFloorOptimizedResourceRun d k s v input
    let us := q.first.values.map (fun z => (gaussianIntegerDefect P.first s z).toNat)
    let r := gaussianScanLogArray (2 * P.first + s) P.log us
    r.values = q.logs.map (fun z => z.value) ∧
      r.charge ≤ 4951760157141521099596496896 * (2 ^ k) * A ^ 5 := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let q := generalFloorOptimizedResourceRun d k s v input
  let us := q.first.values.map (fun z => (gaussianIntegerDefect P.first s z).toNat)
  let W := 65536 * (128 * A) ^ 2
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have hAW : 128 * A ≤ W := by
    calc
      _ ≤ (128 * A) ^ 2 := by
        simpa only [pow_one] using pow_le_pow_right₀
          (show 1 ≤ 128 * A by omega) (by decide : 1 ≤ 2)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at henv
  have he : (2 * P.first + s).size ≤ W := by
    have hs : s ≤ A := by dsimp only [A]; omega
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((by omega : 2 * P.first + s ≤ 128 * A).trans hAW)
  have hb : P.log.size ≤ W :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((by omega : P.log ≤ 128 * A).trans hAW)
  have hm : (2 ^ k).size ≤ W := by
    have hk : k + 1 ≤ A := by dsimp only [A]; omega
    have hz : (2 ^ k).size = k + 1 := by
      simp only [Nat.size_pow]
    rw [hz]
    omega
  have hlog (j : Fin (2 ^ k)) :
      q.logs[j.val] = gaussianCountedIntegerLog (2 * P.first + s) us[j.val] P.log := by
    dsimp only [q, generalFloorOptimizedResourceRun, us]
    simp only [Vector.getElem_map]
    rfl
  have hwork (j : Fin (2 ^ k)) :
      gaussianLogTerms (2 * P.first + s) us[j.val] (P.log + 2) ≤ 512 * A ∧
        GaussianLogWorkBounded (2 * P.first + s) us[j.val] P.log W := by
    have h := gaussian_optimized_log_work d k s v input hfit hP j
    have ht := h.2.2.1
    change q.logs[j.val].terms ≤ 512 * A at ht
    rw [hlog j] at ht
    refine ⟨ht, ?_⟩
    simpa only [us, Vector.getElem_map] using h.2.2.2
  change (gaussianScanLogArray (2 * P.first + s) P.log us).values =
      q.logs.map (fun z => z.value) ∧ _
  constructor
  · apply Vector.ext
    intro i hi
    simp only [gaussianScanLogArray, Vector.getElem_map, gaussian_scan_integer_log_value]
    exact congrArg GaussianCountedLogResult.value (hlog ⟨i, hi⟩).symm
  · have hf := gaussian_scan_log_array_charge (2 * P.first + s) P.log (2 ^ k) (512 * A) W us he hb hm hwork
    have hN : 0 < (2 : ℕ) ^ k := by positivity
    have hn : 2 ^ k + 1 ≤ 2 * 2 ^ k := by omega
    have ht : 512 * A + 1 ≤ 1024 * A := by omega
    have hW : W + 16 ≤ 2147483648 * A ^ 2 := by
      dsimp only [W]
      nlinarith only [hA, sq_nonneg A]
    calc
      _ ≤ 262144 * (2 ^ k + 1) * (512 * A + 1) * (W + 16) ^ 2 := hf
      _ ≤ 262144 * (2 * 2 ^ k) * (1024 * A) * (2147483648 * A ^ 2) ^ 2 := by gcongr
      _ = 2475880078570760549798248448 * (2 ^ k) * A ^ 5 := by ring
      _ ≤ _ := by gcongr; norm_num

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
