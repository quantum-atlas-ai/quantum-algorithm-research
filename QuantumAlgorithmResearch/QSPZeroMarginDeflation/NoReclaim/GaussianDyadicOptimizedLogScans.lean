import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedLogScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedResources
set_option backward.isDefEq.respectTransparency false
/-! The unified log interpretation preserves the full old state and pays
its loop, initialization, finalization and array scans. Original-input
validity supplies the word bounds. Integrating this log array into the
surrounding driver and charging the remaining kernels are separate. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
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

private theorem scan_int_mul_word_charge (W : ℕ) (x y : ℤ)
    (hx : x.natAbs.size ≤ W) (hy : y.natAbs.size ≤ W) :
    (gaussianScanIntMul x y).charge ≤ 512 * (W + 1) ^ 2 := by
  calc
    _ ≤ 128 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 := gaussian_scan_int_mul_charge x y
    _ ≤ 128 * (2 * W + 2) ^ 2 := by gcongr; omega
    _ = _ := by ring

private theorem scan_nat_mul_word_charge (W x y : ℕ) (hx : x.size ≤ W) (hy : y.size ≤ W) :
    (gaussianScanNatMul x y).charge ≤ 512 * (W + 1) ^ 2 := by
  calc
    _ ≤ 128 * (x.size + y.size + 2) ^ 2 := gaussian_scan_nat_mul_charge x y
    _ ≤ 128 * (2 * W + 2) ^ 2 := by gcongr; omega
    _ = _ := by ring

private theorem scan_int_div_word_charge (W : ℕ) (x : ℤ) (D : ℕ)
    (hx : x.natAbs.size ≤ W) (hD : D.size ≤ W) :
    (gaussianScanIntDiv x D).charge ≤ 512 * (W + 1) ^ 2 := by
  calc
    _ ≤ 128 * (x.natAbs.size + D.size + 2) ^ 2 := gaussian_scan_int_div_charge x D
    _ ≤ 128 * (2 * W + 2) ^ 2 := by gcongr; omega
    _ = _ := by ring

private theorem scan_log_final_bound (e u b W : ℕ) (hw : GaussianLogWorkBounded e u b W) :
    scan_log_final_charge e u b ≤ 16384 * (W + 16) ^ 2 := by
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
  have data := hw.2.2
  simp only [gaussianIntegerLogWork, List.forall_mem_cons] at data
  obtain ⟨hm, he, hu, hwbits, han, had, hcn, hcd, hac, hwc, hwca, _hneg,
    hnum, hden, hscale, hscaled, hquot, _⟩ := data
  simp only [Int.natAbs_natCast] at hm he hu han had hcn hcd
  change a.numerator.size ≤ W at han
  change a.denominator.size ≤ W at had
  change c.numerator.size ≤ W at hcn
  change c.denominator.size ≤ W at hcd
  clear _hneg
  change w.natAbs.size ≤ W at hwbits
  change ac.natAbs.size ≤ W at hac
  change wc.natAbs.size ≤ W at hwc
  change wca.natAbs.size ≤ W at hwca
  change numerator.natAbs.size ≤ W at hnum
  change ((a.denominator : ℤ) * c.denominator).natAbs.size ≤ W at hden
  have hden : den.size ≤ W := by
    simpa only [den, ← Nat.cast_mul, Int.natAbs_natCast] using hden
  have hscale : scale.size ≤ W := by
    simpa only [scale, Int.natAbs_pow, show (2 : ℤ).natAbs = (2 : ℕ) by decide] using hscale
  have hscaled : ((scale : ℤ) * numerator).natAbs.size ≤ W := by
    simpa only [scale, Nat.cast_pow, Nat.cast_ofNat] using hscaled
  have hquot : quotient.natAbs.size ≤ W := by
    simpa only [quotient, scale, den, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] using hquot
  have hbval : b + 1 ≤ W := by
    simpa only [scale, Nat.size_pow, show (2 : ℕ).size = 2 by decide,
      Nat.reduceSub, one_mul] using hscale
  have hb : b.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega : b ≤ W)
  have hn : n.size ≤ W := scan_log_work_index _ _ n W (by dsimp [n, gaussianLogTerms]; omega) hw.1
  have ham : a.multiplications.size ≤ W + 3 := by
    rw [show a.multiplications = 6 * n from (scan_log_counters _ _ n).1]
    have h := scan_nat_product_bits 6 n 3 W (by decide) hn
    omega
  have hcm : c.multiplications.size ≤ W + 3 := by
    rw [show c.multiplications = 6 * n from (scan_log_counters _ _ n).1]
    have h := scan_nat_product_bits 6 n 3 W (by decide) hn
    omega
  have haa : a.additions.size ≤ W := by
    rw [show a.additions = n from (scan_log_counters _ _ n).2]; exact hn
  have hca : c.additions.size ≤ W := by
    rw [show c.additions = n from (scan_log_counters _ _ n).2]; exact hn
  have hmadd : (a.multiplications + c.multiplications).size ≤ W + 4 := by
    simpa only [max_self] using scan_nat_sum_bits _ _ _ _ ham hcm
  have hmout : (a.multiplications + c.multiplications + 5).size ≤ W + 5 := by
    have h := scan_nat_sum_bits _ 5 (W + 4) 3 hmadd (by decide)
    omega
  have haadd : (a.additions + c.additions).size ≤ W + 1 := by
    simpa only [max_self] using scan_nat_sum_bits _ _ _ _ haa hca
  have haout : (a.additions + c.additions + 2).size ≤ W + 3 := by
    have h := scan_nat_sum_bits _ 2 (W + 1) 2 haadd (by decide)
    omega
  have m1 := scan_int_mul_word_charge W a.numerator c.denominator
    (by simpa only [Int.natAbs_natCast] using han) (by simpa only [Int.natAbs_natCast] using hcd)
  have m2 := scan_int_mul_word_charge W w c.numerator hwbits (by simpa only [Int.natAbs_natCast] using hcn)
  have m3 := scan_int_mul_word_charge W wc a.denominator hwc (by simpa only [Int.natAbs_natCast] using had)
  have m4 := scan_int_mul_word_charge W scale numerator (by simpa only [Int.natAbs_natCast] using hscale) hnum
  have m5 := scan_nat_mul_word_charge W a.denominator c.denominator had hcd
  have dv := scan_int_div_word_charge W ((scale : ℤ) * numerator) den hscaled hden
  have hsq : (W + 1) ^ 2 ≤ (W + 16) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hlin : W + 16 ≤ (W + 16) ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ W + 16 by omega) (by decide : 1 ≤ 2)
  change 4 * (u.size.size + e.size + 2) + (a.numerator.size + 1) +
    (a.denominator.size + 1) + (c.numerator.size + 1) + (c.denominator.size + 1) +
    (gaussianScanIntMul a.numerator c.denominator).charge +
    (gaussianScanIntMul w c.numerator).charge + (gaussianScanIntMul wc a.denominator).charge +
    2 * (ac.natAbs.size + 1) + 4 * ((-ac).natAbs.size + wca.natAbs.size + 2) +
    (gaussianScanNatMul a.denominator c.denominator).charge + (b + b.size + 3) + (scale.size + 1) +
    (gaussianScanIntMul scale numerator).charge + (gaussianScanIntDiv ((scale : ℤ) * numerator) den).charge +
    4 * (a.multiplications.size + c.multiplications.size + 2) +
    4 * ((a.multiplications + c.multiplications).size + (5 : ℕ).size + 2) +
    4 * (a.additions.size + c.additions.size + 2) +
    4 * ((a.additions + c.additions).size + (2 : ℕ).size + 2) +
    8 * (e.size + u.size + b.size + n.size + quotient.natAbs.size +
      (a.multiplications + c.multiplications + 5).size + (a.additions + c.additions + 2).size + 8) ≤ _
  simp only [Int.natAbs_neg, show (5 : ℕ).size = 3 by decide, show (2 : ℕ).size = 2 by decide]
  omega

/-- G192: the same complete log record, with every declared scalar scan paid. -/
theorem gaussian_scan_integer_log_certificate (e u b : ℕ) :
    let r := gaussianScanIntegerLog e u b
    r.value = gaussianCountedIntegerLog e u b ∧
    (∀ W : ℕ, GaussianLogWorkBounded e u b W →
      r.charge ≤ 131072 * (gaussianLogTerms e u (b + 2) + 1) * (W + 16) ^ 2) := by
  refine ⟨gaussian_scan_integer_log_value e u b, ?_⟩
  intro W hw
  let n := gaussianLogTerms e u (b + 2)
  have h1 := gaussian_scan_log_loop_charge (2 ^ u.size - u) (2 ^ u.size) n W hw.1
  have h2 := gaussian_scan_log_loop_charge 1 2 n W hw.2.1
  have hh := scan_log_header_bound e u b W hw
  have hf := scan_log_final_bound e u b W hw
  have hsq : (W + 8) ^ 2 ≤ (W + 16) ^ 2 := by gcongr; omega
  have hp := Nat.mul_le_mul_left (8192 * (n + 1)) hsq
  have hbase : (W + 16) ^ 2 ≤ (n + 1) * (W + 16) ^ 2 := by
    exact Nat.le_mul_of_pos_left _ (by omega)
  rw [scan_log_charge_decomposition]
  change _ ≤ 131072 * (n + 1) * (W + 16) ^ 2
  nlinarith only [h1, h2, hh, hf, hp, hbase]

/-- Array erasure preserves the scalar logs in their original order. -/
theorem gaussian_scan_log_array_value (e b : ℕ) {m : ℕ} (us : Vector ℕ m) :
    (gaussianScanLogArray e b us).values =
      us.map (fun u => (gaussianCountedIntegerLog e u b).value) := by
  ext j hj <;>
    simp only [gaussianScanLogArray, Vector.getElem_map, gaussian_scan_integer_log_value]

private theorem scan_log_output_bits (e u b W : ℕ) (hw : GaussianLogWorkBounded e u b W) :
    (gaussianScanIntegerLog e u b).value.value.1.natAbs.size ≤ W ∧
    (gaussianScanIntegerLog e u b).value.value.2 = 0 := by
  rw [gaussian_scan_integer_log_value]
  exact ⟨hw.2.2 _ (by simp [gaussianIntegerLogWork, gaussianCountedIntegerLog]), rfl⟩

/-- G193: the actual first-FFT defects supply all log and array word premises.
This is a log-array certificate, not a replacement of the surrounding driver. -/
theorem gaussian_scan_log_array_certificate (d k s v : ℕ) (input : GaussianDyadicInput d)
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
  let e := 2 * P.first + s
  let W := 65536 * (128 * A) ^ 2
  change (gaussianScanLogArray e P.log us).values = q.logs.map (fun z => z.value) ∧ _
  constructor
  · rw [gaussian_scan_log_array_value]
    ext j hj <;>
      simp only [us, q, generalFloorOptimizedResourceRun, Vector.getElem_map, e, P]
  · have hA : 16 ≤ A := by dsimp [A]; omega
    have hN : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have henv := gaussian_optimized_precision_envelope k s v
    change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at henv
    have he : e ≤ 65 * A := by dsimp only [e, A] at henv ⊢; omega
    have heSize : e.size ≤ 65 * A := (Nat.size_le.mpr Nat.lt_two_pow_self).trans he
    have hbSize : P.log.size ≤ 32 * A := (Nat.size_le.mpr Nat.lt_two_pow_self).trans henv.2.1
    have hk : k + 1 ≤ A := by dsimp [A]; omega
    have hA2 : A ≤ A ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ A by omega) (by decide : 1 ≤ 2)
    have hA5 : A ^ 2 ≤ A ^ 5 := pow_le_pow_right₀ (by omega : 1 ≤ A) (by decide : 2 ≤ 5)
    have hA5pos : 1 ≤ A ^ 5 := one_le_pow₀ (by omega : 1 ≤ A)
    have hW : W + 16 ≤ 2147483648 * A ^ 2 := by
      dsimp only [W]
      nlinarith only [hA, hA2]
    have hitem (j : Fin (2 ^ k)) :
        (gaussianScanIntegerLog e us[j.val] P.log).charge +
          8 * (j.val.size + e.size + P.log.size + us[j.val].size +
            (gaussianScanIntegerLog e us[j.val] P.log).value.value.1.natAbs.size +
            (gaussianScanIntegerLog e us[j.val] P.log).value.value.2.natAbs.size + 8) ≤
          1237940039285380274899124224 * A ^ 5 := by
      have hd : 0 < us[j.val] ∧ us[j.val].size ≤ 128 * A ∧
          q.logs[j.val].terms ≤ 512 * A ∧ GaussianLogWorkBounded e us[j.val] P.log W := by
        simpa only [us, Vector.getElem_map] using gaussian_optimized_log_work d k s v input hfit hP j
      have hterms : q.logs[j.val].terms = gaussianLogTerms e us[j.val] (P.log + 2) := by
        simp only [q, generalFloorOptimizedResourceRun, us, Vector.getElem_map, gaussianCountedIntegerLog, e, P]
      have hn : gaussianLogTerms e us[j.val] (P.log + 2) + 1 ≤ 1024 * A := by
        rw [← hterms]
        omega
      have hfee : (gaussianScanIntegerLog e us[j.val] P.log).charge ≤
          618970019642690137449562112 * A ^ 5 := by
        calc
          _ ≤ 131072 * (gaussianLogTerms e us[j.val] (P.log + 2) + 1) * (W + 16) ^ 2 :=
            (gaussian_scan_integer_log_certificate e us[j.val] P.log).2 W hd.2.2.2
          _ ≤ 131072 * (1024 * A) * (2147483648 * A ^ 2) ^ 2 := by gcongr
          _ = _ := by ring
      have hout := scan_log_output_bits e us[j.val] P.log W hd.2.2.2
      have hj : j.val.size ≤ k := Nat.size_le.mpr j.isLt
      have hcopy : 8 * (j.val.size + e.size + P.log.size + us[j.val].size +
          (gaussianScanIntegerLog e us[j.val] P.log).value.value.1.natAbs.size +
          (gaussianScanIntegerLog e us[j.val] P.log).value.value.2.natAbs.size + 8) ≤
          17179869184 * A ^ 2 := by
        rw [hout.2]
        simp only [Int.natAbs_zero, Nat.size_zero, Nat.add_zero]
        dsimp only [W] at hout
        nlinarith only [hj, hk, heSize, hbSize, hd.2.1, hout.1, hA, hA2]
      nlinarith only [hfee, hcopy, hA5]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hitem j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hNsize : (2 ^ k).size = k + 1 := by simp only [Nat.size_pow]
    have hheader : e.size + P.log.size + (2 ^ k).size + 8 ≤ 128 * A := by
      rw [hNsize]
      omega
    have hgrid : A ^ 5 ≤ (2 ^ k) * A ^ 5 := Nat.le_mul_of_pos_left _ (by omega)
    have hhead : e.size + P.log.size + (2 ^ k).size + 8 ≤ 128 * (2 ^ k) * A ^ 5 := by
      nlinarith only [hheader, hA2, hA5, hgrid]
    change (gaussianScanLogArray e P.log us).charge ≤ 4951760157141521099596496896 * (2 ^ k) * A ^ 5
    simp only [gaussianScanLogArray, Vector.getElem_map]
    nlinarith only [hsum, hhead, hA5pos, hN]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
