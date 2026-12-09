import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPiScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
set_option backward.isDefEq.respectTransparency false
/-! Full-record erasure and declared scan fees of the actual Machin program.
The old work lists are proof-only operand bounds, never runtime traces. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

/-- G248: preserve every old atan field. -/
theorem gaussian_scan_atan_loop_value (D n : ℕ) :
    (gaussianScanAtanLoop D n).value = gaussianAtanIntegerRun D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gaussianScanAtanLoop, ih, gaussian_scan_nat_mul_value,
      gaussian_scan_int_mul_value, gaussianScanNatAdd, gaussianScanNatCast,
      gaussianScanIntAdd, gaussianScanIntNeg, gaussianAtanIntegerRun]

theorem gaussian_scan_integer_pi_value (k : ℕ) :
    (gaussianScanIntegerPi k).value = gaussianIntegerPi k := by
  simp only [gaussianScanIntegerPi, gaussianScanNatAdd, gaussian_scan_atan_loop_value,
    gaussianScanNatCast, gaussian_scan_int_mul_value, gaussianScanIntSub,
    gaussian_scan_nat_mul_value, gaussianIntegerPi]

private theorem atan_counters (D n : ℕ) :
    (gaussianAtanIntegerRun D n).multiplications = 7 * n ∧
    (gaussianAtanIntegerRun D n).additions = n := by
  induction n with
  | zero => simp [gaussianAtanIntegerRun]
  | succ n ih =>
    change (gaussianAtanIntegerRun D n).multiplications + 7 = 7 * (n + 1) ∧
      (gaussianAtanIntegerRun D n).additions + 1 = n + 1
    rw [ih.1, ih.2]
    constructor <;> omega

private theorem nat_product_bits (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) x.size y.size (by simp) (by simp)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

private theorem nat_scan_fee (x y W : ℕ) (hx : x.size ≤ W + 3) (hy : y.size ≤ W + 3) :
    (gaussianScanNatMul x y).charge ≤ 512 * (W + 8) ^ 2 := by
  calc
    _ ≤ 128 * (x.size + y.size + 2) ^ 2 := gaussian_scan_nat_mul_charge x y
    _ ≤ 128 * (2 * (W + 8)) ^ 2 := by gcongr; omega
    _ = _ := by ring

private theorem int_scan_fee (x y : ℤ) (W : ℕ)
    (hx : x.natAbs.size ≤ W + 3) (hy : y.natAbs.size ≤ W + 3) :
    (gaussianScanIntMul x y).charge ≤ 512 * (W + 8) ^ 2 := by
  calc
    _ ≤ 128 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 := gaussian_scan_int_mul_charge x y
    _ ≤ 128 * (2 * (W + 8)) ^ 2 := by gcongr; omega
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
private theorem atan_step_fee (D n W : ℕ)
    (h : ∀ z ∈ gaussianAtanIntegerWork D n, z.natAbs.size ≤ W) :
    (gaussianScanAtanLoop D (n + 1)).charge ≤
      (gaussianScanAtanLoop D n).charge + 16384 * (W + 8) ^ 2 := by
  let r := gaussianAtanIntegerRun D n
  let out := gaussianAtanIntegerRun D (n + 1)
  have hD : D.size ≤ W := by simpa only [Int.natAbs_natCast] using h D (by simp [gaussianAtanIntegerWork])
  have ho : (2 * n + 1).size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (2 * n + 1 : ℕ) (by simp [gaussianAtanIntegerWork])
  have hn : n.size ≤ W := (Nat.size_le_size (by omega : n ≤ 2 * n + 1)).trans ho
  have hj : (n + 1).size ≤ W := (Nat.size_le_size (by omega : n + 1 ≤ 2 * n + 1)).trans ho
  have ht : (2 * n).size ≤ W := (Nat.size_le_size (by omega : 2 * n ≤ 2 * n + 1)).trans ho
  have hsq : (D * D).size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (D * D : ℕ) (by simp [gaussianAtanIntegerWork])
  have hscale : (D * D * (2 * n + 1)).size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (D * D * (2 * n + 1) : ℕ) (by simp [gaussianAtanIntegerWork])
  have hw : r.weight.size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (r.weight : ℤ) (by simp [gaussianAtanIntegerWork, r])
  have hd : r.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (r.denominator : ℤ) (by simp [gaussianAtanIntegerWork, r])
  have hnum : r.numerator.natAbs.size ≤ W := h _ (by simp [gaussianAtanIntegerWork, r])
  have hsign : r.sign.natAbs.size ≤ W := h _ (by simp [gaussianAtanIntegerWork, r])
  have hterm : (D * r.weight).size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (D * r.weight : ℕ) (by simp [gaussianAtanIntegerWork, r])
  have hscaled : (((D * D * (2 * n + 1) : ℕ) : ℤ) * r.numerator).natAbs.size ≤ W :=
    h _ (by simp [gaussianAtanIntegerWork, r])
  have hsigned : (r.sign * (D * r.weight : ℕ)).natAbs.size ≤ W :=
    h _ (by simp [gaussianAtanIntegerWork, r])
  have how : out.weight.size ≤ W := by
    simpa only [out, gaussianAtanIntegerRun, Int.natAbs_natCast] using
      h ((2 * n + 1) * r.weight : ℕ) (by simp [gaussianAtanIntegerWork, r])
  have hod : out.denominator.size ≤ W := by
    simpa only [out, gaussianAtanIntegerRun, Int.natAbs_natCast] using
      h (D * D * (2 * n + 1) * r.denominator : ℕ) (by simp [gaussianAtanIntegerWork, r])
  have hon : out.numerator.natAbs.size ≤ W :=
    h _ (by simp [gaussianAtanIntegerWork, out, gaussianAtanIntegerRun])
  have hos : out.sign.natAbs.size ≤ W := by
    simpa only [out, gaussianAtanIntegerRun, Int.natAbs_neg] using hsign
  have hmr : r.multiplications.size ≤ W + 3 := by
    rw [show r.multiplications = 7 * n from (atan_counters D n).1]
    have hh := nat_product_bits 7 n
    norm_num only [show (7 : ℕ).size = 3 by decide] at hh
    omega
  have har : r.additions.size ≤ W := by rw [show r.additions = n from (atan_counters D n).2]; exact hn
  have hmo : out.multiplications.size ≤ W + 3 := by
    rw [show out.multiplications = 7 * (n + 1) from (atan_counters D (n + 1)).1]
    have hh := nat_product_bits 7 (n + 1)
    norm_num only [show (7 : ℕ).size = 3 by decide] at hh
    omega
  have hao : out.additions.size ≤ W := by rw [show out.additions = n + 1 from (atan_counters D (n + 1)).2]; exact hj
  have hc : gaussianScanAtanStepCopy D n r out ≤ 128 * (W + 8) := by
    dsimp only [gaussianScanAtanStepCopy]; omega
  have m0 := nat_scan_fee 2 n W (by rw [show (2 : ℕ).size = 2 by decide]; omega) (by omega)
  have m1 := nat_scan_fee D D W (by omega) (by omega)
  have m2 := nat_scan_fee (D * D) (2 * n + 1) W (by omega) (by omega)
  have m3 := nat_scan_fee D r.weight W (by omega) (by omega)
  have m4 := nat_scan_fee (2 * n + 1) r.weight W (by omega) (by omega)
  have m5 := nat_scan_fee (D * D * (2 * n + 1)) r.denominator W (by omega) (by omega)
  have m6 := int_scan_fee (D * D * (2 * n + 1) : ℕ) r.numerator W
    (by norm_cast; omega) (by omega)
  have m7 := int_scan_fee r.sign (D * r.weight : ℕ) W (by omega)
    (by norm_cast; omega)
  have hlin : W + 8 ≤ (W + 8) ^ 2 := by nlinarith
  simp only [gaussianScanAtanLoop, gaussian_scan_atan_loop_value, gaussian_scan_nat_mul_value,
    gaussian_scan_int_mul_value, gaussianScanNatAdd, gaussianScanNatCast,
    gaussianScanIntAdd, gaussianScanIntNeg]
  change (gaussianScanAtanLoop D n).charge + (gaussianScanNatMul 2 n).charge +
    4 * ((2 * n).size + (1 : ℕ).size + 2) + (gaussianScanNatMul D D).charge +
    (gaussianScanNatMul (D * D) (2 * n + 1)).charge + (gaussianScanNatMul D r.weight).charge +
    (gaussianScanNatMul (2 * n + 1) r.weight).charge +
    (gaussianScanNatMul (D * D * (2 * n + 1)) r.denominator).charge +
    ((D * D * (2 * n + 1)).size + 1) + ((D * r.weight).size + 1) +
    (gaussianScanIntMul (D * D * (2 * n + 1) : ℕ) r.numerator).charge +
    (gaussianScanIntMul r.sign (D * r.weight : ℕ)).charge +
    4 * ((((D * D * (2 * n + 1) : ℕ) : ℤ) * r.numerator).natAbs.size +
      (r.sign * (D * r.weight : ℕ)).natAbs.size + 2) +
    2 * (r.sign.natAbs.size + 1) + 4 * (r.multiplications.size + (7 : ℕ).size + 2) +
    4 * (r.additions.size + (1 : ℕ).size + 2) + gaussianScanAtanStepCopy D n r out ≤ _
  norm_num only [show (1 : ℕ).size = 1 by decide, show (7 : ℕ).size = 3 by decide]
  nlinarith only [m0, m1, m2, m3, m4, m5, m6, m7, hc, hlin, ht, hscale, hterm,
    hscaled, hsigned, hsign, hmr, har]

private theorem atan_loop_fee (D n W : ℕ) (hD : D.size ≤ W)
    (h : ∀ i : ℕ, i < n → ∀ z ∈ gaussianAtanIntegerWork D i, z.natAbs.size ≤ W) :
    (gaussianScanAtanLoop D n).charge ≤ 16384 * (n + 1) * (W + 8) ^ 2 := by
  induction n with
  | zero =>
    simp only [gaussianScanAtanLoop, Nat.zero_add, mul_one]
    nlinarith
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hs := atan_step_fee D n W (h n (by omega))
    nlinarith only [hh, hs]

/-- G249: strict-range work bounds, with initialization paid for n=0. -/
theorem gaussian_scan_atan_loop_charge (D n W : ℕ) (hD : D.size ≤ W)
    (h : ∀ i : ℕ, i < n → ∀ z ∈ gaussianAtanIntegerWork D i, z.natAbs.size ≤ W) :
    (gaussianScanAtanLoop D n).charge ≤ 65536 * (n + 1) * (W + (n + 1).size + 16) ^ 2 := by
  calc
    _ ≤ 16384 * (n + 1) * (W + 8) ^ 2 := atan_loop_fee D n W hD h
    _ ≤ _ := by gcongr <;> omega

private theorem atan_terminal_bits (D n W : ℕ)
    (h : ∀ z ∈ gaussianAtanIntegerWork D n, z.natAbs.size ≤ W) :
    let r := gaussianAtanIntegerRun D (n + 1)
    r.weight.size ≤ W ∧ r.denominator.size ≤ W ∧ r.numerator.natAbs.size ≤ W ∧
    r.sign.natAbs.size ≤ W ∧ r.multiplications.size ≤ W + 3 ∧ r.additions.size ≤ W := by
  let r := gaussianAtanIntegerRun D n
  have ho : (2 * n + 1).size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (2 * n + 1 : ℕ) (by simp [gaussianAtanIntegerWork])
  have hj : (n + 1).size ≤ W := (Nat.size_le_size (by omega : n + 1 ≤ 2 * n + 1)).trans ho
  have hw : ((2 * n + 1) * r.weight).size ≤ W := by
    simpa only [Int.natAbs_natCast] using h ((2 * n + 1) * r.weight : ℕ) (by simp [gaussianAtanIntegerWork, r])
  have hd : (D * D * (2 * n + 1) * r.denominator).size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (D * D * (2 * n + 1) * r.denominator : ℕ) (by simp [gaussianAtanIntegerWork, r])
  have hn : (((D * D * (2 * n + 1) : ℕ) : ℤ) * r.numerator + r.sign * (D * r.weight : ℕ)).natAbs.size ≤ W :=
    h _ (by simp [gaussianAtanIntegerWork, r])
  have hs : r.sign.natAbs.size ≤ W := h _ (by simp [gaussianAtanIntegerWork, r])
  have hm : (gaussianAtanIntegerRun D (n + 1)).multiplications.size ≤ W + 3 := by
    rw [(atan_counters D (n + 1)).1]
    have hh := nat_product_bits 7 (n + 1)
    norm_num only [show (7 : ℕ).size = 3 by decide] at hh
    omega
  have ha : (gaussianAtanIntegerRun D (n + 1)).additions.size ≤ W := by
    rw [(atan_counters D (n + 1)).2]; exact hj
  exact ⟨hw, hd, hn, by simpa only [gaussianAtanIntegerRun, Int.natAbs_neg] using hs, hm, ha⟩

private theorem pi_final_fee (k W : ℕ)
    (h5 : ∀ i : ℕ, i < k + 3 → ∀ z ∈ gaussianAtanIntegerWork 5 i, z.natAbs.size ≤ W)
    (hc : ∀ i : ℕ, i < k + 3 → ∀ z ∈ gaussianAtanIntegerWork 239 i, z.natAbs.size ≤ W)
    (hp : ∀ z ∈ gaussianPiWork k, z.natAbs.size ≤ W) :
    (gaussianScanIntegerPi k).charge ≤ (gaussianScanAtanLoop 5 (k + 3)).charge +
      (gaussianScanAtanLoop 239 (k + 3)).charge + 16384 * (W + 8) ^ 2 := by
  let a := gaussianAtanIntegerRun 5 (k + 3)
  let c := gaussianAtanIntegerRun 239 (k + 3)
  have ha := atan_terminal_bits 5 (k + 2) W (h5 (k + 2) (by omega))
  have hh := atan_terminal_bits 239 (k + 2) W (hc (k + 2) (by omega))
  change a.weight.size ≤ W ∧ a.denominator.size ≤ W ∧ a.numerator.natAbs.size ≤ W ∧
    a.sign.natAbs.size ≤ W ∧ a.multiplications.size ≤ W + 3 ∧ a.additions.size ≤ W at ha
  change c.weight.size ≤ W ∧ c.denominator.size ≤ W ∧ c.numerator.natAbs.size ≤ W ∧
    c.sign.natAbs.size ≤ W ∧ c.multiplications.size ≤ W + 3 ∧ c.additions.size ≤ W at hh
  obtain ⟨haw, had, han, has, ham, haa⟩ := ha
  obtain ⟨hcw, hcd, hcn, hcs, hcm, hca⟩ := hh
  have hcut : (k + 3).size ≤ W := by
    rw [show k + 3 = a.additions from (atan_counters 5 (k + 3)).2.symm]; exact haa
  have hk : k.size ≤ W := (Nat.size_le_size (by omega : k ≤ k + 3)).trans hcut
  have h16 : (16 : ℤ).natAbs.size ≤ W := hp 16 (by simp [gaussianPiWork])
  have h4 : (4 : ℤ).natAbs.size ≤ W := hp 4 (by simp [gaussianPiWork])
  have ha16 : (16 * a.numerator).natAbs.size ≤ W := hp _ (by simp [gaussianPiWork, a])
  have hc4 : (4 * c.numerator).natAbs.size ≤ W := hp _ (by simp [gaussianPiWork, c])
  have hl : (16 * a.numerator * c.denominator).natAbs.size ≤ W := hp _ (by simp [gaussianPiWork, a, c])
  have hr : (4 * c.numerator * a.denominator).natAbs.size ≤ W := hp _ (by simp [gaussianPiWork, a, c])
  have hn : (gaussianIntegerPi k).numerator.natAbs.size ≤ W := hp _ (by simp [gaussianPiWork])
  have hd : (gaussianIntegerPi k).denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using hp ((gaussianIntegerPi k).denominator : ℤ) (by simp [gaussianPiWork])
  have m1 := int_scan_fee 16 a.numerator W (by omega) (by omega)
  have m2 := int_scan_fee (16 * a.numerator) c.denominator W (by omega) (by simpa using (by omega : c.denominator.size ≤ W + 3))
  have m3 := int_scan_fee 4 c.numerator W (by omega) (by omega)
  have m4 := int_scan_fee (4 * c.numerator) a.denominator W (by omega) (by simpa using (by omega : a.denominator.size ≤ W + 3))
  have m5 := nat_scan_fee a.denominator c.denominator W (by omega) (by omega)
  have hcopy : 8 * (k.size + (k + 3).size +
      a.weight.size + a.denominator.size + a.numerator.natAbs.size + a.sign.natAbs.size +
      a.multiplications.size + a.additions.size +
      c.weight.size + c.denominator.size + c.numerator.natAbs.size + c.sign.natAbs.size +
      c.multiplications.size + c.additions.size +
      (gaussianIntegerPi k).numerator.natAbs.size + (gaussianIntegerPi k).denominator.size + 16) ≤
      256 * (W + 8) := by omega
  have hlin : W + 8 ≤ (W + 8) ^ 2 := by nlinarith
  simp only [gaussianScanIntegerPi, gaussianScanNatAdd, gaussian_scan_atan_loop_value,
    gaussianScanNatCast, gaussian_scan_int_mul_value, gaussianScanIntSub, gaussian_scan_nat_mul_value]
  change 4 * (k.size + (3 : ℕ).size + 2) + (gaussianScanAtanLoop 5 (k + 3)).charge +
    (gaussianScanAtanLoop 239 (k + 3)).charge + (a.denominator.size + 1) +
    (c.denominator.size + 1) + (gaussianScanIntMul 16 a.numerator).charge +
    (gaussianScanIntMul (16 * a.numerator) c.denominator).charge +
    (gaussianScanIntMul 4 c.numerator).charge +
    (gaussianScanIntMul (4 * c.numerator) a.denominator).charge +
    4 * ((16 * a.numerator * c.denominator).natAbs.size +
      (4 * c.numerator * a.denominator).natAbs.size + 2) +
    (gaussianScanNatMul a.denominator c.denominator).charge +
    8 * (k.size + (k + 3).size +
      a.weight.size + a.denominator.size + a.numerator.natAbs.size + a.sign.natAbs.size +
      a.multiplications.size + a.additions.size +
      c.weight.size + c.denominator.size + c.numerator.natAbs.size + c.sign.natAbs.size +
      c.multiplications.size + c.additions.size +
      (gaussianIntegerPi k).numerator.natAbs.size + (gaussianIntegerPi k).denominator.size + 16) ≤ _
  norm_num only [show (3 : ℕ).size = 2 by decide]
  nlinarith only [m1, m2, m3, m4, m5, hcopy, hlin, hk, had, hcd, hl, hr]

/-- G250: full old fraction and conditional fee from the actual two loops. -/
theorem gaussian_scan_integer_pi_certificate (k W : ℕ) :
    (gaussianScanIntegerPi k).value = gaussianIntegerPi k ∧
    ((∀ i : ℕ, i < k + 3 → ∀ z ∈ gaussianAtanIntegerWork 5 i, z.natAbs.size ≤ W) ∧
     (∀ i : ℕ, i < k + 3 → ∀ z ∈ gaussianAtanIntegerWork 239 i, z.natAbs.size ≤ W) ∧
     (∀ z ∈ gaussianPiWork k, z.natAbs.size ≤ W) →
     (gaussianScanIntegerPi k).charge ≤ 262144 * (k + 4) * (W + (k + 4).size + 16) ^ 2) := by
  refine ⟨gaussian_scan_integer_pi_value k, ?_⟩
  rintro ⟨h5, hc, hp⟩
  have h5D : (5 : ℕ).size ≤ W := by
    simpa only [show (5 : ℤ).natAbs = 5 by decide] using
      h5 0 (by omega) 5 (by simp [gaussianAtanIntegerWork])
  have hcD : (239 : ℕ).size ≤ W := by
    simpa only [show (239 : ℤ).natAbs = 239 by decide] using
      hc 0 (by omega) 239 (by simp [gaussianAtanIntegerWork])
  have ha := atan_loop_fee 5 (k + 3) W h5D h5
  have hb := atan_loop_fee 239 (k + 3) W hcD hc
  have hf := pi_final_fee k W h5 hc hp
  have hsmall : (gaussianScanIntegerPi k).charge ≤ 49152 * (k + 4) * (W + 8) ^ 2 := by
    nlinarith only [ha, hb, hf]
  exact hsmall.trans (by gcongr <;> omega)

set_option maxHeartbeats 800000 in
/-- G251: unconditional O((k+16)^5) scan envelope. All word conditions
come from the original atan and pi bit theorems. -/
theorem gaussian_scan_integer_pi_charge (k : ℕ) :
    (gaussianScanIntegerPi k).charge ≤ 2 ^ 40 * (k + 16) ^ 5 := by
  let W := gaussianPiBits k
  have h5 : ∀ i : ℕ, i < k + 3 → ∀ z ∈ gaussianAtanIntegerWork 5 i, z.natAbs.size ≤ W := by
    intro i hi z hz
    exact ((gaussian_atan_integer_work_bits 5 (k + 3)).2 i hi z hz).trans
      (by dsimp only [W, gaussianPiBits]; omega)
  have hc : ∀ i : ℕ, i < k + 3 → ∀ z ∈ gaussianAtanIntegerWork 239 i, z.natAbs.size ≤ W := by
    intro i hi z hz
    exact ((gaussian_atan_integer_work_bits 239 (k + 3)).2 i hi z hz).trans
      (by dsimp only [W, gaussianPiBits]; omega)
  have hp : ∀ z ∈ gaussianPiWork k, z.natAbs.size ≤ W := (gaussian_integer_pi_bits k).2.2.1
  have h := (gaussian_scan_integer_pi_certificate k W).2 ⟨h5, hc, hp⟩
  have hW : W ≤ 16 * (k + 8) ^ 2 := (gaussian_integer_pi_bits k).2.2.2
  have hs : (k + 4).size ≤ k + 4 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hword : W + (k + 4).size + 16 ≤ 18 * (k + 16) ^ 2 := by nlinarith only [hW, hs]
  calc
    _ ≤ 262144 * (k + 4) * (W + (k + 4).size + 16) ^ 2 := h
    _ ≤ 262144 * (k + 16) * (18 * (k + 16) ^ 2) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 262144 (by omega : k + 4 ≤ k + 16))
        (Nat.pow_le_pow_left hword 2)
    _ = (262144 * 18 ^ 2) * (k + 16) ^ 5 := by ring
    _ ≤ 2 ^ 40 * (k + 16) ^ 5 := Nat.mul_le_mul_right _ (by norm_num)

/-- The existing direct-phase audit supplies exactly the three pi work
conditions. No stronger range, state oracle or new word premise is needed. -/
theorem gaussian_scan_integer_pi_direct_phase_charge (b level j W : ℕ)
    (h : GaussianDirectPhaseWorkBounded b level j W) :
    (gaussianScanIntegerPi (b + 4)).charge ≤
      262144 * (b + 8) * (W + (b + 8).size + 16) ^ 2 := by
  exact (gaussian_scan_integer_pi_certificate (b + 4) W).2 ⟨h.1, h.2.1, h.2.2.1⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
