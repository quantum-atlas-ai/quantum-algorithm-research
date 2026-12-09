import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLoopLifetime
set_option backward.isDefEq.respectTransparency false
/-! The old work audit controls every actual step; scratch is not summed over steps. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem log_live_counters (A D n : ℕ) :
    (gaussianLogIntegerRun A D n).multiplications = 6 * n ∧
    (gaussianLogIntegerRun A D n).additions = n := by
  induction n with
  | zero => simp [gaussianLogIntegerRun]
  | succ n ih => simp only [gaussianLogIntegerRun]; rw [ih.1, ih.2]; constructor <;> omega

 private theorem scan_nat_product_bits (x y : ℕ) (a b : ℕ)
    (hx : x.size ≤ a) (hy : y.size ≤ b) : (x * y).size ≤ a + b := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) a b
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

private theorem log_step_peak_bound (V inputs state index power factorial scale den term scaled num muls adds out p1 p2 p3 p4 p5 p6 : ℕ)
    (_hV : 1 ≤ V) (hi : inputs ≤ 8 * V) (hs : state ≤ 6 * V) (hj : index ≤ V)
    (hp : power ≤ V) (hf : factorial ≤ V) (hscale : scale ≤ V) (hd : den ≤ V)
    (ht : term ≤ V) (hsc : scaled ≤ V) (hn : num ≤ V) (hm : muls ≤ V) (ha : adds ≤ V) (ho : out ≤ 6 * V)
    (h1 : p1 ≤ 2048 * V ^ 2) (h2 : p2 ≤ 2048 * V ^ 2) (h3 : p3 ≤ 2048 * V ^ 2)
    (h4 : p4 ≤ 2048 * V ^ 2) (h5 : p5 ≤ 2048 * V ^ 2) (h6 : p6 ≤ 2048 * V ^ 2) :
    gaussianLogLoopStepPeak inputs state index power factorial scale den term scaled num muls adds out p1 p2 p3 p4 p5 p6 ≤ 8192 * V ^ 2 := by
  have hlin : V ≤ V ^ 2 := by nlinarith only [_hV]
  dsimp only [gaussianLogLoopStepPeak]
  omega

private theorem log_live_step_bound (A D n W : ℕ)
    (h : ∀ z ∈ gaussianLogIntegerWork A D (n + 1), z.size ≤ W) :
    (gaussianLogLoopLiveStep A D n (gaussianLogLoopLive A D n)).peak ≤
      max (A.size + D.size + n.size + 4 + (gaussianLogLoopLive A D n).peak) (8192 * (W + 8) ^ 2) := by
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
    rw [show r.multiplications = 6 * n from (log_live_counters A D n).1]
    have hh := scan_nat_product_bits 6 n 3 W (by decide) hn
    omega
  have haold : r.additions.size ≤ W := by
    rw [show r.additions = n from (log_live_counters A D n).2]
    exact hn
  have hmout : out.multiplications.size ≤ W + 3 := by
    rw [show out.multiplications = 6 * (n + 1) from (log_live_counters A D (n + 1)).1]
    have hh := scan_nat_product_bits 6 (n + 1) 3 W (by decide) hj
    omega
  have haout : out.additions.size ≤ W := by
    rw [show out.additions = n + 1 from (log_live_counters A D (n + 1)).2]
    exact hj
  have hstate : gaussianLogStateWords r ≤ 6 * (W + 8) := by dsimp only [gaussianLogStateWords]; omega
  have houtput : gaussianLogStateWords out ≤ 6 * (W + 8) := by
    have hop : out.power.size ≤ W := hpow
    have hof : out.factorial.size ≤ W := hfac
    have hod : out.denominator.size ≤ W := hden
    have hon : out.numerator.size ≤ W := hnum
    dsimp only [gaussianLogStateWords]; omega
  have mulbound (x y : ℕ) (hx : x.size ≤ W) (hy : y.size ≤ W) :
      (gaussianScanNatMulLive x y).peak ≤ 2048 * (W + 8) ^ 2 := by
    have hh := (gaussian_scan_nat_mul_live_certificate x y).2.1
    have harg : x.size + y.size + 4 ≤ 2 * (W + 8) := by omega
    have hp := Nat.pow_le_pow_left harg 2
    nlinarith only [hh, hp]
  have m1 := mulbound r.power A hp hA
  have m2 := mulbound (n + 1) r.factorial hj hf
  have m3 := mulbound (n + 1) D hj hD
  have m4 := mulbound ((n + 1) * D) r.denominator hscale hd
  have m5 := mulbound r.factorial (r.power * A) hf hpow
  have m6 := mulbound ((n + 1) * D) r.numerator hscale hs
  dsimp only [r, out] at *
  dsimp only [gaussianLogLoopLiveStep]
  simp only [gaussian_log_loop_live_previous, gaussian_scan_log_loop_value,
    gaussian_scan_nat_mul_live_previous, gaussian_scan_nat_mul_value, gaussianScanNatAdd]
  apply max_le_max (le_refl _)
  refine log_step_peak_bound (W + 8) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by omega) (by omega) hstate (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ houtput m1 m2 m3 m4 m5 m6
  · change (gaussianLogIntegerRun A D (n + 1)).multiplications.size + 1 ≤ W + 8
    omega
  · change (gaussianLogIntegerRun A D (n + 1)).additions.size + 1 ≤ W + 8
    omega

/-- G368: retained loop frames add linearly; only one step scratch is active. -/
theorem gaussian_log_loop_live_peak (A D n W : ℕ)
    (h : ∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork A D i, z.size ≤ W) :
    (gaussianLogLoopLive A D n).peak ≤ 8 * (n + 1) * (W + 8) + 8192 * (W + 8) ^ 2 := by
  induction n with
  | zero =>
    have hA := h 0 (le_refl _) A (by simp [gaussianLogIntegerWork])
    have hD := h 0 (le_refl _) D (by simp [gaussianLogIntegerWork])
    simp only [gaussianLogLoopLive, Nat.zero_add, mul_one]
    nlinarith only [hA, hD, Nat.zero_le ((W + 8) ^ 2)]
  | succ n ih =>
    have hi := ih (fun i hi => h i (by omega))
    have hA := h (n + 1) (le_refl _) A (by simp [gaussianLogIntegerWork])
    have hD := h (n + 1) (le_refl _) D (by simp [gaussianLogIntegerWork])
    have hj := h (n + 1) (le_refl _) (n + 1) (by simp [gaussianLogIntegerWork])
    have hn := (Nat.size_le_size (Nat.le_succ n)).trans hj
    have hf : A.size + D.size + n.size + 4 ≤ 8 * (W + 8) := by omega
    apply (log_live_step_bound A D n W (h (n + 1) (le_refl _))).trans
    apply max_le <;> nlinarith only [hi, hf, Nat.zero_le ((n + 1 + 1) * (W + 8))]

/-- G370: unchanged complete scan ledger and the same actual loop state. -/
theorem gaussian_log_loop_live_certificate : ∀ (A D n W : ℕ),
  (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork A D i, z.size ≤ W) →
  let r := gaussianLogLoopLive A D n
  r.previous = gaussianScanLogLoop A D n ∧
  r.previous.value = gaussianLogIntegerRun A D n ∧
  r.previous.charge ≤ 8192 * (n + 1) * (W + 8) ^ 2 ∧
  r.peak ≤ 8 * (n + 1) * (W + 8) + 8192 * (W + 8) ^ 2
 := by
  intro A D n W h
  have heq := gaussian_log_loop_live_previous A D n
  refine ⟨heq, ?_, ?_, gaussian_log_loop_live_peak A D n W h⟩
  · rw [heq]; exact gaussian_scan_log_loop_value A D n
  · rw [heq]; exact gaussian_scan_log_loop_charge A D n W h

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
