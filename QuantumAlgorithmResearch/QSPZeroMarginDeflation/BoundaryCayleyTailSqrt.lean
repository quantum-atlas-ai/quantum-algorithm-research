module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailExact
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleySqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Both actual integer square-root calls give a positive lower approximation
to the strict affine tail's origin. The second relative-error endpoint prevents
underflow; the two relative errors together give the source-only total budget.
Natural division is used only through the existing certified sqrt program. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem nested_relative (U t x K E : ℝ) (hU : 0 ≤ U)
    (hUt : 0 < U + t) (hK : 0 < K) (hE : 0 < E)
    (hx : 0 ≤ x) (hxt : x ≤ t) (herr : t - x ≤ t / E) :
    Real.sqrt ((U + t) / K) - Real.sqrt ((U + x) / K) ≤
      Real.sqrt ((U + t) / K) / E := by
  let A := Real.sqrt ((U + t) / K)
  let B := Real.sqrt ((U + x) / K)
  have hA : 0 < A := Real.sqrt_pos.mpr (div_pos hUt hK)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBA : B ≤ A := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (add_le_add le_rfl hxt) hK.le)
  have hAsq : A ^ 2 = (U + t) / K := Real.sq_sqrt (le_of_lt (div_pos hUt hK))
  have hBsq : B ^ 2 = (U + x) / K := Real.sq_sqrt (div_nonneg (add_nonneg hU hx) hK.le)
  have hsqerr : A ^ 2 - B ^ 2 ≤ A ^ 2 / E := by
    calc
      A ^ 2 - B ^ 2 = (t - x) / K := by rw [hAsq, hBsq]; ring
      _ ≤ (t / E) / K := div_le_div_of_nonneg_right herr hK.le
      _ = (t / K) / E := by ring
      _ ≤ ((U + t) / K) / E := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) hK.le) hE.le
      _ = A ^ 2 / E := by rw [hAsq]
  have hleft : A * (A - B) ≤ A ^ 2 - B ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hBA) hB]
  have hm : A * (A - B) ≤ A * (A / E) := by
    calc
      A * (A - B) ≤ A ^ 2 - B ^ 2 := hleft
      _ ≤ A ^ 2 / E := hsqerr
      _ = A * (A / E) := by ring
  exact le_of_mul_le_mul_left hm hA

private theorem sqrt_minimum (D U x : ℝ) (hD : 0 < D) (hU : 1 ≤ U) (hx : 0 ≤ x) :
    1 / (4 * D) ≤ Real.sqrt ((U + x) / (16 * D ^ 2)) := by
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, one_pow, show (4 * D) ^ 2 = 16 * D ^ 2 by ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem lower_from_relative (D U x y : ℝ) (h : ℕ) (hD : 0 < D)
    (hU : 1 ≤ U) (hx : 0 ≤ x)
    (he : Real.sqrt ((U + x) / (16 * D ^ 2)) - y <
      Real.sqrt ((U + x) / (16 * D ^ 2)) / (2 : ℝ) ^ (h + 4)) :
    1 / (8 * D) ≤ y := by
  have hE : (2 : ℝ) ≤ (2 : ℝ) ^ (h + 4) := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ h + 4 by omega))
  have hehalf : Real.sqrt ((U + x) / (16 * D ^ 2)) - y <
      Real.sqrt ((U + x) / (16 * D ^ 2)) / 2 :=
    he.trans_le (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hE)
  have hmin := div_le_div_of_nonneg_right (sqrt_minimum D U x hD hU hx) (by norm_num : (0 : ℝ) ≤ 2)
  have hrat : (1 / (4 * D)) / 2 = 1 / (8 * D) := by ring
  rw [hrat] at hmin
  linarith

private theorem error_budget (U A B y : ℝ) (h : ℕ) (hA : A ≤ U) (hB : B ≤ U)
    (he1 : A - B ≤ A / (2 : ℝ) ^ (h + 4))
    (he2 : B - y < B / (2 : ℝ) ^ (h + 4)) :
    A - y ≤ U / (2 : ℝ) ^ (h + 3) := by
  have he1' := he1.trans (div_le_div_of_nonneg_right hA (by positivity))
  have he2' := he2.trans_le (div_le_div_of_nonneg_right hB (by positivity))
  have hsum : A - y ≤ 2 * (U / (2 : ℝ) ^ (h + 4)) := by linarith
  have heq : 2 * (U / (2 : ℝ) ^ (h + 4)) = U / (2 : ℝ) ^ (h + 3) := by
    rw [pow_add, pow_add]
    norm_num
    ring
  exact hsum.trans_eq heq

private theorem actual_tail_sqrt (a : BoundaryCayleyTailPacket) (s : ℕ)
    (hD : 0 < a.denominator) (hdelta : 0 < boundaryCayleyTailDelta a)
    (hU : 0 < boundaryCayleyTailSum a)
    (hAupper : boundaryCayleyTailAlpha a ≤ (boundaryCayleyTailSum a : ℝ)) :
    let r := boundaryCayleyTailBuild a s
    r.deltaRoot = boundaryCayleySqrtRun (boundaryCayleyTailDelta a).toNat 1
      (boundaryCayleyTailTarget a s) ∧
    r.alphaRoot = boundaryCayleySqrtRun
      ((boundaryCayleyTailSum a).toNat * 2 ^ r.deltaRoot.precision + r.deltaRoot.word)
      (16 * a.denominator ^ 2 * 2 ^ r.deltaRoot.precision) (boundaryCayleyTailTarget a s) ∧
    0 < r.deltaRoot.word ∧ 0 < r.alphaRoot.word ∧
    r.tail.precision = r.alphaRoot.precision ∧
    0 < boundaryCayleyTailAlphaValue r ∧
    1 / (8 * (a.denominator : ℝ)) ≤ boundaryCayleyTailAlphaValue r ∧
    boundaryCayleyTailAlphaValue r ≤ boundaryCayleyTailAlpha a ∧
    boundaryCayleyTailAlpha a - boundaryCayleyTailAlphaValue r ≤
      (boundaryCayleyTailSum a : ℝ) / (2 : ℝ) ^ (boundaryCayleyTailTarget a s + 3) := by
  let r := boundaryCayleyTailBuild a s
  let h := boundaryCayleyTailTarget a s
  have hr1 : r.deltaRoot = boundaryCayleySqrtRun (boundaryCayleyTailDelta a).toNat 1 h := rfl
  have hr2 : r.alphaRoot = boundaryCayleySqrtRun
      ((boundaryCayleyTailSum a).toNat * 2 ^ r.deltaRoot.precision + r.deltaRoot.word)
      (16 * a.denominator ^ 2 * 2 ^ r.deltaRoot.precision) h := rfl
  have hdn : 0 < (boundaryCayleyTailDelta a).toNat := by omega
  have hUn : 0 < (boundaryCayleyTailSum a).toNat := by omega
  have hDr : (0 : ℝ) < a.denominator := by exact_mod_cast hD
  have hUr : (1 : ℝ) ≤ (boundaryCayleyTailSum a : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ boundaryCayleyTailSum a by omega)
  have hdcast : (((boundaryCayleyTailDelta a).toNat : ℕ) : ℝ) =
      (boundaryCayleyTailDelta a : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hdelta.le)
  have hUcast : (((boundaryCayleyTailSum a).toNat : ℕ) : ℝ) =
      (boundaryCayleyTailSum a : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hU.le)
  have hs1 := boundary_cayley_sqrt_certificate (boundaryCayleyTailDelta a).toNat 1 h hdn (by decide)
  rw [← hr1] at hs1
  obtain ⟨_, hw1, _, _, hx, hxt, hxerr⟩ := hs1
  simp only [hdcast, Nat.cast_one, div_one] at hxt hxerr
  have hn2 : 0 < (boundaryCayleyTailSum a).toNat * 2 ^ r.deltaRoot.precision + r.deltaRoot.word := by
    positivity
  have hd2 : 0 < 16 * a.denominator ^ 2 * 2 ^ r.deltaRoot.precision := by positivity
  have hs2 := boundary_cayley_sqrt_certificate
    ((boundaryCayleyTailSum a).toNat * 2 ^ r.deltaRoot.precision + r.deltaRoot.word)
    (16 * a.denominator ^ 2 * 2 ^ r.deltaRoot.precision) h hn2 hd2
  rw [← hr2] at hs2
  obtain ⟨_, hw2, _, _, hy, hyt, hyerr⟩ := hs2
  have hrad :
      (((boundaryCayleyTailSum a).toNat * 2 ^ r.deltaRoot.precision + r.deltaRoot.word : ℕ) : ℝ) /
        ((16 * a.denominator ^ 2 * 2 ^ r.deltaRoot.precision : ℕ) : ℝ) =
      ((boundaryCayleyTailSum a : ℝ) + boundaryCayleySqrtValue r.deltaRoot) /
        (16 * (a.denominator : ℝ) ^ 2) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hUcast,
      boundaryCayleySqrtValue]
    field_simp
  rw [hrad] at hyt hyerr
  have hBupper :
      Real.sqrt (((boundaryCayleyTailSum a : ℝ) + boundaryCayleySqrtValue r.deltaRoot) /
        (16 * (a.denominator : ℝ) ^ 2)) ≤ boundaryCayleyTailAlpha a := by
    unfold boundaryCayleyTailAlpha
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (add_le_add le_rfl hxt) (by positivity))
  have hrelative : boundaryCayleyTailAlpha a -
      Real.sqrt (((boundaryCayleyTailSum a : ℝ) + boundaryCayleySqrtValue r.deltaRoot) /
        (16 * (a.denominator : ℝ) ^ 2)) ≤ boundaryCayleyTailAlpha a / (2 : ℝ) ^ (h + 4) := by
    unfold boundaryCayleyTailAlpha
    exact nested_relative (boundaryCayleyTailSum a : ℝ) (Real.sqrt (boundaryCayleyTailDelta a : ℝ))
      (boundaryCayleySqrtValue r.deltaRoot) (16 * (a.denominator : ℝ) ^ 2) ((2 : ℝ) ^ (h + 4))
      (by linarith) (by positivity) (by positivity) (by positivity) hx.le hxt hxerr.le
  have hlower := lower_from_relative (a.denominator : ℝ) (boundaryCayleyTailSum a : ℝ)
    (boundaryCayleySqrtValue r.deltaRoot) (boundaryCayleySqrtValue r.alphaRoot) h hDr hUr hx.le hyerr
  have htotal := error_budget (boundaryCayleyTailSum a : ℝ) (boundaryCayleyTailAlpha a)
    (Real.sqrt (((boundaryCayleyTailSum a : ℝ) + boundaryCayleySqrtValue r.deltaRoot) /
      (16 * (a.denominator : ℝ) ^ 2))) (boundaryCayleySqrtValue r.alphaRoot) h
    hAupper (hBupper.trans hAupper) hrelative hyerr
  exact ⟨hr1, hr2, hw1, hw2, rfl, hy, hlower, hyt.trans hBupper, htotal⟩

/-- Complete frozen tail G4: both actual sqrt records, positive words, the
actual output precision, and lower/upper/total-error bounds follow from validity. -/
theorem boundary_cayley_tail_sqrt_certificate :
    ∀ (a : BoundaryCayleyTailPacket) (s : ℕ), boundaryCayleyTailValid a →
      let r := boundaryCayleyTailBuild a s
      r.deltaRoot = boundaryCayleySqrtRun (boundaryCayleyTailDelta a).toNat 1
        (boundaryCayleyTailTarget a s) ∧
      r.alphaRoot = boundaryCayleySqrtRun
        ((boundaryCayleyTailSum a).toNat * 2 ^ r.deltaRoot.precision + r.deltaRoot.word)
        (16 * a.denominator ^ 2 * 2 ^ r.deltaRoot.precision) (boundaryCayleyTailTarget a s) ∧
      0 < r.deltaRoot.word ∧ 0 < r.alphaRoot.word ∧
      r.tail.precision = r.alphaRoot.precision ∧
      0 < boundaryCayleyTailAlphaValue r ∧
      1 / (8 * (a.denominator : ℝ)) ≤ boundaryCayleyTailAlphaValue r ∧
      boundaryCayleyTailAlphaValue r ≤ boundaryCayleyTailAlpha a ∧
      boundaryCayleyTailAlpha a - boundaryCayleyTailAlphaValue r ≤
        (boundaryCayleyTailSum a : ℝ) / (2 : ℝ) ^ (boundaryCayleyTailTarget a s + 3) := by
  intro a s ha
  obtain ⟨hD, _, _, hU, hdelta⟩ := boundary_cayley_tail_valid_pos a ha
  exact actual_tail_sqrt a s hD hdelta hU (boundary_cayley_tail_alpha_upper a ha)

/-- The actual second sqrt call has at least the target plus four grid bits. -/
theorem boundary_cayley_tail_sqrt_alpha_precision (a : BoundaryCayleyTailPacket) (s : ℕ) :
    boundaryCayleyTailTarget a s + 4 ≤ (boundaryCayleyTailBuild a s).alphaRoot.precision := by
  dsimp only [boundaryCayleyTailBuild, boundaryCayleySqrtRun]
  omega

/-- Convenient projection of the certified origin bounds for signed rounding. -/
theorem boundary_cayley_tail_sqrt_alpha_bounds (a : BoundaryCayleyTailPacket) (s : ℕ)
    (ha : boundaryCayleyTailValid a) :
    0 < boundaryCayleyTailAlphaValue (boundaryCayleyTailBuild a s) ∧
    1 / (8 * (a.denominator : ℝ)) ≤ boundaryCayleyTailAlphaValue (boundaryCayleyTailBuild a s) ∧
    boundaryCayleyTailAlphaValue (boundaryCayleyTailBuild a s) ≤ boundaryCayleyTailAlpha a ∧
    boundaryCayleyTailAlpha a - boundaryCayleyTailAlphaValue (boundaryCayleyTailBuild a s) ≤
      (boundaryCayleyTailSum a : ℝ) / (2 : ℝ) ^ (boundaryCayleyTailTarget a s + 3) :=
  (boundary_cayley_tail_sqrt_certificate a s ha).2.2.2.2.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
