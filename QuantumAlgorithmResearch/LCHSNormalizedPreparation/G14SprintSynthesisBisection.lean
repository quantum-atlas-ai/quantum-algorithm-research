module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSynthesis
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact rational bisection for the quarter-angle target -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup

/-- The real cosine coordinate of the doubled Cayley parameter. -/
@[expose] noncomputable def realDoubledCayleyCos (x : ℝ) : ℝ :=
  (1 - 6 * x ^ 2 + x ^ 4) / (1 + x ^ 2) ^ 2

/-- The cosine evaluated by rational arithmetic has the same value after a real cast. -/
theorem realDoubledCayleyCos_rat (x : ℚ) :
    realDoubledCayleyCos (x : ℝ) = (doubledCayleyCos x : ℝ) / (doubledCayleyDen x : ℝ) := by
  simp [realDoubledCayleyCos, doubledCayleyCos, doubledCayleyDen]

/-- The cosine is the exact double-angle expression for the rational Cayley half cosine. -/
private theorem realDoubledCayleyCos_eq (x : ℝ) :
    realDoubledCayleyCos x = 2 * ((1 - x ^ 2) / (1 + x ^ 2)) ^ 2 - 1 := by
  unfold realDoubledCayleyCos
  field_simp
  ring

/-- Over the initial interval the rational cosine test has a unique threshold. -/
theorem realDoubledCayleyCos_strictAnti :
    StrictAntiOn realDoubledCayleyCos (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hq : x ^ 2 < y ^ 2 := (sq_lt_sq₀ hx.1 hy.1).mpr hxy
  have hhalf : (1 - y ^ 2) / (1 + y ^ 2) < (1 - x ^ 2) / (1 + x ^ 2) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have hyq : y ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    (sq_le_sq₀ hy.1 (by norm_num)).mpr hy.2
  have hyhalf : 0 ≤ (1 - y ^ 2) / (1 + y ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  have hxs := (sq_lt_sq₀ hyhalf (hyhalf.trans hhalf.le)).mpr hhalf
  rw [realDoubledCayleyCos_eq, realDoubledCayleyCos_eq]
  linarith

/-- The polynomial acceptance condition in bisection is exactly comparison of the
real cosine with the nonnegative target coordinate. -/
private theorem rational_test_iff (q x : ℚ) (hq : q ≤ 1) :
    (0 ≤ doubledCayleyCos x ∧
      (1 - q) * doubledCayleyDen x ^ 2 ≤ doubledCayleyCos x ^ 2) ↔
    Real.sqrt (1 - (q : ℝ)) ≤ realDoubledCayleyCos (x : ℝ) := by
  let c : ℝ := doubledCayleyCos x
  let d : ℝ := doubledCayleyDen x
  let r := Real.sqrt (1 - (q : ℝ))
  have hd : 0 < d := by dsimp [d, doubledCayleyDen]; positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrq : r ^ 2 = 1 - (q : ℝ) := Real.sq_sqrt (by exact_mod_cast sub_nonneg.mpr hq)
  have hrs : (r * d) ^ 2 = (1 - (q : ℝ)) * d ^ 2 := by rw [mul_pow, hrq]
  have hc : 0 ≤ doubledCayleyCos x ↔ 0 ≤ c := by dsimp [c]; exact_mod_cast Iff.rfl
  have hs : (1 - q) * doubledCayleyDen x ^ 2 ≤ doubledCayleyCos x ^ 2 ↔
      (1 - (q : ℝ)) * d ^ 2 ≤ c ^ 2 := by dsimp [c, d]; exact_mod_cast Iff.rfl
  rw [hc, hs, ← hrs, realDoubledCayleyCos_rat, le_div_iff₀ hd]
  change (0 ≤ c ∧ (r * d) ^ 2 ≤ c ^ 2) ↔ r * d ≤ c
  constructor
  · rintro ⟨hc₀, h⟩
    exact (sq_le_sq₀ (mul_nonneg hr hd.le) hc₀).mp h
  · intro h
    exact ⟨(mul_nonneg hr hd.le).trans h,
      (sq_le_sq₀ (mul_nonneg hr hd.le) ((mul_nonneg hr hd.le).trans h)).mpr h⟩

/-- Bisection's rational endpoints bracket every exact solution in the initial interval,
and their gap is precisely one mesh cell. -/
private theorem bisection_bracket_at (q : ℚ) (hq : q ≤ 1) (root : ℝ)
    (hroot : root ∈ Set.Icc 0 (1 / 2))
    (hcos : realDoubledCayleyCos root = Real.sqrt (1 - (q : ℝ))) (bits : ℕ) :
    let ab := bisectHalfTangent q bits
    0 ≤ (ab.1 : ℝ) ∧ (ab.1 : ℝ) ≤ root ∧ root ≤ (ab.2 : ℝ) ∧ (ab.2 : ℝ) ≤ 1 / 2 ∧
      (ab.2 : ℝ) - (ab.1 : ℝ) = (1 / 2 : ℝ) ^ (bits + 1) := by
  induction bits with
  | zero =>
    rcases hroot with ⟨ha, hb⟩
    exact ⟨by norm_num [bisectHalfTangent], by simpa [bisectHalfTangent] using ha,
      by simpa [bisectHalfTangent] using hb, by norm_num [bisectHalfTangent],
      by norm_num [bisectHalfTangent]⟩
  | succ bits ih =>
    let ab := bisectHalfTangent q bits
    let x := (ab.1 + ab.2) / 2
    obtain ⟨h₀, hl, hu, hmax, hw⟩ := ih
    have hx : (x : ℝ) = ((ab.1 : ℝ) + (ab.2 : ℝ)) / 2 := by simp [x]
    have hs : (x : ℝ) ∈ Set.Icc 0 (1 / 2) := by
      exact ⟨by linarith [hx], by linarith [hx]⟩
    have htest : (0 ≤ doubledCayleyCos x ∧
        (1 - q) * doubledCayleyDen x ^ 2 ≤ doubledCayleyCos x ^ 2) ↔ (x : ℝ) ≤ root := by
      rw [rational_test_iff q x hq, ← hcos]
      constructor
      · intro h
        by_contra! hh
        exact (not_lt_of_ge h) (realDoubledCayleyCos_strictAnti hroot hs hh)
      · intro h
        rcases h.lt_or_eq with hlt | he
        · exact (realDoubledCayleyCos_strictAnti hs hroot hlt).le
        · rw [he]
    have hwidth : (1 / 2 : ℝ) ^ (bits + 1 + 1) = ((ab.2 : ℝ) - (ab.1 : ℝ)) / 2 := by
      rw [pow_succ, hw]
      ring
    by_cases hg : 0 ≤ doubledCayleyCos x ∧
        (1 - q) * doubledCayleyDen x ^ 2 ≤ doubledCayleyCos x ^ 2
    · have hb : bisectHalfTangent q (bits + 1) = (x, ab.2) := by
        change (if 0 ≤ doubledCayleyCos x ∧
          (1 - q) * doubledCayleyDen x ^ 2 ≤ doubledCayleyCos x ^ 2 then
          (x, ab.2) else (ab.1, x)) = _
        exact ite_eq_left hg
      rw [hb]
      exact ⟨hs.1, htest.mp hg, hu, hmax, by linarith [hx, hwidth]⟩
    · have hb : bisectHalfTangent q (bits + 1) = (ab.1, x) := by
        change (if 0 ≤ doubledCayleyCos x ∧
          (1 - q) * doubledCayleyDen x ^ 2 ≤ doubledCayleyCos x ^ 2 then
          (x, ab.2) else (ab.1, x)) = _
        exact ite_eq_right hg
      rw [hb]
      exact ⟨h₀, hl, le_of_not_ge (mt htest.mpr hg), hs.2, by linarith [hx, hwidth]⟩

/-- For any legal probability the executable bisection brackets the exact
quarter-angle parameter, with a certified dyadic width. -/
theorem bisectHalfTangent_bracket (q : ℚ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (bits : ℕ) :
    ∃ root : ℝ, root ∈ Set.Icc 0 (1 / 2) ∧
      realDoubledCayleyCos root = Real.sqrt (1 - (q : ℝ)) ∧
      let ab := bisectHalfTangent q bits
      0 ≤ (ab.1 : ℝ) ∧ (ab.1 : ℝ) ≤ root ∧ root ≤ (ab.2 : ℝ) ∧ (ab.2 : ℝ) ≤ 1 / 2 ∧
        (ab.2 : ℝ) - (ab.1 : ℝ) = (1 / 2 : ℝ) ^ (bits + 1) := by
  have hcont : Continuous realDoubledCayleyCos := by
    unfold realDoubledCayleyCos
    refine Continuous.div₀ (by fun_prop) (by fun_prop) (fun x => ?_)
    positivity
  have hu : Real.sqrt (1 - (q : ℝ)) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    have hq₀' : 0 ≤ (q : ℝ) := by exact_mod_cast hq₀
    exact ⟨by norm_num, by linarith⟩
  have htarget : Real.sqrt (1 - (q : ℝ)) ∈
      Set.Icc (realDoubledCayleyCos (1 / 2)) (realDoubledCayleyCos 0) := by
    constructor
    · calc
        realDoubledCayleyCos (1 / 2) ≤ 0 := by norm_num [realDoubledCayleyCos]
        _ ≤ Real.sqrt (1 - (q : ℝ)) := Real.sqrt_nonneg _
    · simpa [realDoubledCayleyCos] using hu
  obtain ⟨root, hroot, hcos⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hcont.continuousOn htarget
  exact ⟨root, hroot, hcos, bisection_bracket_at q hq₁ root hroot hcos bits⟩

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
