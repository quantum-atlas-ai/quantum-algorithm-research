module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# Rational primal-dual certificates for a one-qubit structured family

Primary source: arXiv:2510.08292v1, normalized Goemans–Williamson form (5)
and the one-constraint relaxation in Definition 4. For each rational `t ≥ 1`
the cost is the Pauli combination `C(t) = x(t) X + z(t) Z` on one qubit, with
`x(t) = 2t/(t^2+1)` and `z(t) = (t^2-1)/(t^2+1)`. These coordinates lie on the
unit circle, so `C(t)^2 = I` as a rational matrix identity and the spectral
scale of `C(t)` is 1.

The exact diagonal constraint `⟨Z, ρ⟩ = 0` has optimal value `x(t)`. The
relaxed budget `|⟨Z, ρ⟩| ≤ z(t)` admits the rank-one state of `C(t)` and has
optimal value `1`. Both endpoints have matching rational primal and dual
matrices, so the value gap `(t-1)^2/(t^2+1)` is constraint-budget dependence
with optimization gap zero. For `1 ≤ s ≤ t` the same cost `C(t)` at the
intermediate rational budget `z(s)` has optimal value `x(t) x(s) + z(t) z(s)`,
again with gap zero. The maximally mixed state is exactly feasible for
the tight constraint and has optimization deficit `x(t)`. On the integer
samples `t = 2` and `t = 4` these two positive rationals trade which one is
larger, so neither quantity stands in for the other. For `s < t` the top
eigenstate of `C(t)` exceeds the budget `z(s)` by
`2 (t - s) (t + s) / ((s^2 + 1) (t^2 + 1))`, while its objective exceeds the
certified value by only `2 (t - s)^2 / ((s^2 + 1) (t^2 + 1))`. The first
rational is strictly larger.

This module does not formalize Gibbs preparation, matrix-multiplicative-weights
iteration, rounding, or the general `ε^(1/3)` continuity bound of Proposition 17.
-/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.StructuredSdpPrecision

/-- A real symmetric `2 × 2` matrix `[[a, b], [b, c]]`, stored by entries. -/
structure Sym2 where
  a : ℚ
  b : ℚ
  c : ℚ

/-- Componentwise identity of symmetric matrices. -/
theorem Sym2.ext_iff {A B : Sym2} (ha : A.a = B.a) (hb : A.b = B.b) (hc : A.c = B.c) :
    A = B := by
  cases A
  cases B
  cases ha
  cases hb
  cases hc
  rfl

/-- Trace inner product `tr(A B) = a p + c r + 2 b q`. -/
def inner (A B : Sym2) : ℚ :=
  A.a * B.a + A.c * B.c + 2 * A.b * B.b

/-- Entrywise sum. -/
def vadd (A B : Sym2) : Sym2 where
  a := A.a + B.a
  b := A.b + B.b
  c := A.c + B.c

/-- Rational scaling. -/
def zsmul (k : ℚ) (A : Sym2) : Sym2 where
  a := k * A.a
  b := k * A.b
  c := k * A.c

/-- Principal-minor certificate that a symmetric `2 × 2` matrix is PSD. -/
def IsPsd (M : Sym2) : Prop :=
  0 ≤ M.a ∧ 0 ≤ M.c ∧ M.b ^ 2 ≤ M.a * M.c

/-- The inner product is additive in the first argument. -/
theorem inner_add_left (A B C : Sym2) :
    inner (vadd A B) C = inner A C + inner B C := by
  unfold inner vadd
  ring

/-- The inner product is homogeneous in the first argument. -/
theorem inner_smul_left (k : ℚ) (A B : Sym2) :
    inner (zsmul k A) B = k * inner A B := by
  unfold inner zsmul
  ring

/-- Two PSD matrices have nonnegative trace inner product. -/
theorem inner_nonneg {S ρ : Sym2} (hS : IsPsd S) (hρ : IsPsd ρ) : 0 ≤ inner S ρ := by
  rcases hS with ⟨ha, hc, hSdet⟩
  rcases hρ with ⟨hp, hr, hρdet⟩
  have hbb : 0 ≤ S.b ^ 2 := sq_nonneg S.b
  have hqq : 0 ≤ ρ.b ^ 2 := sq_nonneg ρ.b
  have hSac : 0 ≤ S.a * S.c := le_trans hbb hSdet
  have hmul : S.b ^ 2 * ρ.b ^ 2 ≤ S.a * S.c * ρ.a * ρ.c := by
    have h1 : S.b ^ 2 * ρ.b ^ 2 ≤ S.a * S.c * ρ.b ^ 2 :=
      mul_le_mul_of_nonneg_right hSdet hqq
    have h2 : S.a * S.c * ρ.b ^ 2 ≤ S.a * S.c * (ρ.a * ρ.c) :=
      mul_le_mul_of_nonneg_left hρdet hSac
    have hassoc : S.a * S.c * (ρ.a * ρ.c) = S.a * S.c * ρ.a * ρ.c := by ring
    linarith
  have hsum : 0 ≤ S.a * ρ.a + S.c * ρ.c := by nlinarith
  have hsquare : (2 * S.b * ρ.b) ^ 2 ≤ (S.a * ρ.a + S.c * ρ.c) ^ 2 := by
    have hdiff : 0 ≤ (S.a * ρ.a - S.c * ρ.c) ^ 2 := sq_nonneg _
    have hexp :
        (S.a * ρ.a + S.c * ρ.c) ^ 2 - (2 * S.b * ρ.b) ^ 2 =
          (S.a * ρ.a - S.c * ρ.c) ^ 2 +
            4 * (S.a * S.c * ρ.a * ρ.c - S.b ^ 2 * ρ.b ^ 2) := by
      ring
    linarith
  have hsq : (-(2 * S.b * ρ.b)) ^ 2 ≤ (S.a * ρ.a + S.c * ρ.c) ^ 2 := by
    have : (-(2 * S.b * ρ.b)) ^ 2 = (2 * S.b * ρ.b) ^ 2 := by ring
    linarith
  have hcmp : -(2 * S.b * ρ.b) ≤ S.a * ρ.a + S.c * ρ.c := le_of_sq_le_sq hsq hsum
  unfold inner
  linarith

/-- Denominator `t^2 + 1`, always positive. -/
def denom (t : ℚ) : ℚ :=
  t ^ 2 + 1

/-- The denominator never vanishes. -/
theorem denom_pos (t : ℚ) : 0 < denom t := by
  unfold denom
  nlinarith [sq_nonneg t]

/-- Bloch coordinate `x(t) = 2t/(t^2+1)`. -/
def xCoord (t : ℚ) : ℚ :=
  2 * t / denom t

/-- Bloch coordinate `z(t) = (t^2-1)/(t^2+1)`. -/
def zCoord (t : ℚ) : ℚ :=
  (t ^ 2 - 1) / denom t

/-- Value gap between the relaxed and tight budgets. -/
def precisionShift (t : ℚ) : ℚ :=
  (t - 1) ^ 2 / denom t

/-- Stereographic coordinates lie on the unit circle. -/
theorem sphere_identity (t : ℚ) : xCoord t ^ 2 + zCoord t ^ 2 = 1 := by
  unfold xCoord zCoord denom
  have hne : t ^ 2 + 1 ≠ 0 := (denom_pos t).ne'
  field_simp
  ring

/-- Nonnegative transverse coordinate for `t ≥ 0`. -/
theorem xCoord_nonneg (t : ℚ) (ht : 0 ≤ t) : 0 ≤ xCoord t := by
  unfold xCoord denom
  exact div_nonneg (by linarith) (by nlinarith [sq_nonneg t])

/-- Nonnegative diagonal coordinate for `t ≥ 1`. -/
theorem zCoord_nonneg (t : ℚ) (ht : 1 ≤ t) : 0 ≤ zCoord t := by
  unfold zCoord denom
  exact div_nonneg (by nlinarith) (by nlinarith [sq_nonneg t])

/-- The diagonal coordinate never exceeds `1`. -/
theorem zCoord_le_one (t : ℚ) : zCoord t ≤ 1 := by
  have h : zCoord t = 1 - 2 / denom t := by
    unfold zCoord denom
    have hne : t ^ 2 + 1 ≠ 0 := by nlinarith [sq_nonneg t]
    field_simp
    ring
  rw [h]
  have hnonneg : 0 ≤ 2 / denom t :=
    div_nonneg (by norm_num) (le_of_lt (denom_pos t))
  linarith

/-- The diagonal coordinate is at least `-1`. -/
theorem zCoord_ge_neg_one (t : ℚ) : -1 ≤ zCoord t := by
  have h : zCoord t + 1 = 2 * t ^ 2 / denom t := by
    unfold zCoord denom
    have hne : t ^ 2 + 1 ≠ 0 := by nlinarith [sq_nonneg t]
    field_simp
    ring
  have hnonneg : 0 ≤ zCoord t + 1 := by
    rw [h]
    exact div_nonneg (by nlinarith [sq_nonneg t]) (le_of_lt (denom_pos t))
  linarith

/-- The relaxed-minus-tight value gap equals `(t-1)^2/(t^2+1)`. -/
theorem precisionShift_eq (t : ℚ) : (1 : ℚ) - xCoord t = precisionShift t := by
  unfold precisionShift xCoord denom
  have hne : t ^ 2 + 1 ≠ 0 := (denom_pos t).ne'
  field_simp
  ring

/-- Constraint violation of the maximizer exceeds the value gap by `2(t-1)/(t^2+1)`. -/
theorem violation_excess_eq (t : ℚ) :
    zCoord t - precisionShift t = 2 * (t - 1) / denom t := by
  unfold zCoord precisionShift denom
  have hne : t ^ 2 + 1 ≠ 0 := (denom_pos t).ne'
  field_simp
  ring

/-- For `t > 1` the value gap is positive. -/
theorem precisionShift_pos (t : ℚ) (ht : 1 < t) : 0 < precisionShift t := by
  unfold precisionShift denom
  exact div_pos (pow_pos (sub_pos.mpr ht) 2) (denom_pos t)

/-- For `t > 1` the maximizer's diagonal violation is strictly larger than the value gap. -/
theorem violation_gt_shift (t : ℚ) (ht : 1 < t) : precisionShift t < zCoord t := by
  have hpos : 0 < zCoord t - precisionShift t := by
    rw [violation_excess_eq]
    exact div_pos (by linarith) (denom_pos t)
  linarith

/-- Identity matrix. -/
def eye : Sym2 where
  a := 1
  b := 0
  c := 1

/-- Pauli `Z`. -/
def zee : Sym2 where
  a := 1
  b := 0
  c := -1

/-- Cost `C(t) = [[z, x], [x, -z]]`. -/
def cost (t : ℚ) : Sym2 where
  a := zCoord t
  b := xCoord t
  c := -zCoord t

/-- Tight-budget primal, the projector onto `|+⟩`. -/
def tightPrimal : Sym2 where
  a := 1 / 2
  b := 1 / 2
  c := 1 / 2

/-- Relaxed-budget primal, the `+1` eigenstate of `C(t)`. -/
def relaxedPrimal (t : ℚ) : Sym2 where
  a := (1 + zCoord t) / 2
  b := xCoord t / 2
  c := (1 - zCoord t) / 2

/-- Dual slack of the tight program, `x I + z Z - C(t)`. -/
def tightSlack (t : ℚ) : Sym2 where
  a := xCoord t
  b := -xCoord t
  c := xCoord t

/-- Dual slack of the relaxed program, `I - C(t)`. -/
def relaxedSlack (t : ℚ) : Sym2 where
  a := 1 - zCoord t
  b := -xCoord t
  c := 1 + zCoord t

/-- Maximally mixed state. -/
def mixedState : Sym2 where
  a := 1 / 2
  b := 0
  c := 1 / 2

/-- The tight primal is a trace-one PSD state with exact diagonal constraint. -/
theorem tightPrimal_feasible : IsPsd tightPrimal ∧ inner eye tightPrimal = 1 ∧
    inner zee tightPrimal = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsPsd tightPrimal
    norm_num
  · unfold inner eye tightPrimal
    norm_num
  · unfold inner zee tightPrimal
    norm_num

/-- The tight primal attains objective `x(t)`. -/
theorem tightPrimal_objective (t : ℚ) : inner (cost t) tightPrimal = xCoord t := by
  unfold inner cost tightPrimal
  ring

/-- The tight dual slack is PSD for every `t ≥ 0`. -/
theorem tightSlack_psd (t : ℚ) (ht : 0 ≤ t) : IsPsd (tightSlack t) := by
  unfold IsPsd tightSlack
  refine ⟨xCoord_nonneg t ht, xCoord_nonneg t ht, ?_⟩
  nlinarith [sq_nonneg (xCoord t)]

/-- Cost decomposes as `x I + z Z - S_tight`. -/
theorem cost_eq_tight_dual (t : ℚ) :
    cost t =
      vadd (vadd (zsmul (xCoord t) eye) (zsmul (zCoord t) zee))
        (zsmul (-1) (tightSlack t)) := by
  apply Sym2.ext_iff
  · unfold cost eye zee tightSlack vadd zsmul
    ring
  · unfold cost eye zee tightSlack vadd zsmul
    ring
  · unfold cost eye zee tightSlack vadd zsmul
    ring

/-- Every tight-feasible state has objective at most `x(t)`. -/
theorem tight_objective_le (t : ℚ) (ht : 0 ≤ t) (ρ : Sym2)
    (htr : inner eye ρ = 1) (hz : inner zee ρ = 0) (hρ : IsPsd ρ) :
    inner (cost t) ρ ≤ xCoord t := by
  have hS : 0 ≤ inner (tightSlack t) ρ := inner_nonneg (tightSlack_psd t ht) hρ
  rw [cost_eq_tight_dual]
  rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
  rw [htr, hz]
  have hrewrite :
      xCoord t * 1 + zCoord t * 0 + (-1) * inner (tightSlack t) ρ =
        xCoord t - inner (tightSlack t) ρ := by
    ring
  linarith

/-- The tight primal-dual pair has gap zero, so `x(t)` is optimal. -/
theorem tight_gap_zero (t : ℚ) (ht : 0 ≤ t) :
    inner (cost t) tightPrimal = xCoord t ∧
      inner (cost t) tightPrimal ≤ xCoord t := by
  refine ⟨tightPrimal_objective t, ?_⟩
  exact tight_objective_le t ht tightPrimal (tightPrimal_feasible.2.1) (tightPrimal_feasible.2.2)
    tightPrimal_feasible.1

/-- The relaxed primal is PSD and trace one for every `t ≥ 1`, with diagonal readout `z(t)`. -/
theorem relaxedPrimal_feasible (t : ℚ) (ht : 1 ≤ t) :
    IsPsd (relaxedPrimal t) ∧ inner eye (relaxedPrimal t) = 1 ∧
      inner zee (relaxedPrimal t) = zCoord t := by
  refine ⟨?_, ?_, ?_⟩
  · have hz : 0 ≤ zCoord t := zCoord_nonneg t ht
    have hx2 : xCoord t ^ 2 = (1 - zCoord t ^ 2) := by
      have hs := sphere_identity t
      linarith
    unfold IsPsd relaxedPrimal
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · have hz1 : zCoord t ≤ 1 := zCoord_le_one t
      linarith
    · have hdiv : (xCoord t / 2) ^ 2 ≤ ((1 + zCoord t) / 2) * ((1 - zCoord t) / 2) := by
        have hleft : (xCoord t / 2) ^ 2 = xCoord t ^ 2 / 4 := by ring
        have hright :
            ((1 + zCoord t) / 2) * ((1 - zCoord t) / 2) = (1 - zCoord t ^ 2) / 4 := by
          ring
        rw [hleft, hright, hx2]
      exact hdiv
  · unfold inner eye relaxedPrimal
    ring
  · unfold inner zee relaxedPrimal
    ring

/-- The relaxed primal attains objective `1`. -/
theorem relaxedPrimal_objective (t : ℚ) : inner (cost t) (relaxedPrimal t) = 1 := by
  unfold inner cost relaxedPrimal
  have hs := sphere_identity t
  have hrewrite :
      zCoord t * ((1 + zCoord t) / 2) + -zCoord t * ((1 - zCoord t) / 2) +
          2 * (xCoord t * (xCoord t / 2)) =
        xCoord t ^ 2 + zCoord t ^ 2 := by
    ring
  linarith

/-- The relaxed dual slack `I - C(t)` is PSD for every `t`. -/
theorem relaxedSlack_psd (t : ℚ) : IsPsd (relaxedSlack t) := by
  have hx2 : xCoord t ^ 2 = 1 - zCoord t ^ 2 := by
    have hs := sphere_identity t
    linarith
  have hz1 : zCoord t ≤ 1 := zCoord_le_one t
  have hz0 : -1 ≤ zCoord t := zCoord_ge_neg_one t
  unfold IsPsd relaxedSlack
  refine ⟨by linarith, by linarith, ?_⟩
  have hdet : (-xCoord t) ^ 2 ≤ (1 - zCoord t) * (1 + zCoord t) := by
    have hleft : (-xCoord t) ^ 2 = xCoord t ^ 2 := by ring
    have hright : (1 - zCoord t) * (1 + zCoord t) = 1 - zCoord t ^ 2 := by ring
    linarith
  exact hdet

/-- Cost decomposes as `I - S_relaxed`. -/
theorem cost_eq_relaxed_dual (t : ℚ) :
    cost t = vadd eye (zsmul (-1) (relaxedSlack t)) := by
  apply Sym2.ext_iff
  · unfold cost eye relaxedSlack vadd zsmul
    ring
  · unfold cost eye relaxedSlack vadd zsmul
    ring
  · unfold cost eye relaxedSlack vadd zsmul
    ring

/-- Every trace-one PSD state has objective at most `1`. -/
theorem state_objective_le_one (t : ℚ) (ρ : Sym2) (htr : inner eye ρ = 1) (hρ : IsPsd ρ) :
    inner (cost t) ρ ≤ 1 := by
  have hS : 0 ≤ inner (relaxedSlack t) ρ := inner_nonneg (relaxedSlack_psd t) hρ
  rw [cost_eq_relaxed_dual]
  rw [inner_add_left, inner_smul_left, htr]
  have hrewrite : (1 : ℚ) + (-1) * inner (relaxedSlack t) ρ = 1 - inner (relaxedSlack t) ρ := by
    ring
  linarith

/-- At budget `z(t)` the relaxed pair has gap zero, so the value is `1`. -/
theorem relaxed_gap_zero (t : ℚ) (ht : 1 ≤ t) :
    inner zee (relaxedPrimal t) = zCoord t ∧
      inner (cost t) (relaxedPrimal t) = 1 ∧
      inner (cost t) (relaxedPrimal t) ≤ 1 := by
  refine ⟨(relaxedPrimal_feasible t ht).2.2, relaxedPrimal_objective t, ?_⟩
  exact state_objective_le_one t (relaxedPrimal t) (relaxedPrimal_feasible t ht).2.1
    (relaxedPrimal_feasible t ht).1

/-- The maximally mixed state is tight-feasible and has optimization deficit `x(t)`. -/
theorem mixed_optimization_error (t : ℚ) :
    IsPsd mixedState ∧ inner eye mixedState = 1 ∧ inner zee mixedState = 0 ∧
      inner (cost t) mixedState = 0 ∧
      xCoord t - inner (cost t) mixedState = xCoord t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold IsPsd mixedState
    norm_num
  · unfold inner eye mixedState
    norm_num
  · unfold inner zee mixedState
    norm_num
  · unfold inner cost mixedState
    ring
  · unfold inner cost mixedState
    ring

/-- Sample `t = 2`: tight value `4/5`, relaxed value `1`, shift `1/5`, violation `3/5`. -/
theorem family_two_values :
    xCoord 2 = 4 / 5 ∧ zCoord 2 = 3 / 5 ∧ precisionShift 2 = 1 / 5 := by
  unfold xCoord zCoord precisionShift denom
  norm_num

/-- At `t = 2` the mixed-state optimization deficit exceeds the precision shift. -/
theorem family_two_opt_exceeds_precision : precisionShift 2 < xCoord 2 := by
  unfold precisionShift xCoord denom
  norm_num

/-- Sample `t = 4`: tight value `8/17`, shift `9/17`, violation `15/17`. -/
theorem family_four_values :
    xCoord 4 = 8 / 17 ∧ zCoord 4 = 15 / 17 ∧ precisionShift 4 = 9 / 17 := by
  unfold xCoord zCoord precisionShift denom
  norm_num

/-- At `t = 4` the precision shift exceeds the mixed-state optimization deficit. -/
theorem family_four_precision_exceeds_opt : xCoord 4 < precisionShift 4 := by
  unfold xCoord precisionShift denom
  norm_num

/-- The two error quantities differ on both checked samples. -/
theorem family_errors_distinct :
    precisionShift 2 ≠ xCoord 2 ∧ precisionShift 4 ≠ xCoord 4 ∧
      zCoord 2 ≠ precisionShift 2 ∧ zCoord 4 ≠ precisionShift 4 := by
  unfold precisionShift xCoord zCoord denom
  norm_num

/-- Certified value of `C(t)` at diagonal budget `z(s)`. -/
def budgetValue (s t : ℚ) : ℚ :=
  xCoord t * xCoord s + zCoord t * zCoord s

/-- Dual multiplier of the identity at budget `z(s)`. -/
def budgetScale (s t : ℚ) : ℚ :=
  xCoord t / xCoord s

/-- Nonnegative multiplier of the binding diagonal constraint. -/
def budgetMultiplier (s t : ℚ) : ℚ :=
  zCoord t - budgetScale s t * zCoord s

/-- Dual slack `scale · (I - x(s) X - z(s) Z)`. -/
def budgetSlack (s t : ℚ) : Sym2 where
  a := budgetScale s t * (1 - zCoord s)
  b := -(budgetScale s t * xCoord s)
  c := budgetScale s t * (1 + zCoord s)

/-- The transverse coordinate is positive for every positive parameter. -/
theorem xCoord_pos (t : ℚ) (ht : 0 < t) : 0 < xCoord t := by
  unfold xCoord denom
  exact div_pos (by linarith) (denom_pos t)

/-- The transverse coordinate is nonzero for every nonzero parameter. -/
theorem xCoord_ne_zero (t : ℚ) (ht : t ≠ 0) : xCoord t ≠ 0 := by
  unfold xCoord denom
  rw [div_ne_zero_iff]
  exact ⟨mul_ne_zero (by norm_num) ht, (denom_pos t).ne'⟩

/-- Identity weight at a positive parameter is nonnegative when `t ≥ 0`. -/
theorem budgetScale_nonneg (s t : ℚ) (hs : 0 < s) (ht : 0 ≤ t) : 0 ≤ budgetScale s t := by
  unfold budgetScale
  exact div_nonneg (xCoord_nonneg t ht) (le_of_lt (xCoord_pos s hs))

/-- Closed form of the diagonal multiplier. -/
theorem budgetMultiplier_formula (s t : ℚ) (hs : s ≠ 0) :
    budgetMultiplier s t = (t - s) * (s * t + 1) / (s * denom t) := by
  unfold budgetMultiplier budgetScale xCoord zCoord denom
  have hsd : s ^ 2 + 1 ≠ 0 := (denom_pos s).ne'
  have htd : t ^ 2 + 1 ≠ 0 := (denom_pos t).ne'
  field_simp
  ring

/-- The diagonal multiplier is nonnegative for `0 < s ≤ t`. -/
theorem budgetMultiplier_nonneg (s t : ℚ) (hs : 0 < s) (hst : s ≤ t) :
    0 ≤ budgetMultiplier s t := by
  rw [budgetMultiplier_formula s t hs.ne']
  refine div_nonneg ?_ ?_
  · have hts : 0 ≤ t - s := by linarith
    have hst1 : 0 ≤ s * t + 1 := by nlinarith
    exact mul_nonneg hts hst1
  · exact le_of_lt (mul_pos hs (denom_pos t))

/-- Dual objective matches `x(t) x(s) + z(t) z(s)`. -/
theorem budget_dual_objective (s t : ℚ) (hs : s ≠ 0) :
    budgetScale s t + budgetMultiplier s t * zCoord s = budgetValue s t := by
  have hx : xCoord s ≠ 0 := xCoord_ne_zero s hs
  have hx2 : xCoord s ^ 2 = 1 - zCoord s ^ 2 := by
    have hsphere := sphere_identity s
    linarith
  unfold budgetMultiplier budgetScale budgetValue
  calc
    xCoord t / xCoord s + (zCoord t - xCoord t / xCoord s * zCoord s) * zCoord s
        = xCoord t / xCoord s * (1 - zCoord s ^ 2) + zCoord t * zCoord s := by ring
    _ = xCoord t / xCoord s * xCoord s ^ 2 + zCoord t * zCoord s := by rw [← hx2]
    _ = xCoord t / xCoord s * (xCoord s * xCoord s) + zCoord t * zCoord s := by rw [pow_two]
    _ = xCoord t * xCoord s + zCoord t * zCoord s := by
      rw [← mul_assoc, div_mul_cancel₀ _ hx]

/-- The budget state for parameter `s` attains `budgetValue s t` on cost `C(t)`. -/
theorem budget_primal_objective (s t : ℚ) :
    inner (cost t) (relaxedPrimal s) = budgetValue s t := by
  unfold inner cost relaxedPrimal budgetValue
  ring

/-- The intermediate slack is PSD for `s > 0` and `t ≥ 0`. -/
theorem budgetSlack_psd (s t : ℚ) (hs : 0 < s) (ht : 0 ≤ t) : IsPsd (budgetSlack s t) := by
  have hscale : 0 ≤ budgetScale s t := budgetScale_nonneg s t hs ht
  have hx2 : xCoord s ^ 2 = 1 - zCoord s ^ 2 := by
    have hsphere := sphere_identity s
    linarith
  have hz1 : zCoord s ≤ 1 := zCoord_le_one s
  have hz0 : -1 ≤ zCoord s := zCoord_ge_neg_one s
  dsimp [IsPsd, budgetSlack]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [hscale, hz1]
  · nlinarith [hscale, hz0]
  · have hleft : (-(budgetScale s t * xCoord s)) ^ 2 =
        budgetScale s t ^ 2 * xCoord s ^ 2 := by ring
    have hright : (budgetScale s t * (1 - zCoord s)) * (budgetScale s t * (1 + zCoord s)) =
        budgetScale s t ^ 2 * (1 - zCoord s ^ 2) := by ring
    rw [hleft, hright, hx2]

/-- Cost decomposes through the intermediate dual slack. -/
theorem cost_eq_budget_dual (s t : ℚ) (hs : s ≠ 0) :
    cost t =
      vadd (vadd (zsmul (budgetScale s t) eye) (zsmul (budgetMultiplier s t) zee))
        (zsmul (-1) (budgetSlack s t)) := by
  have hx : xCoord s ≠ 0 := xCoord_ne_zero s hs
  have hcancel : (xCoord t / xCoord s) * xCoord s = xCoord t := div_mul_cancel₀ _ hx
  apply Sym2.ext_iff
  · dsimp [cost, vadd, zsmul, eye, zee, budgetSlack, budgetMultiplier]
    ring
  · dsimp [cost, vadd, zsmul, eye, zee, budgetSlack, budgetScale]
    linarith [hcancel]
  · dsimp [cost, vadd, zsmul, eye, zee, budgetSlack, budgetMultiplier]
    ring

/-- Every trace-one PSD state with `⟨Z, ρ⟩ ≤ z(s)` has objective at most `budgetValue`. -/
theorem budget_objective_le (s t : ℚ) (hs : 0 < s) (ht : 0 ≤ t) (hst : s ≤ t) (ρ : Sym2)
    (htr : inner eye ρ = 1) (hz : inner zee ρ ≤ zCoord s) (hρ : IsPsd ρ) :
    inner (cost t) ρ ≤ budgetValue s t := by
  have hS : 0 ≤ inner (budgetSlack s t) ρ := inner_nonneg (budgetSlack_psd s t hs ht) hρ
  have hmult : 0 ≤ budgetMultiplier s t := budgetMultiplier_nonneg s t hs hst
  have hprod : budgetMultiplier s t * inner zee ρ ≤ budgetMultiplier s t * zCoord s :=
    mul_le_mul_of_nonneg_left hz hmult
  have hdual : budgetScale s t + budgetMultiplier s t * zCoord s = budgetValue s t :=
    budget_dual_objective s t hs.ne'
  rw [cost_eq_budget_dual s t hs.ne']
  rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, htr]
  have hrewrite :
      budgetScale s t * 1 + budgetMultiplier s t * inner zee ρ +
          (-1) * inner (budgetSlack s t) ρ =
        budgetScale s t + budgetMultiplier s t * inner zee ρ - inner (budgetSlack s t) ρ := by
    ring
  linarith

/-- At budget `z(s)` the primal-dual gap for cost `C(t)` is zero. -/
theorem budget_gap_zero (s t : ℚ) (hs : 1 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t) :
    inner zee (relaxedPrimal s) = zCoord s ∧
      inner (cost t) (relaxedPrimal s) = budgetValue s t ∧
      inner (cost t) (relaxedPrimal s) ≤ budgetValue s t := by
  have hs0 : 0 < s := by linarith
  refine ⟨(relaxedPrimal_feasible s hs).2.2, budget_primal_objective s t, ?_⟩
  exact budget_objective_le s t hs0 ht hst (relaxedPrimal s)
    (relaxedPrimal_feasible s hs).2.1 (le_of_eq (relaxedPrimal_feasible s hs).2.2)
    (relaxedPrimal_feasible s hs).1

/-- Fixed cost `C(4)` at budgets `z(1)=0`, `z(2)=3/5` and `z(4)`. -/
theorem budget_chain_four :
    budgetValue 1 4 = 8 / 17 ∧ budgetValue 2 4 = 77 / 85 ∧ budgetValue 4 4 = 1 ∧
      budgetValue 1 4 < budgetValue 2 4 ∧ budgetValue 2 4 < budgetValue 4 4 := by
  unfold budgetValue xCoord zCoord denom
  norm_num

/-- At the middle budget the readout excess and the value excess are different rationals. -/
theorem middle_budget_errors_distinct :
    zCoord 4 - zCoord 2 = 24 / 85 ∧ (1 : ℚ) - budgetValue 2 4 = 8 / 85 ∧
      zCoord 4 - zCoord 2 ≠ (1 : ℚ) - budgetValue 2 4 := by
  have hz : zCoord 4 - zCoord 2 = 24 / 85 := by
    unfold zCoord denom
    norm_num
  have hv : (1 : ℚ) - budgetValue 2 4 = 8 / 85 := by
    unfold budgetValue xCoord zCoord denom
    norm_num
  refine ⟨hz, hv, ?_⟩
  rw [hz, hv]
  norm_num

/-- The mixed state is feasible for the middle budget and its deficit is the certified value. -/
theorem middle_mixed_deficit :
    inner zee mixedState = 0 ∧
      budgetValue 2 4 - inner (cost 4) mixedState = 77 / 85 := by
  have hz : inner zee mixedState = 0 := (mixed_optimization_error 4).2.2.1
  have hobj : inner (cost 4) mixedState = 0 := (mixed_optimization_error 4).2.2.2.1
  refine ⟨hz, ?_⟩
  rw [hobj]
  unfold budgetValue xCoord zCoord denom
  norm_num

/-- Diagonal readout of the top eigenstate above the budget `z(s)`. -/
def readoutExcess (s t : ℚ) : ℚ :=
  zCoord t - zCoord s

/-- Objective of the top eigenstate above the certified value at budget `z(s)`. -/
def valueExcess (s t : ℚ) : ℚ :=
  1 - budgetValue s t

/-- Closed form of the diagonal readout excess. -/
theorem readoutExcess_formula (s t : ℚ) :
    readoutExcess s t = 2 * (t - s) * (t + s) / (denom s * denom t) := by
  unfold readoutExcess zCoord denom
  have hsd : s ^ 2 + 1 ≠ 0 := (denom_pos s).ne'
  have htd : t ^ 2 + 1 ≠ 0 := (denom_pos t).ne'
  field_simp
  ring

/-- Closed form of the objective excess. -/
theorem valueExcess_formula (s t : ℚ) :
    valueExcess s t = 2 * (t - s) ^ 2 / (denom s * denom t) := by
  unfold valueExcess budgetValue xCoord zCoord denom
  have hsd : s ^ 2 + 1 ≠ 0 := (denom_pos s).ne'
  have htd : t ^ 2 + 1 ≠ 0 := (denom_pos t).ne'
  field_simp
  ring

/-- The readout excess exceeds the objective excess by `4 s (t - s) / D`. -/
theorem excess_gap_formula (s t : ℚ) :
    readoutExcess s t - valueExcess s t =
      4 * s * (t - s) / (denom s * denom t) := by
  rw [readoutExcess_formula, valueExcess_formula]
  have hsd : denom s ≠ 0 := (denom_pos s).ne'
  have htd : denom t ≠ 0 := (denom_pos t).ne'
  field_simp
  ring

/-- For `0 < s < t` the diagonal readout excess is the larger rational. -/
theorem readout_exceeds_value (s t : ℚ) (hs : 0 < s) (hst : s < t) :
    valueExcess s t < readoutExcess s t := by
  have hgap := excess_gap_formula s t
  have hpos : 0 < 4 * s * (t - s) / (denom s * denom t) :=
    div_pos (by nlinarith) (mul_pos (denom_pos s) (denom_pos t))
  linarith

/-- On `C(4)` at budget `z(2)` the two excesses differ by `16/85`. -/
theorem middle_excess_gap :
    readoutExcess 2 4 = 24 / 85 ∧ valueExcess 2 4 = 8 / 85 ∧
      readoutExcess 2 4 - valueExcess 2 4 = 16 / 85 := by
  have hr : readoutExcess 2 4 = 24 / 85 := by
    rw [readoutExcess_formula]
    unfold denom
    norm_num
  have hv : valueExcess 2 4 = 8 / 85 := by
    rw [valueExcess_formula]
    unfold denom
    norm_num
  refine ⟨hr, hv, ?_⟩
  rw [hr, hv]
  norm_num

end QuantumAlgorithmResearch.StructuredSdpPrecision
