import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianExponentialControls
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingHighTemperatureScalars

/-!
# Centered Gaussian remainder and its quadratic envelope

Scalar integrability and explicit bounds for the centered remainder
`r (t) = exp (κ * |t|) - 1 - κ * |t|` under the actual DLL proposal measure
`dllProposalMeasure β` (variance `β ^ 2 / 4`, all real `β` including `β = 0`),
together with the aggregate quantity `etaCentered β κ = 2 * √2 * (exp (β ^ 2 * κ ^ 2 / 8) - 1)`
and a genuinely quadratic envelope for it.

Main results:

* `gaussianCenteredRemainder_nonneg`: `r ≥ 0` pointwise (from `1 + u ≤ exp u`).
* `gaussianCenteredRemainder_le_pair`: the pointwise inequality
  `r (t) ≤ exp (κ * t) + exp (-κ * t) - 2`, from `1 - u ≤ exp (-u)` with
  `u = κ * t`; no error function is involved.
* `gaussianCenteredRemainder_integrable`, `integral_gaussianCenteredRemainder_le`:
  `r` is integrable and `∫ r ≤ 2 * (exp (β ^ 2 * κ ^ 2 / 8) - 1)`, using only the
  exact signed exponential moments `integral_dllProposal_exp`.
* `dllProposal_abs_integrable`: `|t|` is integrable, dominated by `exp |t| - 1`.
* `etaCentered_nonneg`, `etaCentered_le_quadratic`: `η ≥ 0`, and on the explicit
  small window `|β| * |κ| ≤ 1` one has `η ≤ (2 * √2 / 7) * β ^ 2 * κ ^ 2`, a
  genuine quadratic envelope (from `exp x ≤ 1 / (1 - x)` for `0 ≤ x < 1`).
* `etaCentered_noncommuting_le`, `etaCentered_noncommuting_le_cap`: the same
  envelope instantiated at `κ = noncommutingPauliSharpRate β K k` on the existing
  explicit window `|β| * k * K ≤ 1 / 100`, where `|β| * κ ≤ 1 / 32`, giving also
  the absolute rational cap `η ≤ (2 * √2 / 7) * (1 / 32) ^ 2`.
-/

open MeasureTheory ProbabilityTheory

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The centered nonnegative remainder `r (t) = exp (κ * |t|) - 1 - κ * |t|`. -/
noncomputable def gaussianCenteredRemainder (κ t : ℝ) : ℝ :=
  Real.exp (κ * |t|) - 1 - κ * |t|

/-- The aggregate centered remainder bound
`η = 2 * √2 * (exp (β ^ 2 * κ ^ 2 / 8) - 1)`; nonnegative and, on the small
window `|β| * |κ| ≤ 1`, genuinely quadratic in `(β * κ) ^ 2`. -/
noncomputable def etaCentered (β κ : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (Real.exp (β ^ 2 * κ ^ 2 / 8) - 1)

/-! ### Pointwise properties of the centered remainder -/

private lemma gaussianCenteredRemainder_nonneg (κ t : ℝ) :
    0 ≤ gaussianCenteredRemainder κ t := by
  have h := Real.add_one_le_exp (κ * |t|)
  unfold gaussianCenteredRemainder
  linarith

/-- The key pointwise inequality: the centered remainder is dominated by the
exact signed exponential pair `exp (κ * t) + exp (-κ * t) - 2`. The proof is a
sign split on `t`, using `1 - u ≤ exp (-u)` (as `Real.one_sub_le_exp_neg`) and
`1 + u ≤ exp u`; it holds for every real `κ`. -/
private lemma gaussianCenteredRemainder_le_pair (κ t : ℝ) :
    gaussianCenteredRemainder κ t ≤ Real.exp (κ * t) + Real.exp (-κ * t) - 2 := by
  rcases le_or_gt 0 t with ht | ht
  · unfold gaussianCenteredRemainder
    rw [abs_of_nonneg ht]
    have h := Real.one_sub_le_exp_neg (κ * t)
    have h2 : Real.exp (-κ * t) = Real.exp (-(κ * t)) := by congr 1; ring
    rw [h2]
    linarith
  · unfold gaussianCenteredRemainder
    rw [abs_of_neg ht, mul_neg]
    have h := Real.add_one_le_exp (κ * t)
    have h2 : Real.exp (-κ * t) = Real.exp (-(κ * t)) := by congr 1; ring
    rw [h2]
    linarith

private lemma integrable_signed_pair (β κ : ℝ) :
    Integrable (fun t => Real.exp (κ * t) + Real.exp (-κ * t) - 2)
      (dllProposalMeasure β) := by
  refine Integrable.sub
    ((dllProposal_exp_integrable β κ).add (dllProposal_exp_integrable β (-κ)))
    (integrable_const 2) |>.congr
    (Filter.Eventually.of_forall fun t => by simp [Pi.add_apply, Pi.sub_apply])

private lemma integral_signed_pair (β κ : ℝ) :
    ∫ t, Real.exp (κ * t) + Real.exp (-κ * t) - 2 ∂dllProposalMeasure β
      = 2 * (Real.exp (β ^ 2 * κ ^ 2 / 8) - 1) := by
  have hi1 : Integrable (fun t => Real.exp (κ * t)) (dllProposalMeasure β) :=
    dllProposal_exp_integrable β κ
  have hi2 : Integrable (fun t => Real.exp (-κ * t)) (dllProposalMeasure β) :=
    dllProposal_exp_integrable β (-κ)
  have e1 := integral_dllProposal_exp β κ
  have e2 := integral_dllProposal_exp β (-κ)
  have hB : Real.exp (β ^ 2 * (-κ) ^ 2 / 8) = Real.exp (β ^ 2 * κ ^ 2 / 8) := by
    congr 1; ring
  calc ∫ t, Real.exp (κ * t) + Real.exp (-κ * t) - 2 ∂dllProposalMeasure β
      = (∫ t, Real.exp (κ * t) + Real.exp (-κ * t) ∂dllProposalMeasure β)
          - ∫ _t, (2 : ℝ) ∂dllProposalMeasure β := by
        simpa only [Pi.add_apply, Pi.sub_apply] using
          integral_sub (hi1.add hi2) (integrable_const 2)
    _ = (∫ t, Real.exp (κ * t) ∂dllProposalMeasure β
          + ∫ t, Real.exp (-κ * t) ∂dllProposalMeasure β)
          - ∫ _t, (2 : ℝ) ∂dllProposalMeasure β := by
        rw [integral_add hi1 hi2]
    _ = 2 * (Real.exp (β ^ 2 * κ ^ 2 / 8) - 1) := by
        rw [e1, e2, integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul, hB]
        ring

/-! ### Integrability and the integral bound -/

/-- The centered remainder `exp (κ * |t|) - 1 - κ * |t|` is integrable against
the actual proposal measure for every real `β` (including `0`) and `κ`. -/
theorem gaussianCenteredRemainder_integrable (β κ : ℝ) :
    Integrable (fun t => gaussianCenteredRemainder κ t) (dllProposalMeasure β) := by
  refine Integrable.mono' (integrable_signed_pair β κ) ?_ ?_
  · exact Continuous.aestronglyMeasurable
      (by unfold gaussianCenteredRemainder; fun_prop)
  · exact Filter.Eventually.of_forall fun t =>
      (abs_of_nonneg (gaussianCenteredRemainder_nonneg κ t)).trans_le
        (gaussianCenteredRemainder_le_pair κ t)

/-- The centered remainder is nonnegative on average. -/
theorem integral_gaussianCenteredRemainder_nonneg (β κ : ℝ) :
    0 ≤ ∫ t, gaussianCenteredRemainder κ t ∂dllProposalMeasure β :=
  integral_nonneg fun t => gaussianCenteredRemainder_nonneg κ t

/-- The centered remainder has integral at most
`2 * (exp (β ^ 2 * κ ^ 2 / 8) - 1)`, a bound vanishing at `β = 0` and `κ = 0`.
Only the exact signed exponential moments of `dllProposalMeasure β` enter; no
error function is required. -/
theorem integral_gaussianCenteredRemainder_le (β κ : ℝ) :
    ∫ t, gaussianCenteredRemainder κ t ∂dllProposalMeasure β
      ≤ 2 * (Real.exp (β ^ 2 * κ ^ 2 / 8) - 1) := by
  refine le_trans (integral_mono_ae (gaussianCenteredRemainder_integrable β κ)
    (integrable_signed_pair β κ) (Filter.Eventually.of_forall fun t =>
      gaussianCenteredRemainder_le_pair κ t)) ?_
  exact (integral_signed_pair β κ).le

/-! ### Absolute first moment -/

/-- `|t|` is integrable against the actual proposal measure (including the
degenerate `β = 0` Dirac case), dominated pointwise by `exp |t| - 1`. -/
theorem dllProposal_abs_integrable (β : ℝ) :
    Integrable (fun t => |t|) (dllProposalMeasure β) := by
  have hint : Integrable (fun t => Real.exp (1 * |t|) - (1 : ℝ)) (dllProposalMeasure β) :=
    (dllProposal_exp_abs_integrable β 1).sub (integrable_const 1)
  refine Integrable.mono' hint ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact Filter.Eventually.of_forall fun t =>
      (abs_of_nonneg (abs_nonneg t)).trans_le (by
        have h := Real.add_one_le_exp (1 * |t|)
        linarith)

/-! ### The aggregate quantity and its quadratic envelope -/

/-- `etaCentered` is nonnegative for all `β, κ`. -/
theorem etaCentered_nonneg (β κ : ℝ) : 0 ≤ etaCentered β κ := by
  have h := Real.one_le_exp (by positivity : (0 : ℝ) ≤ β ^ 2 * κ ^ 2 / 8)
  unfold etaCentered
  positivity

private lemma exp_sub_one_le_div (x : ℝ) (h1 : 0 ≤ x) (h2 : x < 1) :
    Real.exp x - 1 ≤ x / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have he := Real.exp_bound_div_one_sub_of_interval h1 h2
  rw [le_div_iff₀ hpos]
  have hm : Real.exp x * (1 - x) ≤ 1 :=
    (mul_le_mul_of_nonneg_right he hpos.le).trans_eq
      (div_mul_cancel₀ _ (ne_of_gt hpos))
  nlinarith [hm]

/-- On the unit window `0 ≤ a ≤ 1`, `exp (a ^ 2 / 8) - 1 ≤ a ^ 2 / 7`, from
`exp x - 1 ≤ x / (1 - x)` with `x = a ^ 2 / 8 ≤ 1 / 8`. -/
private lemma exp_sub_one_le_seventh (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1) :
    Real.exp (a ^ 2 / 8) - 1 ≤ a ^ 2 / 7 := by
  have hx : 0 ≤ a ^ 2 / 8 := by positivity
  have hx1 : a ^ 2 / 8 < 1 := by nlinarith
  have h1 := exp_sub_one_le_div (a ^ 2 / 8) hx hx1
  have hpos : 0 < 1 - a ^ 2 / 8 := by linarith
  have hsq : a ^ 2 ≤ 1 := by nlinarith
  refine le_trans h1 ?_
  rw [div_le_iff₀ hpos]
  nlinarith [hsq]

/-- Genuinely quadratic envelope: on the explicit small domain `|β| * |κ| ≤ 1`,
`etaCentered β κ ≤ (2 * √2 / 7) * β ^ 2 * κ ^ 2`. -/
theorem etaCentered_le_quadratic (β κ : ℝ) (h : |β| * |κ| ≤ 1) :
    etaCentered β κ ≤ (2 * Real.sqrt 2 / 7) * β ^ 2 * κ ^ 2 := by
  have ha0 : 0 ≤ |β| * |κ| := by positivity
  have hk := exp_sub_one_le_seventh (|β| * |κ|) ha0 h
  have hconv : (|β| * |κ|) ^ 2 = β ^ 2 * κ ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
  rw [hconv] at hk
  unfold etaCentered
  have hform : (2 * Real.sqrt 2 / 7) * β ^ 2 * κ ^ 2
      = 2 * Real.sqrt 2 * (β ^ 2 * κ ^ 2 / 7) := by field_simp
  rw [hform]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

/-! ### Stretch: the noncommuting sharp rate window -/

/-- Quadratic envelope at the already proved local bare-gradient rate
`κ = noncommutingPauliSharpRate β K k` on the explicit formal window
`|β| * k * K ≤ 1 / 100` (where `|β| * κ ≤ 1 / 32 ≤ 1`). -/
theorem etaCentered_noncommuting_le (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    etaCentered β (noncommutingPauliSharpRate β K k)
      ≤ (2 * Real.sqrt 2 / 7) * β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 := by
  have ha := noncommutingPauliSharpRate_scaled_le_one_thirtysecond β K hK0 k hsmall
  have hκ : 0 ≤ noncommutingPauliSharpRate β K k :=
    noncommutingPauliSharpRate_nonneg β K k
  have habs : |β| * |noncommutingPauliSharpRate β K k| ≤ 1 := by
    rw [abs_of_nonneg hκ]; linarith
  exact etaCentered_le_quadratic β _ habs

/-- Absolute rational cap on the same window: since
`|β| * κ ≤ 1 / 32`, one has `η ≤ (2 * √2 / 7) * (1 / 32) ^ 2`. -/
theorem etaCentered_noncommuting_le_cap (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    etaCentered β (noncommutingPauliSharpRate β K k)
      ≤ (2 * Real.sqrt 2 / 7) * (1 / 32 : ℝ) ^ 2 := by
  have habs : |β| * noncommutingPauliSharpRate β K k ≤ 1 / 32 :=
    noncommutingPauliSharpRate_scaled_le_one_thirtysecond β K hK0 k hsmall
  have hq : β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
    have hs := pow_le_pow_left₀
      (mul_nonneg (abs_nonneg β) (noncommutingPauliSharpRate_nonneg β K k)) habs 2
    simpa only [mul_pow, sq_abs] using hs
  refine (etaCentered_noncommuting_le β K hK0 k hsmall).trans ?_
  have hmono := mul_le_mul_of_nonneg_left hq
    (show (0 : ℝ) ≤ 2 * Real.sqrt 2 / 7 by positivity)
  linarith

end QuantumAlgorithmResearch.GibbsParentHamiltonian
