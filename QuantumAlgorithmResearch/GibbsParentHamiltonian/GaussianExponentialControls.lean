module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianProposal
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Real exponential controls for the actual DLL proposal measure

Scalar integrability and exact integral bounds for `dllProposalMeasure β`
(the actual proposal measure, of variance `β ^ 2 / 4`), used later by
parent-relative estimates. All statements are generic real scalar facts
about this single measure; no matrix or Pauli structure is involved.

Main results:

* `integral_dllProposal_exp`: the exact integral `∫ t, exp (c * t)` equals
  `exp (β ^ 2 * c ^ 2 / 8)`, including the degenerate `β = 0` (Dirac) case.
* `integral_dllProposal_absDiff_sq_le`: the squared absolute-time deviation
  `(exp (c * |t|) - 1) ^ 2` is integrable with integral at most
  `2 * (exp (β ^ 2 * c ^ 2 / 2) - 1)`; this is a genuine `O((β * c) ^ 2)`
  quantity vanishing at `β = 0` or `c = 0`, with no nonzero baseline.
* `integral_dllProposal_absCentered_le`: the centered nonnegative remainder
  `exp (c * |t|) - 1 - c * |t|` is integrable with integral at most
  `2 * (exp (β ^ 2 * c ^ 2 / 8) - 1)`, again vanishing at the endpoints.
* `integral_dllProposal_exp_abs_le`: optional absolute-time control.
-/

open MeasureTheory ProbabilityTheory

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-! ### The plain exponential integral -/

/-- The plain exponential is integrable against the actual proposal measure,
for every `β` (including `β = 0`) and every real rate `c`. -/
theorem dllProposal_exp_integrable (β c : ℝ) :
    Integrable (fun t => Real.exp (c * t)) (dllProposalMeasure β) := by
  unfold dllProposalMeasure
  exact integrable_exp_mul_gaussianReal c

/-- Exact value of the plain exponential integral against the actual proposal
measure of variance `β ^ 2 / 4`; the `β = 0` endpoint is the Dirac value
`exp (c * 0) = 1`. -/
theorem integral_dllProposal_exp (β c : ℝ) :
    ∫ t, Real.exp (c * t) ∂dllProposalMeasure β = Real.exp (β ^ 2 * c ^ 2 / 8) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := NNReal.mk (β ^ 2 / 4) (by positivity))) c
  simp only [mgf, id_eq] at h
  unfold dllProposalMeasure
  rw [h]
  congr 1
  norm_num
  show (β ^ 2 / 4 : ℝ) * c ^ 2 / 2 = β ^ 2 * c ^ 2 / 8
  ring

/-! ### Pointwise absolute-time controls -/

private lemma exp_abs_sub_one_sq_le (c : ℝ) (hc : 0 ≤ c) (t : ℝ) :
    (Real.exp (c * |t|) - 1) ^ 2
      ≤ (Real.exp (c * t) - Real.exp (-(c * t))) ^ 2 := by
  have hone : (1 : ℝ) ≤ Real.exp (c * |t|) := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact mul_nonneg hc (abs_nonneg t)
  have hnonneg : 0 ≤ Real.exp (c * |t|) - 1 := sub_nonneg.mpr hone
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have hpos : (1 : ℝ) ≤ Real.exp (c * t) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact mul_nonneg hc ht
    have h1 : Real.exp (-(c * t)) ≤ 1 := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      linarith [mul_nonneg hc ht]
    have h2 : Real.exp (-(c * t)) ≤ Real.exp (c * t) := by
      rw [Real.exp_le_exp]
      linarith [mul_nonneg hc ht]
    exact sq_le_sq' (by linarith) (by linarith)
  · rw [abs_of_neg ht, mul_neg]
    have h1 : Real.exp (c * t) ≤ 1 := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      nlinarith
    have hneg : (1 : ℝ) ≤ Real.exp (-(c * t)) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      nlinarith
    have ha : Real.exp (-(c * t)) - 1
        ≤ Real.exp (-(c * t)) - Real.exp (c * t) := by linarith
    have hsq := sq_le_sq'
      (b := Real.exp (-(c * t)) - Real.exp (c * t)) (by linarith) ha
    have hconv : (Real.exp (-(c * t)) - Real.exp (c * t)) ^ 2
        = (Real.exp (c * t) - Real.exp (-(c * t))) ^ 2 := by ring
    rw [hconv] at hsq
    exact hsq

private lemma exp_sub_exp_sq (c t : ℝ) :
    (Real.exp (c * t) - Real.exp (-(c * t))) ^ 2
      = Real.exp (2 * c * t) + Real.exp (-(2 * c) * t) - 2 := by
  have h1 : Real.exp (c * t) * Real.exp (c * t) = Real.exp (2 * c * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(c * t)) * Real.exp (-(c * t)) = Real.exp (-(2 * c) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (c * t) * Real.exp (-(c * t)) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [h3]

/-! ### Integrable dominating pairs and their exact integrals -/

private lemma integrable_exp_pair_two (β c : ℝ) :
    Integrable (fun t => Real.exp (2 * c * t) + Real.exp (-(2 * c) * t) - 2)
      (dllProposalMeasure β) := by
  refine (Integrable.sub
    ((dllProposal_exp_integrable β (2 * c)).add
      (dllProposal_exp_integrable β (-(2 * c)))) (integrable_const 2)).congr
    (Filter.Eventually.of_forall fun t => by simp [Pi.add_apply, Pi.sub_apply])

private lemma integral_exp_pair_two (β c : ℝ) :
    ∫ t, Real.exp (2 * c * t) + Real.exp (-(2 * c) * t) - 2 ∂dllProposalMeasure β
      = 2 * (Real.exp (β ^ 2 * c ^ 2 / 2) - 1) := by
  have hi1 : Integrable (fun t => Real.exp (2 * c * t)) (dllProposalMeasure β) :=
    dllProposal_exp_integrable β (2 * c)
  have hi2 : Integrable (fun t => Real.exp (-(2 * c) * t)) (dllProposalMeasure β) :=
    dllProposal_exp_integrable β (-(2 * c))
  have e1 := integral_dllProposal_exp β (2 * c)
  have e2 := integral_dllProposal_exp β (-(2 * c))
  have hA : Real.exp (β ^ 2 * (2 * c) ^ 2 / 8) = Real.exp (β ^ 2 * c ^ 2 / 2) := by
    congr 1; ring
  have hB : Real.exp (β ^ 2 * (-(2 * c)) ^ 2 / 8) = Real.exp (β ^ 2 * c ^ 2 / 2) := by
    congr 1; ring
  calc ∫ t, Real.exp (2 * c * t) + Real.exp (-(2 * c) * t) - 2 ∂dllProposalMeasure β
      = (∫ t, Real.exp (2 * c * t) + Real.exp (-(2 * c) * t) ∂dllProposalMeasure β)
          - ∫ _t, (2 : ℝ) ∂dllProposalMeasure β := by
        simpa only [Pi.add_apply, Pi.sub_apply] using
          integral_sub (hi1.add hi2) (integrable_const 2)
    _ = (∫ t, Real.exp (2 * c * t) ∂dllProposalMeasure β
          + ∫ t, Real.exp (-(2 * c) * t) ∂dllProposalMeasure β)
          - ∫ _t, (2 : ℝ) ∂dllProposalMeasure β := by
        rw [integral_add hi1 hi2]
    _ = 2 * (Real.exp (β ^ 2 * c ^ 2 / 2) - 1) := by
        rw [e1, e2, integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul, hA, hB]
        ring

private lemma integrable_exp_sum_one (β c : ℝ) :
    Integrable (fun t => Real.exp (c * t) + Real.exp (-c * t)) (dllProposalMeasure β) := by
  refine ((dllProposal_exp_integrable β c).add
    (dllProposal_exp_integrable β (-c))).congr
    (Filter.Eventually.of_forall fun t => by simp [Pi.add_apply])

private lemma integrable_exp_pair_one (β c : ℝ) :
    Integrable (fun t => Real.exp (c * t) + Real.exp (-c * t) - 2)
      (dllProposalMeasure β) := by
  refine ((dllProposal_exp_integrable β c).add
    (dllProposal_exp_integrable β (-c))).sub (integrable_const 2) |>.congr
    (Filter.Eventually.of_forall fun t => by simp [Pi.add_apply, Pi.sub_apply])

private lemma integral_exp_pair_one (β c : ℝ) :
    ∫ t, Real.exp (c * t) + Real.exp (-c * t) - 2 ∂dllProposalMeasure β
      = 2 * (Real.exp (β ^ 2 * c ^ 2 / 8) - 1) := by
  have hi1 : Integrable (fun t => Real.exp (c * t)) (dllProposalMeasure β) :=
    dllProposal_exp_integrable β c
  have hi2 : Integrable (fun t => Real.exp (-c * t)) (dllProposalMeasure β) :=
    dllProposal_exp_integrable β (-c)
  have e1 := integral_dllProposal_exp β c
  have e2 := integral_dllProposal_exp β (-c)
  have hB : Real.exp (β ^ 2 * (-c) ^ 2 / 8) = Real.exp (β ^ 2 * c ^ 2 / 8) := by
    congr 1; ring
  calc ∫ t, Real.exp (c * t) + Real.exp (-c * t) - 2 ∂dllProposalMeasure β
      = (∫ t, Real.exp (c * t) + Real.exp (-c * t) ∂dllProposalMeasure β)
          - ∫ _t, (2 : ℝ) ∂dllProposalMeasure β := by
        simpa only [Pi.add_apply, Pi.sub_apply] using
          integral_sub (hi1.add hi2) (integrable_const 2)
    _ = (∫ t, Real.exp (c * t) ∂dllProposalMeasure β
          + ∫ t, Real.exp (-c * t) ∂dllProposalMeasure β)
          - ∫ _t, (2 : ℝ) ∂dllProposalMeasure β := by
        rw [integral_add hi1 hi2]
    _ = 2 * (Real.exp (β ^ 2 * c ^ 2 / 8) - 1) := by
        rw [e1, e2, integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul, hB]
        ring

/-! ### The squared absolute-time deviation -/

/-- The squared absolute-time deviation `(exp (c * |t|) - 1) ^ 2` is integrable
against the actual proposal measure for `c ≥ 0`, dominated by the exact
pair `exp (2 * c * t) + exp (-2 * c * t) - 2`. -/
theorem dllProposal_absDiff_sq_integrable (β c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun t => (Real.exp (c * |t|) - 1) ^ 2) (dllProposalMeasure β) := by
  refine Integrable.mono' (integrable_exp_pair_two β c) ?_ ?_
  · exact Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun t => (Real.exp (c * |t|) - 1) ^ 2)
  · exact Filter.Eventually.of_forall fun t =>
      (abs_of_nonneg (sq_nonneg _)).trans_le
        ((exp_abs_sub_one_sq_le c hc t).trans_eq (exp_sub_exp_sq c t))

/-- The squared absolute-time deviation has integral at most
`2 * (exp (β ^ 2 * c ^ 2 / 2) - 1)`, a bound vanishing at `β = 0` and `c = 0`. -/
theorem integral_dllProposal_absDiff_sq_le (β c : ℝ) (hc : 0 ≤ c) :
    ∫ t, (Real.exp (c * |t|) - 1) ^ 2 ∂dllProposalMeasure β
      ≤ 2 * (Real.exp (β ^ 2 * c ^ 2 / 2) - 1) := by
  refine le_trans (integral_mono_ae (dllProposal_absDiff_sq_integrable β c hc)
    (integrable_exp_pair_two β c) (Filter.Eventually.of_forall fun t =>
      (exp_abs_sub_one_sq_le c hc t).trans_eq (exp_sub_exp_sq c t))) ?_
  exact (integral_exp_pair_two β c).le

/-! ### The centered absolute-time remainder -/

private lemma abs_exp_centered_nonneg (c t : ℝ) :
    0 ≤ Real.exp (c * |t|) - 1 - c * |t| := by
  have h := Real.add_one_le_exp (c * |t|)
  linarith

private lemma abs_exp_centered_le (c t : ℝ) :
    Real.exp (c * |t|) - 1 - c * |t|
      ≤ Real.exp (c * t) + Real.exp (-c * t) - 2 := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have h := Real.add_one_le_exp (-c * t)
    linarith
  · rw [abs_of_neg ht, mul_neg, neg_mul]
    have h := Real.add_one_le_exp (c * t)
    linarith

/-- The centered nonnegative remainder `exp (c * |t|) - 1 - c * |t|` is
integrable against the actual proposal measure; the pointwise bound holds
for every real `c`, in particular for `0 ≤ c`. -/
theorem dllProposal_absCentered_integrable (β c : ℝ) :
    Integrable (fun t => Real.exp (c * |t|) - 1 - c * |t|) (dllProposalMeasure β) := by
  refine Integrable.mono' (integrable_exp_pair_one β c) ?_ ?_
  · exact Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun t => Real.exp (c * |t|) - 1 - c * |t|)
  · exact Filter.Eventually.of_forall fun t =>
      (abs_of_nonneg (abs_exp_centered_nonneg c t)).trans_le
        (abs_exp_centered_le c t)

/-- The centered remainder is nonnegative on average. -/
theorem integral_dllProposal_absCentered_nonneg (β c : ℝ) :
    0 ≤ ∫ t, Real.exp (c * |t|) - 1 - c * |t| ∂dllProposalMeasure β :=
  integral_nonneg fun t => abs_exp_centered_nonneg c t

/-- The centered absolute-time remainder has integral at most
`2 * (exp (β ^ 2 * c ^ 2 / 8) - 1)`, a bound vanishing at `β = 0` and `c = 0`.
The bound holds for every real `c`, in particular for `0 ≤ c`. -/
theorem integral_dllProposal_absCentered_le (β c : ℝ) :
    ∫ t, Real.exp (c * |t|) - 1 - c * |t| ∂dllProposalMeasure β
      ≤ 2 * (Real.exp (β ^ 2 * c ^ 2 / 8) - 1) := by
  refine le_trans (integral_mono_ae (dllProposal_absCentered_integrable β c)
    (integrable_exp_pair_one β c) (Filter.Eventually.of_forall fun t =>
      abs_exp_centered_le c t)) ?_
  exact (integral_exp_pair_one β c).le

/-! ### Optional absolute-time exponential control -/

private lemma exp_abs_le_pair (c t : ℝ) :
    Real.exp (c * |t|) ≤ Real.exp (c * t) + Real.exp (-c * t) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    linarith [Real.exp_nonneg (-c * t)]
  · rw [abs_of_neg ht, mul_neg, neg_mul]
    linarith [Real.exp_nonneg (c * t)]

/-- The absolute-time exponential `exp (c * |t|)` is integrable against the
actual proposal measure for every real `c`. -/
theorem dllProposal_exp_abs_integrable (β c : ℝ) :
    Integrable (fun t => Real.exp (c * |t|)) (dllProposalMeasure β) := by
  refine Integrable.mono' (integrable_exp_sum_one β c) ?_ ?_
  · exact Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun t => Real.exp (c * |t|))
  · exact Filter.Eventually.of_forall fun t =>
      (abs_of_nonneg (Real.exp_nonneg _)).trans_le (exp_abs_le_pair c t)

/-- The absolute-time exponential has integral at most `2 * exp (β ^ 2 * c ^ 2 / 8)`. -/
theorem integral_dllProposal_exp_abs_le (β c : ℝ) :
    ∫ t, Real.exp (c * |t|) ∂dllProposalMeasure β
      ≤ 2 * Real.exp (β ^ 2 * c ^ 2 / 8) := by
  refine le_trans (integral_mono_ae (dllProposal_exp_abs_integrable β c)
    (integrable_exp_sum_one β c) (Filter.Eventually.of_forall fun t =>
      exp_abs_le_pair c t)) ?_
  have hi1 : Integrable (fun t => Real.exp (c * t)) (dllProposalMeasure β) :=
    dllProposal_exp_integrable β c
  have hi2 : Integrable (fun t => Real.exp (-c * t)) (dllProposalMeasure β) :=
    dllProposal_exp_integrable β (-c)
  have e1 := integral_dllProposal_exp β c
  have e2 := integral_dllProposal_exp β (-c)
  have hB : Real.exp (β ^ 2 * (-c) ^ 2 / 8) = Real.exp (β ^ 2 * c ^ 2 / 8) := by
    congr 1; ring
  have hsum : ∫ t, Real.exp (c * t) + Real.exp (-c * t) ∂dllProposalMeasure β
      = 2 * Real.exp (β ^ 2 * c ^ 2 / 8) := by
    rw [integral_add hi1 hi2, e1, e2, hB]
    ring
  rw [hsum]

/-! ### First moment endpoint -/

/-- The actual proposal measure is centered, including at `β = 0`. -/
theorem integral_dllProposal_id (β : ℝ) :
    ∫ t, t ∂dllProposalMeasure β = 0 := by
  unfold dllProposalMeasure
  exact integral_id_gaussianReal (μ := 0) (v := NNReal.mk (β ^ 2 / 4) (by positivity))

end QuantumAlgorithmResearch.GibbsParentHamiltonian
