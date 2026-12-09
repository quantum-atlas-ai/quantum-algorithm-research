import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScalarCertificate
import Mathlib.Tactic.FieldSimp
/-!
# Algebraic mixture certificates for constructive Quantum Max-Cut

These bounds connect the scalar certificates to mean and tail inputs. They do
not assert that a Gaussian rounding distribution supplies those inputs, nor do
they assert feasibility, state preparation, or a running-time bound.
-/

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive

noncomputable section

private theorem correlationLower_nonneg (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ correlationLower r := by
  unfold correlationLower
  positivity

/-- Removing the negative matching excess can only improve the baseline. -/
private theorem mixture_ge_linear_baseline (r F J : ℝ) (hr : 0 ≤ r)
    (hF : correlationLower r ≤ F) (hJ : 0 ≤ J) :
    certificateGap idealRatio r + idealRatio * (1 + 3 * r) ≤
      mixtureNumerator r F J := by
  have hF0 : 0 ≤ F := le_trans (correlationLower_nonneg r hr) hF
  have hz0 : 0 ≤ positiveExcess r := by
    exact le_max_right ((3 * r - 1) / 2) 0
  have hzq : (3 * r - 1) / 2 ≤ positiveExcess r := by
    exact le_max_left ((3 * r - 1) / 2) 0
  have hdiffF : 0 ≤ F - correlationLower r := sub_nonneg.mpr hF
  have hdiffq : 0 ≤ positiveExcess r - (3 * r - 1) / 2 := sub_nonneg.mpr hzq
  have hid :
      mixtureNumerator r F J -
          (certificateGap idealRatio r + idealRatio * (1 + 3 * r)) =
        (positiveExcess r - (3 * r - 1) / 2) *
            ((22 / 25) * (7 / 25) * (1 + (1 + 7 / 25) * F) +
              3 * (1 - 22 / 25)) +
          (44 / 25) * positiveExcess r * J +
          ((10208 + 7392 * r) / 15625) * (F - correlationLower r) := by
    unfold mixtureNumerator certificateGap
    ring
  have hdiff : 0 ≤
      mixtureNumerator r F J -
        (certificateGap idealRatio r + idealRatio * (1 + 3 * r)) := by
    rw [hid]
    positivity
  linarith only [hdiff]

/-- On the interior interval the positive excess equals its linear expression. -/
private theorem mixture_ge_tail_baseline (r F J : ℝ) (hr : 19 / 50 ≤ r)
    (hF : correlationLower r ≤ F) (hJ : tailMomentLower r ≤ J) :
    certificateGap idealRatio r + idealRatio * (1 + 3 * r) +
        (22 / 25) * (3 * r - 1) * tailMomentLower r ≤
      mixtureNumerator r F J := by
  have hr0 : 0 ≤ r := by linarith only [hr]
  have hexcess : 0 ≤ 3 * r - 1 := by linarith only [hr]
  have hz : positiveExcess r = (3 * r - 1) / 2 := by
    unfold positiveExcess
    exact max_eq_left (by linarith only [hexcess])
  have hdiffF : 0 ≤ F - correlationLower r := sub_nonneg.mpr hF
  have hdiffJ : 0 ≤ J - tailMomentLower r := sub_nonneg.mpr hJ
  have hid :
      mixtureNumerator r F J -
          (certificateGap idealRatio r + idealRatio * (1 + 3 * r) +
            (22 / 25) * (3 * r - 1) * tailMomentLower r) =
        ((10208 + 7392 * r) / 15625) * (F - correlationLower r) +
          (22 / 25) * (3 * r - 1) * (J - tailMomentLower r) := by
    unfold mixtureNumerator certificateGap
    rw [hz]
    ring
  have hdiff : 0 ≤
      mixtureNumerator r F J -
        (certificateGap idealRatio r + idealRatio * (1 + 3 * r) +
          (22 / 25) * (3 * r - 1) * tailMomentLower r) := by
    rw [hid]
    positivity
  linarith only [hdiff]

private theorem gap_add_rational_tail_nonneg (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ certificateGap idealRatio r +
      (22 / 25) * (3 * r - 1) * tailMomentLower r := by
  have hden : 0 < 1 + r := by linarith only [hr]
  have hpoly := idealNumerator_nonneg r hr
  have hid :
      (1 + r) * (certificateGap idealRatio r +
          (22 / 25) * (3 * r - 1) * tailMomentLower r) =
        (1 + r) * certificateGap (7679 / 12500 : ℝ) r +
          (11319 / 10000000 : ℝ) * (3 * r - 1) * (1 - r) := by
    unfold idealRatio tailMomentLower
    field_simp [ne_of_gt hden]
    ring
  have hmult : 0 ≤ (1 + r) * (certificateGap idealRatio r +
      (22 / 25) * (3 * r - 1) * tailMomentLower r) := by
    rw [hid]
    exact hpoly
  by_contra hnot
  have hneg : certificateGap idealRatio r +
      (22 / 25) * (3 * r - 1) * tailMomentLower r < 0 := lt_of_not_ge hnot
  have hbad := mul_neg_of_pos_of_neg hden hneg
  linarith only [hmult, hbad]

/-- Negative-correlation algebra, retaining the guarded tail-moment input. -/
theorem negativeCorrelation_mixture_bound (r F J : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hF : correlationLower r ≤ F) (hJ : 0 ≤ J)
    (hTail : 19 / 50 ≤ r → r ≤ 23 / 50 → tailMomentLower r ≤ J) :
    idealRatio * (1 + 3 * r) ≤ mixtureNumerator r F J := by
  have hrange : 0 ≤ r ∧ r ≤ 1 := ⟨hr0, hr1⟩
  by_cases hleft : r ≤ 19 / 50
  · have hgap : 0 ≤ certificateGap idealRatio r := by
      simpa only [idealRatio] using idealCertificateGap_left r hrange.1 hleft
    have hbase := mixture_ge_linear_baseline r F J hrange.1 hF hJ
    linarith only [hgap, hbase]
  by_cases hright : 23 / 50 ≤ r
  · have hgap : 0 ≤ certificateGap idealRatio r := by
      simpa only [idealRatio] using idealCertificateGap_right r hright
    have hbase := mixture_ge_linear_baseline r F J hrange.1 hF hJ
    linarith only [hgap, hbase]
  have hlo : 19 / 50 ≤ r := le_of_lt (lt_of_not_ge hleft)
  have hhi : r ≤ 23 / 50 := le_of_lt (lt_of_not_ge hright)
  have hbase := mixture_ge_tail_baseline r F J hlo hF (hTail hlo hhi)
  have hgap := gap_add_rational_tail_nonneg r hrange.1
  linarith only [hbase, hgap]

/-- The nonnegative-correlation case includes the zero SDP-energy endpoint. -/
theorem nonnegativeCorrelation_mixture_bound (s F : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 3) (hF : F ≤ s) :
    idealRatio * (1 - 3 * s) ≤ 1 - (22 / 25) * (24 / 25) ^ 2 * F := by
  have hden : 0 ≤ 1 - 3 * s := by linarith only [hs1]
  have hratio : idealRatio ≤ 1 := by norm_num [idealRatio]
  calc
    idealRatio * (1 - 3 * s) ≤ 1 * (1 - 3 * s) :=
      mul_le_mul_of_nonneg_right hratio hden
    _ ≤ 1 - (22 / 25) * (24 / 25) ^ 2 * F := by
      nlinarith only [hs0, hF]

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive
