import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKraus
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceFeedback
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
set_option backward.isDefEq.respectTransparency false
/-!
# An actual binary projective readout at the finite orthogonality threshold

The first projector is the outer product of the known terminal left vector;
its complement is the second outcome. Their projector and completeness laws
are proved from the actual terminal normalization. The event mass below sums
the physical squared Hermitian norms of all actual history outputs after the
first projector. No history is postselected and no probability/Gram is assumed.

This is a matrix readout, not a new CP structure or a typed Instrument. It
proves perfect binary readout at the threshold, not the full trace-distance
curve or any gate/bit complexity bound.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReadout

open Matrix
open FreshDeviceKernel FreshDevice FreshDeviceAttainment FreshDeviceFeedback FreshDeviceKraus
open scoped BigOperators

/-- The actual complex outer product `|u><u|`. -/
def rankOne (u : Fin 3 → ℂ) : M3 := Matrix.vecMulVec u (star u)

def complement (u : Fin 3 → ℂ) : M3 := 1 - rankOne u

theorem rankOne_self_adjoint (u : Fin 3 → ℂ) : (rankOne u)ᴴ = rankOne u := by
  simp only [rankOne, Matrix.conjTranspose_vecMulVec, star_star]

theorem rankOne_idempotent (u : Fin 3 → ℂ) (hu : star u ⬝ᵥ u = 1) :
    rankOne u * rankOne u = rankOne u := by
  unfold rankOne
  rw [Matrix.vecMulVec_mul_vecMulVec, hu, one_smul]

theorem complement_self_adjoint (u : Fin 3 → ℂ) :
    (complement u)ᴴ = complement u := by
  rw [complement, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, rankOne_self_adjoint]

theorem complement_idempotent (u : Fin 3 → ℂ) (hu : star u ⬝ᵥ u = 1) :
    complement u * complement u = complement u := by
  unfold complement
  simp only [mul_sub, sub_mul, mul_one, one_mul, rankOne_idempotent u hu,
    sub_self, sub_zero]

/-- Both outcomes are retained in the complete binary projective readout. -/
theorem binary_readout_complete (u : Fin 3 → ℂ) (hu : star u ⬝ᵥ u = 1) :
    (rankOne u)ᴴ * rankOne u + (complement u)ᴴ * complement u = 1 := by
  rw [rankOne_self_adjoint, complement_self_adjoint,
    rankOne_idempotent u hu, complement_idempotent u hu, add_comm]
  exact sub_add_cancel 1 (rankOne u)

theorem rankOne_apply (u x : Fin 3 → ℂ) :
    rankOne u *ᵥ x = (star u ⬝ᵥ x) • u := by
  unfold rankOne
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

theorem rankOne_fixes (u : Fin 3 → ℂ) (hu : star u ⬝ᵥ u = 1) :
    rankOne u *ᵥ u = u := by
  rw [rankOne_apply, hu, one_smul]

theorem rankOne_kills (u v : Fin 3 → ℂ) (huv : star u ⬝ᵥ v = 0) :
    rankOne u *ᵥ v = 0 := by
  rw [rankOne_apply, huv, zero_smul]

theorem anchor_normalized : star anchor ⬝ᵥ anchor = 1 := by
  norm_num [anchor, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

theorem terminal_left_normalized (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    star (leftAt theta phi T) ⬝ᵥ leftAt theta phi T = 1 := by
  exact (canonical_pair_gram (Real.cos (phi - theta))
    (overlapFloor (Real.cos (phi - theta)) T) hc0 (overlapFloor_nonneg _ _)
    (overlapFloor_le_one _ hc0 (Real.cos_le_one _) _)).1

theorem terminal_pair_orthogonal (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ)
    (hthreshold : ((1 + Real.cos (phi - theta)) / 2) ^ T ≤ 1 / 2) :
    star (leftAt theta phi T) ⬝ᵥ rightAt theta phi T = 0 := by
  have hgram := (canonical_pair_gram (Real.cos (phi - theta))
    (overlapFloor (Real.cos (phi - theta)) T) hc0 (overlapFloor_nonneg _ _)
    (overlapFloor_le_one _ hc0 (Real.cos_le_one _) _)).2.2
  have hz := (overlapFloor_eq_zero_iff (Real.cos (phi - theta)) T).mpr hthreshold
  change star (leftAt theta phi T) ⬝ᵥ rightAt theta phi T =
    (overlapFloor (Real.cos (phi - theta)) T : ℂ) at hgram
  simpa only [hz, Complex.ofReal_zero] using hgram

/-- The final effect depends only on the known pair and query budget. -/
def terminalProjector (theta phi : ℝ) (T : ℕ) : M3 := rankOne (leftAt theta phi T)

theorem terminal_projector_pair (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    let P := terminalProjector theta phi T
    let Q := complement (leftAt theta phi T)
    Pᴴ = P ∧ P * P = P ∧ Qᴴ = Q ∧ Q * Q = Q ∧ Pᴴ * P + Qᴴ * Q = 1 := by
  have hu := terminal_left_normalized theta phi hc0 T
  exact ⟨rankOne_self_adjoint _, rankOne_idempotent _ hu,
    complement_self_adjoint _, complement_idempotent _ hu, binary_readout_complete _ hu⟩

/-- Physical Born mass after applying the first actual projector. -/
def bornEvent (P : M3) (x : Fin 3 → ℂ) : ℝ :=
  (star (P *ᵥ x) ⬝ᵥ (P *ᵥ x)).re

section ActualHistories

variable (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
  (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))

/-- The joint event retains every returned label history. -/
def historyReadoutEvent (eta : ℝ) (T : ℕ) : ℝ :=
  ∑ history : History T,
    bornEvent (terminalProjector theta phi T)
      (historyMatrix K hK theta phi hc0 eta 0 T history *ᵥ anchor)

theorem projector_fixes_actual_left (T : ℕ) (history : History T) :
    terminalProjector theta phi T *ᵥ
        (historyMatrix K hK theta phi hc0 theta 0 T history *ᵥ anchor) =
      historyMatrix K hK theta phi hc0 theta 0 T history *ᵥ anchor := by
  rw [(actual_subnormalized_outputs K hK theta phi hc0 T history).1,
    Matrix.mulVec_smul]
  rw [terminalProjector, rankOne_fixes _ (terminal_left_normalized theta phi hc0 T)]

theorem projector_kills_actual_right (T : ℕ) (history : History T)
    (hthreshold : ((1 + Real.cos (phi - theta)) / 2) ^ T ≤ 1 / 2) :
    terminalProjector theta phi T *ᵥ
        (historyMatrix K hK theta phi hc0 phi 0 T history *ᵥ anchor) = 0 := by
  rw [(actual_subnormalized_outputs K hK theta phi hc0 T history).2,
    Matrix.mulVec_smul, terminalProjector,
    rankOne_kills _ _ (terminal_pair_orthogonal theta phi hc0 T hthreshold), smul_zero]

/-- Under the left hypothesis the actual complete-history Born event has mass one. -/
theorem actual_left_readout_mass_one (T : ℕ) :
    historyReadoutEvent K hK theta phi hc0 theta T = 1 := by
  unfold historyReadoutEvent bornEvent
  simp_rw [projector_fixes_actual_left K hK theta phi hc0]
  exact historyMatrix_total_mass K hK theta phi hc0 theta 0 T anchor anchor_normalized

/-- Under the right hypothesis the same known event has mass zero at the threshold. -/
theorem actual_right_readout_mass_zero (T : ℕ)
    (hthreshold : ((1 + Real.cos (phi - theta)) / 2) ^ T ≤ 1 / 2) :
    historyReadoutEvent K hK theta phi hc0 phi T = 0 := by
  unfold historyReadoutEvent bornEvent
  have hzero : ∀ history : History T,
      terminalProjector theta phi T *ᵥ
        (historyMatrix K hK theta phi hc0 phi 0 T history *ᵥ anchor) = 0 :=
    fun history => projector_kills_actual_right K hK theta phi hc0 T history hthreshold
  simp only [hzero, star_zero, dotProduct_zero, Complex.zero_re, Finset.sum_const_zero]

/-- Actual complete-history binary readout at the finite orthogonality threshold. -/
theorem actual_threshold_readout (T : ℕ)
    (hthreshold : ((1 + Real.cos (phi - theta)) / 2) ^ T ≤ 1 / 2) :
    historyReadoutEvent K hK theta phi hc0 theta T = 1 ∧
      historyReadoutEvent K hK theta phi hc0 phi T = 0 :=
  ⟨actual_left_readout_mass_one K hK theta phi hc0 T,
    actual_right_readout_mass_zero K hK theta phi hc0 T hthreshold⟩

end ActualHistories

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReadout
