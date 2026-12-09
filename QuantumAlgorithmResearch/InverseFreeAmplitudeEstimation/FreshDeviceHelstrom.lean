import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReadout
set_option backward.isDefEq.respectTransparency false
/-!
# An actual complete binary readout for the full attained overlap curve

A common known unitary sends the actual terminal canonical pair to the
explicit symmetric pair `directLeft q, directRight q`. A fixed projector
onto `(e₀ + e₂)/sqrt 2`, together with its full complement, then gives both
endpoint success probabilities `(1 + sqrt (1-q²))/2`. All weighted actual
Kraus histories are summed. No terminal Gram or probability law is assumed.

The known terminal unitary depends only on the known pair and budget. It
does not depend on the unknown true hypothesis, returned history, or K.
This proves an achieved complete-measurement curve, not its trace-norm
identity, a general CP compilation, or the all-dimensional R56 endpoint.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceHelstrom

open Matrix
open FreshDeviceKernel FreshDevice FreshDeviceAttainment FreshDeviceFeedback
open FreshDeviceKraus FreshDeviceReadout
open scoped BigOperators

/-- The positive symmetric direction in the active/dormant plane. -/
def plusProjector : M3 := !![1 / 2, 0, 1 / 2; 0, 0, 0; 1 / 2, 0, 1 / 2]

/-- The entire complementary outcome, including the unused middle direction. -/
def minusProjector : M3 := 1 - plusProjector

theorem projector_pair :
    plusProjectorᴴ = plusProjector ∧ plusProjector * plusProjector = plusProjector ∧
      minusProjectorᴴ = minusProjector ∧ minusProjector * minusProjector = minusProjector ∧
      plusProjectorᴴ * plusProjector + minusProjectorᴴ * minusProjector = 1 := by
  have hp : plusProjectorᴴ = plusProjector := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [plusProjector, Matrix.conjTranspose_apply, Matrix.cons_val_two]
  have hpp : plusProjector * plusProjector = plusProjector := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [plusProjector, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have hm : minusProjectorᴴ = minusProjector := by
    rw [minusProjector, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp]
  have hmm : minusProjector * minusProjector = minusProjector := by
    unfold minusProjector
    simp only [mul_sub, sub_mul, mul_one, one_mul, hpp, sub_self, sub_zero]
  refine ⟨hp, hpp, hm, hmm, ?_⟩
  rw [hp, hm, hpp, hmm, minusProjector]
  rw [add_comm]
  exact sub_add_cancel 1 plusProjector

theorem plusProjector_plane (p q : ℝ) :
    plusProjector *ᵥ plane p q = plane ((p + q) / 2) ((p + q) / 2) := by
  ext i
  fin_cases i <;>
    simp [plusProjector, plane, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two] <;> ring

theorem minusProjector_plane (p q : ℝ) :
    minusProjector *ᵥ plane p q = plane ((p - q) / 2) ((q - p) / 2) := by
  rw [minusProjector, Matrix.sub_mulVec, Matrix.one_mulVec, plusProjector_plane]
  ext i
  fin_cases i <;> simp [plane, Matrix.cons_val_two] <;> ring

theorem born_plus_plane (p q : ℝ) :
    bornEvent plusProjector (plane p q) = (p + q) ^ 2 / 2 := by
  rw [bornEvent, plusProjector_plane, plane_self, Complex.ofReal_re]
  ring

theorem born_minus_plane (p q : ℝ) :
    bornEvent minusProjector (plane p q) = (p - q) ^ 2 / 2 := by
  rw [bornEvent, minusProjector_plane, plane_self, Complex.ofReal_re]
  ring

theorem amplitudes_cross (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 * amplitudeA r * amplitudeB r = Real.sqrt (1 - r ^ 2) := by
  have ha0 : 0 ≤ amplitudeA r := Real.sqrt_nonneg _
  have hb0 : 0 ≤ amplitudeB r := Real.sqrt_nonneg _
  have hrad : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hsq : (2 * amplitudeA r * amplitudeB r) ^ 2 = 1 - r ^ 2 := by
    calc
      _ = 4 * amplitudeA r ^ 2 * amplitudeB r ^ 2 := by ring
      _ = _ := by rw [amplitudeA_sq r hr0, amplitudeB_sq r hr1]; ring
  exact ((Real.sqrt_eq_iff_eq_sq hrad (by positivity)).mpr hsq.symm).symm

def successProbability (r : ℝ) : ℝ := (1 + Real.sqrt (1 - r ^ 2)) / 2
def failureProbability (r : ℝ) : ℝ := (1 - Real.sqrt (1 - r ^ 2)) / 2

theorem direct_pair_born (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    bornEvent plusProjector (directLeft r) = successProbability r ∧
      bornEvent plusProjector (directRight r) = failureProbability r ∧
      bornEvent minusProjector (directLeft r) = failureProbability r ∧
      bornEvent minusProjector (directRight r) = successProbability r := by
  have hn := amplitudes_normalized r hr0 hr1
  have hc := amplitudes_cross r hr0 hr1
  simp only [directLeft, directRight, born_plus_plane, born_minus_plane,
    successProbability, failureProbability]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem terminal_transport_exists (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    ∃ U : M3, U ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      U *ᵥ leftAt theta phi T = directLeft (overlapFloor (Real.cos (phi - theta)) T) ∧
      U *ᵥ rightAt theta phi T = directRight (overlapFloor (Real.cos (phi - theta)) T) := by
  let c := Real.cos (phi - theta)
  let q := overlapFloor c T
  have hq0 : 0 ≤ q := overlapFloor_nonneg c T
  have hq1 : q ≤ 1 := overlapFloor_le_one c hc0 (Real.cos_le_one _) T
  have hs := canonical_pair_gram c q hc0 hq0 hq1
  have ht := direct_pair_gram q hq0 hq1
  exact common_pair_transport (leftAt theta phi T) (rightAt theta phi T)
    (directLeft q) (directRight q) q hs.1 hs.2.1 hs.2.2 ht.1 ht.2.1 ht.2.2

/-- A final common known gate. There is no true-hypothesis argument. -/
def readoutUnitary (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) : M3 :=
  Classical.choose (terminal_transport_exists theta phi hc0 T)

theorem readoutUnitary_spec (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    readoutUnitary theta phi hc0 T ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      readoutUnitary theta phi hc0 T *ᵥ leftAt theta phi T =
        directLeft (overlapFloor (Real.cos (phi - theta)) T) ∧
      readoutUnitary theta phi hc0 T *ᵥ rightAt theta phi T =
        directRight (overlapFloor (Real.cos (phi - theta)) T) :=
  Classical.choose_spec (terminal_transport_exists theta phi hc0 T)

private theorem weight_star_mul : star flagWeight * flagWeight = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [flagWeight, map_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← pow_two, hs]
  norm_num

private theorem half_pow_cast (T : ℕ) :
    (1 / 2 : ℂ) ^ T = (((1 / 2 : ℝ) ^ T : ℝ) : ℂ) := by
  push_cast
  norm_num

theorem born_weighted (P : M3) (x : Fin 3 → ℂ) (T : ℕ) :
    bornEvent P (flagWeight ^ T • x) = (1 / 2 : ℝ) ^ T * bornEvent P x := by
  have hz : star (flagWeight ^ T) * flagWeight ^ T = (1 / 2 : ℂ) ^ T := by
    rw [star_pow, ← mul_pow, weight_star_mul]
  have hscale (z : ℂ) (y : Fin 3 → ℂ) :
      star (z • y) ⬝ᵥ (z • y) = (star z * z) * (star y ⬝ᵥ y) := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [bornEvent, Matrix.mulVec_smul, hscale, hz, half_pow_cast]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem history_born_sum (P : M3) (x : Fin 3 → ℂ) (T : ℕ) :
    ∑ _ : History T, bornEvent P (flagWeight ^ T • x) = bornEvent P x := by
  have hw : ∑ _ : History T, (1 / 2 : ℝ) ^ T = 1 := by
    have h := congrArg Complex.re (history_weights_sum T)
    simpa only [Complex.re_sum, half_pow_cast, Complex.ofReal_re, Complex.one_re] using h
  simp_rw [born_weighted]
  rw [← Finset.sum_mul, hw, one_mul]

section ActualHistories

variable (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
  (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))

/-- The physical event includes every weighted returned-label history. -/
def actualReadoutMass (P : M3) (eta : ℝ) (T : ℕ) : ℝ :=
  ∑ history : History T, bornEvent P
    (readoutUnitary theta phi hc0 T *ᵥ
      (historyMatrix K hK theta phi hc0 eta 0 T history *ᵥ anchor))

theorem actual_left_mass (P : M3) (T : ℕ) :
    actualReadoutMass K hK theta phi hc0 P theta T =
      bornEvent P (directLeft (overlapFloor (Real.cos (phi - theta)) T)) := by
  unfold actualReadoutMass
  have hout (history : History T) :=
    (actual_subnormalized_outputs K hK theta phi hc0 T history).1
  simp_rw [hout, Matrix.mulVec_smul, (readoutUnitary_spec theta phi hc0 T).2.1]
  exact history_born_sum P _ T

theorem actual_right_mass (P : M3) (T : ℕ) :
    actualReadoutMass K hK theta phi hc0 P phi T =
      bornEvent P (directRight (overlapFloor (Real.cos (phi - theta)) T)) := by
  unfold actualReadoutMass
  have hout (history : History T) :=
    (actual_subnormalized_outputs K hK theta phi hc0 T history).2
  simp_rw [hout, Matrix.mulVec_smul, (readoutUnitary_spec theta phi hc0 T).2.2]
  exact history_born_sum P _ T

/-- Actual full-curve probabilities, with no supplied Gram or probability premise. -/
theorem actual_fullcurve_readout (T : ℕ) :
    let q := overlapFloor (Real.cos (phi - theta)) T
    readoutUnitary theta phi hc0 T ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      plusProjectorᴴ * plusProjector + minusProjectorᴴ * minusProjector = 1 ∧
      actualReadoutMass K hK theta phi hc0 plusProjector theta T = successProbability q ∧
      actualReadoutMass K hK theta phi hc0 plusProjector phi T = failureProbability q ∧
      actualReadoutMass K hK theta phi hc0 minusProjector theta T = failureProbability q ∧
      actualReadoutMass K hK theta phi hc0 minusProjector phi T = successProbability q := by
  have hq0 := overlapFloor_nonneg (Real.cos (phi - theta)) T
  have hq1 := overlapFloor_le_one (Real.cos (phi - theta)) hc0 (Real.cos_le_one _) T
  have hd := direct_pair_born (overlapFloor (Real.cos (phi - theta)) T) hq0 hq1
  refine ⟨(readoutUnitary_spec theta phi hc0 T).1, projector_pair.2.2.2.2, ?_⟩
  rw [actual_left_mass, actual_right_mass, actual_left_mass, actual_right_mass]
  exact hd

end ActualHistories

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceHelstrom
