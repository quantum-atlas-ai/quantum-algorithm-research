import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKernel
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceOverlap
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceAttainment
import Qatlib.Concepts.GramQueryCore.GramRealization.GramQueryRealization
import Lean.Elab.Tactic.Omega
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GramQueryCore.GramRealization

/-!
# Actual common-unitary feedback for every returned sign history

The two columns are the two known hypotheses. Their actual normalized Grams
produce one full data-space unitary after each returned sign. The chosen
matrix depends on the known hypotheses, stage, and returned sign, never on
which hypothesis is present. A chronological history run applies the actual
ordinary-query branch and then that same known matrix in both worlds.

Every conditional history reaches the prescribed canonical pair. The flat
ordinary-query word is a conditional unrolling of the device histories; it
does not give the algorithm advance access to a fresh incoming sign.

The stochastic instrument semantics, arbitrary CP-language purification,
trace distance, and final binary measurement are separate obligations.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceFeedback

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceAttainment
open scoped BigOperators

/-- Actual vectors are the two columns, indexed by the known hypotheses. -/
def pairColumns (x y : Fin 3 → ℂ) : Matrix (Fin 3) Bool ℂ :=
  fun i b => if b then y i else x i

private theorem pairColumns_gram (x y : Fin 3 → ℂ) (r : ℝ)
    (hxx : star x ⬝ᵥ x = 1) (hyy : star y ⬝ᵥ y = 1)
    (hxy : star x ⬝ᵥ y = (r : ℂ)) :
    (pairColumns x y)ᴴ * pairColumns x y =
      (fun b b' : Bool => if b = b' then 1 else (r : ℂ)) := by
  ext b b'
  cases b <;> cases b'
  · change star x ⬝ᵥ x = 1
    exact hxx
  · change star x ⬝ᵥ y = (r : ℂ)
    exact hxy
  · change star y ⬝ᵥ x = (r : ℂ)
    rw [Matrix.star_dotProduct y x, hxy]
    simp
  · change star y ⬝ᵥ y = 1
    exact hyy

/-- Equal actual two-column Grams construct one common full unitary. -/
theorem common_pair_transport (x y u v : Fin 3 → ℂ) (r : ℝ)
    (hxx : star x ⬝ᵥ x = 1) (hyy : star y ⬝ᵥ y = 1)
    (hxy : star x ⬝ᵥ y = (r : ℂ))
    (huu : star u ⬝ᵥ u = 1) (hvv : star v ⬝ᵥ v = 1)
    (huv : star u ⬝ᵥ v = (r : ℂ)) :
    ∃ U : M3, U ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ U *ᵥ x = u ∧ U *ᵥ y = v := by
  have hGram : (pairColumns x y)ᴴ * pairColumns x y =
      (pairColumns u v)ᴴ * pairColumns u v := by
    rw [pairColumns_gram x y r hxx hyy hxy, pairColumns_gram u v r huu hvv huv]
  obtain ⟨U, hU, hUV⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.gram_equal_actual_unitary_transport
    (Fin 3) Bool (pairColumns x y) (pairColumns u v) hGram
  refine ⟨U, hU, ?_, ?_⟩
  · have h := congrArg (fun A : Matrix (Fin 3) Bool ℂ => fun i => A i false) hUV
    change U *ᵥ x = u at h
    exact h
  · have h := congrArg (fun A : Matrix (Fin 3) Bool ℂ => fun i => A i true) hUV
    change U *ᵥ y = v at h
    exact h

theorem overlapFloor_le_one (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) :
    overlapFloor c n ≤ 1 := by
  have ha0 : 0 ≤ (1 + c) / 2 := by linarith
  have ha1 : (1 + c) / 2 ≤ 1 := by linarith
  have hp : ((1 + c) / 2) ^ n ≤ 1 := pow_le_one₀ ha0 ha1
  unfold overlapFloor
  exact max_le (by norm_num) (by linarith)

theorem clippedStep_overlapFloor (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) :
    clippedStep c (overlapFloor c n) = overlapFloor c (n + 1) := by
  exact (overlapFloor_succ c hc0 hc1 n).symm

def leftAt (theta phi : ℝ) (n : ℕ) : Fin 3 → ℂ :=
  canonicalLeft (Real.cos (phi - theta)) (overlapFloor (Real.cos (phi - theta)) n)

def rightAt (theta phi : ℝ) (n : ℕ) : Fin 3 → ℂ :=
  canonicalRight (Real.cos (phi - theta)) (overlapFloor (Real.cos (phi - theta)) n)

/-- One actual query's two outputs have the same Gram as the next input pair. -/
theorem known_step_transport
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (s : Bool) :
    ∃ U : M3, U ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      U *ᵥ (rawBranch3 K theta s *ᵥ leftAt theta phi n) = leftAt theta phi (n + 1) ∧
      U *ᵥ (rawBranch3 K phi s *ᵥ rightAt theta phi n) = rightAt theta phi (n + 1) := by
  let c := Real.cos (phi - theta)
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hd := canonical_actual_pair_data K hK theta phi (overlapFloor c n)
    (overlapFloor_nonneg c n) (overlapFloor_le_one c hc0 hc1 n) hc0
  have hs := hd.2.2.2 s
  have hsxy := hs.2.2
  rw [clippedStep_overlapFloor c hc0 hc1 n] at hsxy
  have ht := canonical_pair_gram c (overlapFloor c (n + 1)) hc0
    (overlapFloor_nonneg c (n + 1)) (overlapFloor_le_one c hc0 hc1 (n + 1))
  simpa only [leftAt, rightAt] using common_pair_transport
    (rawBranch3 K theta s *ᵥ canonicalLeft c (overlapFloor c n))
    (rawBranch3 K phi s *ᵥ canonicalRight c (overlapFloor c n))
    (canonicalLeft c (overlapFloor c (n + 1)))
    (canonicalRight c (overlapFloor c (n + 1)))
    (overlapFloor c (n + 1)) hs.1 hs.2.1 hsxy ht.1 ht.2.1 ht.2.2

/-- Choice is over known pair data, not over the unknown true hypothesis. -/
def feedbackMatrix
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (s : Bool) : M3 :=
  Classical.choose (known_step_transport K hK theta phi hc0 n s)

theorem feedbackMatrix_spec
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (s : Bool) :
    feedbackMatrix K hK theta phi hc0 n s ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      feedbackMatrix K hK theta phi hc0 n s *ᵥ
        (rawBranch3 K theta s *ᵥ leftAt theta phi n) = leftAt theta phi (n + 1) ∧
      feedbackMatrix K hK theta phi hc0 n s *ᵥ
        (rawBranch3 K phi s *ᵥ rightAt theta phi n) = rightAt theta phi (n + 1) :=
  Classical.choose_spec (known_step_transport K hK theta phi hc0 n s)

/-- Chronological conditional execution: one raw device call and one known
feedback unitary for each returned sign. `eta` is not an input to the feedback. -/
def feedbackRun
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (eta : ℝ) :
    ℕ → List Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)
  | _, [], x => x
  | n, s :: history, x =>
      feedbackRun K hK theta phi hc0 eta (n + 1) history
        (feedbackMatrix K hK theta phi hc0 n s *ᵥ (rawBranch3 K eta s *ᵥ x))

theorem feedbackRun_left
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (history : List Bool) :
    feedbackRun K hK theta phi hc0 theta n history (leftAt theta phi n) =
      leftAt theta phi (n + history.length) := by
  induction history generalizing n with
  | nil => simp [feedbackRun]
  | cons s history ih =>
      simp only [feedbackRun]
      rw [(feedbackMatrix_spec K hK theta phi hc0 n s).2.1]
      have hn : n + 1 + history.length = n + (history.length + 1) := by omega
      simpa only [List.length_cons, hn] using ih (n + 1)

theorem feedbackRun_right
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (history : List Bool) :
    feedbackRun K hK theta phi hc0 phi n history (rightAt theta phi n) =
      rightAt theta phi (n + history.length) := by
  induction history generalizing n with
  | nil => simp [feedbackRun]
  | cons s history ih =>
      simp only [feedbackRun]
      rw [(feedbackMatrix_spec K hK theta phi hc0 n s).2.2]
      have hn : n + 1 + history.length = n + (history.length + 1) := by omega
      simpa only [List.length_cons, hn] using ih (n + 1)

def anchor : Fin 3 → ℂ := ![1, 0, 0]

theorem leftAt_zero (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) :
    leftAt theta phi 0 = anchor := by
  unfold leftAt
  rw [overlapFloor_zero]
  have h : bandB (Real.cos (phi - theta)) ≤ bandA (Real.cos (phi - theta)) * 1 := by
    unfold bandA bandB
    linarith
  rw [canonicalLeft, if_pos h]
  norm_num [directLeft, plane, amplitudeA, amplitudeB, anchor]

theorem rightAt_zero (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) :
    rightAt theta phi 0 = anchor := by
  unfold rightAt
  rw [overlapFloor_zero]
  have h : bandB (Real.cos (phi - theta)) ≤ bandA (Real.cos (phi - theta)) * 1 := by
    unfold bandA bandB
    linarith
  rw [canonicalRight, if_pos h]
  norm_num [directRight, plane, amplitudeA, amplitudeB, anchor]

/-- Both actual hypotheses start from exactly the same known input vector. -/
theorem actual_feedback_outputs
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (history : List Bool) :
    feedbackRun K hK theta phi hc0 theta 0 history anchor =
        leftAt theta phi history.length ∧
      feedbackRun K hK theta phi hc0 phi 0 history anchor =
        rightAt theta phi history.length := by
  constructor
  · rw [← leftAt_zero theta phi hc0]
    simpa only [zero_add] using feedbackRun_left K hK theta phi hc0 0 history
  · rw [← rightAt_zero theta phi hc0]
    simpa only [zero_add] using feedbackRun_right K hK theta phi hc0 0 history

/-- Every complete returned history has actual normalized terminal vectors and
the exact overlap, without selecting a good subset of histories. -/
theorem actual_feedback_terminal_gram
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (history : List Bool) :
    let x := feedbackRun K hK theta phi hc0 theta 0 history anchor
    let y := feedbackRun K hK theta phi hc0 phi 0 history anchor
    star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧
      star x ⬝ᵥ y = (overlapFloor (Real.cos (phi - theta)) history.length : ℂ) := by
  dsimp only
  have h := actual_feedback_outputs K hK theta phi hc0 history
  rw [h.1, h.2]
  simpa only [leftAt, rightAt] using canonical_pair_gram
    (Real.cos (phi - theta)) (overlapFloor (Real.cos (phi - theta)) history.length)
    hc0 (overlapFloor_nonneg _ _) (overlapFloor_le_one _ hc0 (Real.cos_le_one _) _)

/-- The scalar threshold produces orthogonal actual outputs on every history. -/
theorem actual_feedback_orthogonal_at_threshold
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (history : List Bool)
    (hthreshold : ((1 + Real.cos (phi - theta)) / 2) ^ history.length ≤ 1 / 2) :
    star (feedbackRun K hK theta phi hc0 theta 0 history anchor) ⬝ᵥ
        feedbackRun K hK theta phi hc0 phi 0 history anchor = 0 := by
  have hz := (overlapFloor_eq_zero_iff (Real.cos (phi - theta)) history.length).mpr hthreshold
  rw [(actual_feedback_terminal_gram K hK theta phi hc0 history).2.2, hz]
  norm_num

/-- A flat conditional word contains the actual ordinary oracle once per label.
The internal sign frames belong to the device block; this does not authorize
the algorithm to inspect a future label before fixing that call's input. -/
def feedbackWord
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) :
    ℕ → List Bool → Circuit (Fin 3)
  | _, [] => []
  | n, s :: history =>
      Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (signFrame3 s) :: Qatlib.Foundations.QueryWordCore.Circuit.Step.query :: Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (signFrame3 s) ::
        Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (feedbackMatrix K hK theta phi hc0 n s) ::
          feedbackWord K hK theta phi hc0 (n + 1) history

theorem feedbackWord_queryCount
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (history : List Bool) :
    QueryCount (feedbackWord K hK theta phi hc0 n history) = history.length := by
  induction history generalizing n with
  | nil => rfl
  | cons s history ih => simp only [feedbackWord, QueryCount, List.length_cons, ih]

theorem feedbackWord_unitary
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (history : List Bool) :
    IsUnitaryCircuit (feedbackWord K hK theta phi hc0 n history) := by
  induction history generalizing n with
  | nil => exact isUnitaryCircuit_nil
  | cons s history ih =>
      simp only [feedbackWord, isUnitaryCircuit_gate, isUnitaryCircuit_query]
      exact ⟨signFrame3_unitary s, signFrame3_unitary s,
        (feedbackMatrix_spec K hK theta phi hc0 n s).1, ih (n + 1)⟩

/-- The counted ordinary-query word executes the chronological feedback run. -/
theorem feedbackWord_run
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (eta : ℝ)
    (n : ℕ) (history : List Bool) (x : Fin 3 → ℂ) :
    Run (ordinaryOracle3 K eta) (feedbackWord K hK theta phi hc0 n history) x =
      feedbackRun K hK theta phi hc0 eta n history x := by
  induction history generalizing n x with
  | nil => rfl
  | cons s history ih =>
      simp only [feedbackWord, Run, ApplyGate, feedbackRun]
      rw [ih]
      congr 1
      simp only [rawBranch3, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceFeedback
