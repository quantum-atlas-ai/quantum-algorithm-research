import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceFeedback
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKernel
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceAttainment
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit

/-!
# Actual finite Kraus matrices for all late-label feedback histories

This matrix layer uses no Instrument/Physlib interface. Its actual
step matrices are the physical inverse-square-root flag weight times the raw
ordinary-query branch followed by its known feedback. Every chronological
Boolean history remains in the finite sum. No postselection or branchwise
renormalization is used, and no CP structure is redefined here.

The completeness matrices, physical Hermitian self-norm masses, and attained
subnormalized outputs are proved from those actual matrices. Packaging them as
the existing typed Instrument and proving a final measurement remain separate.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKraus

open Matrix
open FreshDeviceKernel FreshDeviceAttainment FreshDeviceFeedback
open scoped BigOperators

private theorem weight_star_mul : star flagWeight * flagWeight = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [flagWeight, map_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← pow_two, hs]
  norm_num

def History : ℕ → Type
  | 0 => PUnit
  | T + 1 => Bool × History T

instance historyFintype : (T : ℕ) → Fintype (History T)
  | 0 => inferInstanceAs (Fintype PUnit)
  | T + 1 =>
      letI := historyFintype T
      inferInstanceAs (Fintype (Bool × History T))

def historyList : {T : ℕ} → History T → List Bool
  | 0, _ => []
  | _ + 1, (s, history) => s :: historyList history

theorem historyList_length {T : ℕ} (history : History T) :
    (historyList history).length = T := by
  induction T with
  | zero => rfl
  | succ T ih =>
      rcases history with ⟨s, history⟩
      simp only [historyList, List.length_cons, ih history]

theorem history_weights_sum (T : ℕ) :
    ∑ _ : History T, (1 / 2 : ℂ) ^ T = 1 := by
  induction T with
  | zero =>
      change ∑ _ : PUnit, (1 / 2 : ℂ) ^ 0 = 1
      simp
  | succ T ih =>
      change ∑ _ : Bool × History T, (1 / 2 : ℂ) ^ (T + 1) = 1
      have htail : ∑ _ : History T, (1 / 2 : ℂ) ^ (T + 1) = (1 / 2 : ℂ) := by
        calc
          _ = (∑ _ : History T, (1 / 2 : ℂ) ^ T) * (1 / 2 : ℂ) := by
            simpa only [pow_succ] using
              (Finset.sum_mul Finset.univ (fun _ : History T => (1 / 2 : ℂ) ^ T)
                (1 / 2 : ℂ)).symm
          _ = _ := by rw [ih, one_mul]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [htail]
      norm_num

private theorem half_pow_cast (T : ℕ) :
    (1 / 2 : ℂ) ^ T = (((1 / 2 : ℝ) ^ T : ℝ) : ℂ) := by
  push_cast
  norm_num

section Protocol

variable (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
  (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))

/-- The unknown true parameter enters only the actual raw query, not feedback. -/
def stepUnitary (eta : ℝ) (n : ℕ) (s : Bool) : M3 :=
  feedbackMatrix K hK theta phi hc0 n s * rawBranch3 K eta s

theorem stepUnitary_unitary (eta : ℝ) (n : ℕ) (s : Bool) :
    stepUnitary K hK theta phi hc0 eta n s ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  exact (Matrix.unitaryGroup (Fin 3) ℂ).mul_mem
    (feedbackMatrix_spec K hK theta phi hc0 n s).1 (rawBranch3_unitary K hK eta s)

def stepKraus (eta : ℝ) (n : ℕ) (s : Bool) : M3 :=
  flagWeight • stepUnitary K hK theta phi hc0 eta n s

theorem stepKraus_gram (eta : ℝ) (n : ℕ) (s : Bool) :
    (stepKraus K hK theta phi hc0 eta n s)ᴴ *
        stepKraus K hK theta phi hc0 eta n s = (1 / 2 : ℂ) • (1 : M3) := by
  have hU : (stepUnitary K hK theta phi hc0 eta n s)ᴴ *
      stepUnitary K hK theta phi hc0 eta n s = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (stepUnitary_unitary K hK theta phi hc0 eta n s).1
  unfold stepKraus
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, weight_star_mul, hU]

theorem stepKraus_complete (eta : ℝ) (n : ℕ) :
    ∑ s : Bool, (stepKraus K hK theta phi hc0 eta n s)ᴴ *
      stepKraus K hK theta phi hc0 eta n s = 1 := by
  simp_rw [stepKraus_gram]
  rw [Fintype.sum_bool, ← add_smul]
  norm_num

/-- Chronological product: the remaining history acts after its first label. -/
def historyMatrix (eta : ℝ) : (n T : ℕ) → History T → M3
  | _, 0, _ => 1
  | n, T + 1, (s, history) =>
      historyMatrix eta (n + 1) T history * stepKraus K hK theta phi hc0 eta n s

theorem historyMatrix_gram (eta : ℝ) (n T : ℕ) (history : History T) :
    (historyMatrix K hK theta phi hc0 eta n T history)ᴴ *
      historyMatrix K hK theta phi hc0 eta n T history =
        (1 / 2 : ℂ) ^ T • (1 : M3) := by
  induction T generalizing n with
  | zero => simp [historyMatrix]
  | succ T ih =>
      rcases history with ⟨s, history⟩
      change
        (historyMatrix K hK theta phi hc0 eta (n + 1) T history *
          stepKraus K hK theta phi hc0 eta n s)ᴴ *
          (historyMatrix K hK theta phi hc0 eta (n + 1) T history *
            stepKraus K hK theta phi hc0 eta n s) = _
      rw [Matrix.conjTranspose_mul]
      calc
        _ = (stepKraus K hK theta phi hc0 eta n s)ᴴ *
            ((historyMatrix K hK theta phi hc0 eta (n + 1) T history)ᴴ *
              historyMatrix K hK theta phi hc0 eta (n + 1) T history) *
              stepKraus K hK theta phi hc0 eta n s := by simp only [Matrix.mul_assoc]
        _ = (1 / 2 : ℂ) ^ T •
            ((stepKraus K hK theta phi hc0 eta n s)ᴴ *
              stepKraus K hK theta phi hc0 eta n s) := by
          rw [ih]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = _ := by rw [stepKraus_gram, smul_smul, pow_succ]

/-- Completeness includes every full history, without an event filter. -/
theorem historyMatrix_complete (eta : ℝ) (n T : ℕ) :
    ∑ history : History T, (historyMatrix K hK theta phi hc0 eta n T history)ᴴ *
      historyMatrix K hK theta phi hc0 eta n T history = 1 := by
  simp_rw [historyMatrix_gram]
  rw [← Finset.sum_smul, history_weights_sum, one_smul]

/-- Physical Hermitian pairing, not the supremum norm on a bare function. -/
theorem historyMatrix_inner (eta : ℝ) (n T : ℕ) (history : History T)
    (x y : Fin 3 → ℂ) :
    star (historyMatrix K hK theta phi hc0 eta n T history *ᵥ x) ⬝ᵥ
        (historyMatrix K hK theta phi hc0 eta n T history *ᵥ y) =
      (1 / 2 : ℂ) ^ T * (star x ⬝ᵥ y) := by
  calc
    _ = star x ⬝ᵥ (((historyMatrix K hK theta phi hc0 eta n T history)ᴴ *
        historyMatrix K hK theta phi hc0 eta n T history) *ᵥ y) := by
      simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    _ = star x ⬝ᵥ ((1 / 2 : ℂ) ^ T • y) := by
      rw [historyMatrix_gram, Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = _ := by simpa only [smul_eq_mul] using dotProduct_smul ((1 / 2 : ℂ) ^ T) (star x) y

theorem historyMatrix_self_gram (eta : ℝ) (n T : ℕ) (history : History T)
    (x : Fin 3 → ℂ) (hx : star x ⬝ᵥ x = 1) :
    star (historyMatrix K hK theta phi hc0 eta n T history *ᵥ x) ⬝ᵥ
        (historyMatrix K hK theta phi hc0 eta n T history *ᵥ x) = (1 / 2 : ℂ) ^ T := by
  rw [historyMatrix_inner, hx, mul_one]

theorem historyMatrix_mass (eta : ℝ) (n T : ℕ) (history : History T)
    (x : Fin 3 → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (star (historyMatrix K hK theta phi hc0 eta n T history *ᵥ x) ⬝ᵥ
        (historyMatrix K hK theta phi hc0 eta n T history *ᵥ x)).re =
      (1 / 2 : ℝ) ^ T := by
  rw [historyMatrix_self_gram K hK theta phi hc0 eta n T history x hx,
    half_pow_cast, Complex.ofReal_re]

/-- All full records together have mass one; no failure/report subset is removed. -/
theorem historyMatrix_total_mass (eta : ℝ) (n T : ℕ)
    (x : Fin 3 → ℂ) (hx : star x ⬝ᵥ x = 1) :
    ∑ history : History T,
      (star (historyMatrix K hK theta phi hc0 eta n T history *ᵥ x) ⬝ᵥ
        (historyMatrix K hK theta phi hc0 eta n T history *ᵥ x)).re = 1 := by
  simp_rw [historyMatrix_mass K hK theta phi hc0 eta n T _ x hx]
  have h := congrArg Complex.re (history_weights_sum T)
  simpa only [Complex.re_sum, half_pow_cast, Complex.ofReal_re, Complex.one_re] using h

theorem stepKraus_apply (eta : ℝ) (n : ℕ) (s : Bool) (x : Fin 3 → ℂ) :
    stepKraus K hK theta phi hc0 eta n s *ᵥ x =
      flagWeight • (feedbackMatrix K hK theta phi hc0 n s *ᵥ (rawBranch3 K eta s *ᵥ x)) := by
  simp only [stepKraus, stepUnitary, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

private theorem feedbackRun_smul (eta : ℝ) (n : ℕ) (history : List Bool)
    (z : ℂ) (x : Fin 3 → ℂ) :
    feedbackRun K hK theta phi hc0 eta n history (z • x) =
      z • feedbackRun K hK theta phi hc0 eta n history x := by
  induction history generalizing n x with
  | nil => rfl
  | cons s history ih =>
      simp only [feedbackRun, Matrix.mulVec_smul]
      exact ih (n + 1) _

/-- Actual Kraus products execute the weighted chronological feedback program. -/
theorem historyMatrix_apply (eta : ℝ) (n T : ℕ) (history : History T) (x : Fin 3 → ℂ) :
    historyMatrix K hK theta phi hc0 eta n T history *ᵥ x =
      flagWeight ^ T • feedbackRun K hK theta phi hc0 eta n (historyList history) x := by
  induction T generalizing n x with
  | zero => simp [historyMatrix, historyList, feedbackRun]
  | succ T ih =>
      rcases history with ⟨s, history⟩
      change (historyMatrix K hK theta phi hc0 eta (n + 1) T history *
        stepKraus K hK theta phi hc0 eta n s) *ᵥ x = _
      rw [← Matrix.mulVec_mulVec, ih, stepKraus_apply, feedbackRun_smul]
      simp only [historyList, feedbackRun, pow_succ, smul_smul]

theorem actual_subnormalized_outputs (T : ℕ) (history : History T) :
    historyMatrix K hK theta phi hc0 theta 0 T history *ᵥ anchor =
        flagWeight ^ T • leftAt theta phi T ∧
      historyMatrix K hK theta phi hc0 phi 0 T history *ᵥ anchor =
        flagWeight ^ T • rightAt theta phi T := by
  have h := actual_feedback_outputs K hK theta phi hc0 (historyList history)
  rw [historyList_length] at h
  constructor
  · rw [historyMatrix_apply, h.1]
  · rw [historyMatrix_apply, h.2]

/-- Each complete conditional word pays exactly the full history length. -/
theorem actual_history_queryCount (n T : ℕ) (history : History T) :
    QueryCount (feedbackWord K hK theta phi hc0 n (historyList history)) = T := by
  rw [feedbackWord_queryCount, historyList_length]

end Protocol

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKraus
