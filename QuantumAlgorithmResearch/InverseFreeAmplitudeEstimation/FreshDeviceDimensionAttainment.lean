import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceArbitraryDimension
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceHelstrom
import Qatlib.Concepts.AmplitudeCore.InvFreePhase.SubspaceUnitary
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.Execution.WorkspaceCP

/-!
# Actual full-space correction and embedded feedback attainment

The ordinary query acts on Fin(3+n), and known K may mix the entire space.
The returned sign permits the known correction S_s K† S_s. Only after that
correction is the small feedback gate lifted through a genuine isometric
frame. No preservation of the frame by K, or K/sign commutation, is assumed.

The chronological complete-history matrices below use the actual full-space
raw query once per step. Their intertwining with the public small protocol
is an equality of actual matrices, not a supplied terminal Gram certificate.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceDimensionAttainment

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceFeedback FreshDeviceKraus FreshDeviceReadout
open FreshDeviceHelstrom
open scoped BigOperators

namespace Dim
export FreshDeviceArbitraryDimension
  (M Tail block block_one block_mul block_star rotation reflection signFrame signRotation
   signFrame_star signFrame_involution signFrame_conjugates ordinaryOracle rawBranch)
end Dim

/-- The first three coordinate columns of the full data space. -/
def frame (n : ℕ) : Matrix (Fin (3 + n)) (Fin 3) ℂ :=
  (1 : Dim.M n).submatrix id (Fin.castAdd n)

theorem frame_gram (n : ℕ) : (frame n)ᴴ * frame n = 1 := by
  unfold frame
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  calc
    _ = (1 : Dim.M n).submatrix (Fin.castAdd n) (Fin.castAdd n) :=
      Matrix.one_submatrix_mul (Fin.castAdd n) (Equiv.refl (Fin (3 + n)))
        ((1 : Dim.M n).submatrix id (Fin.castAdd n))
    _ = 1 := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply]

theorem frame_left (n : ℕ) (i j : Fin 3) :
    frame n (Fin.castAdd n i) j = if i = j then 1 else 0 := by
  simp [frame, Matrix.one_apply]

theorem frame_right (n : ℕ) (i : Fin n) (j : Fin 3) :
    frame n (Fin.natAdd 3 i) j = 0 := by
  have hne : Fin.natAdd 3 i ≠ Fin.castAdd n j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  simp only [frame, Matrix.submatrix_apply, id_eq, Matrix.one_apply, if_neg hne]

/-- Literal full block action on the embedded three-dimensional frame. -/
theorem block_frame (n : ℕ) (A : M3) (B : Dim.Tail n) :
    Dim.block n A B * frame n = frame n * A := by
  calc
    _ = (Dim.block n A B).submatrix id (Fin.castAdd n) :=
      Matrix.mul_submatrix_one (Equiv.refl (Fin (3 + n))) (Fin.castAdd n) (Dim.block n A B)
    _ = frame n * A := by
      ext i j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp [FreshDeviceArbitraryDimension.block, Matrix.reindexAlgEquiv_apply,
          Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, frame_left]
      · simp [FreshDeviceArbitraryDimension.block, Matrix.reindexAlgEquiv_apply,
          Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, frame_right]

theorem signRotation_frame (n : ℕ) (eta : ℝ) (s : Bool) :
    Dim.signRotation n eta s * frame n = frame n * signBranch3 eta s := by
  cases s <;> simp [FreshDeviceArbitraryDimension.signRotation,
    FreshDeviceArbitraryDimension.rotation, signBranch3, block_frame]

theorem frame_preserves_inner (n : ℕ) (x y : Fin 3 → ℂ) :
    star (frame n *ᵥ x) ⬝ᵥ (frame n *ᵥ y) = star x ⬝ᵥ y := by
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    frame_gram, Matrix.vecMul_one]

theorem signFrame_unitary (n : ℕ) (s : Bool) :
    Dim.signFrame n s ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Dim.signFrame_star, Dim.signFrame_involution]

/-- This known operation is applied after the sign has been returned. -/
def correction (n : ℕ) (K : Dim.M n) (s : Bool) : Dim.M n :=
  Dim.signFrame n s * Kᴴ * Dim.signFrame n s

theorem correction_unitary (n : ℕ) (K : Dim.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (s : Bool) :
    correction n K s ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ := by
  unfold correction
  exact (Matrix.unitaryGroup (Fin (3 + n)) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin (3 + n)) ℂ).mul_mem (signFrame_unitary n s)
      (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hK)) (signFrame_unitary n s)

theorem corrected_rawBranch (n : ℕ) (K : Dim.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (eta : ℝ) (s : Bool) :
    correction n K s * Dim.rawBranch n K eta s = Dim.signRotation n eta s := by
  have hKK : Kᴴ * K = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hK.1
  unfold correction FreshDeviceArbitraryDimension.rawBranch FreshDeviceArbitraryDimension.ordinaryOracle
  calc
    _ = Dim.signFrame n s * Kᴴ * (Dim.signFrame n s * Dim.signFrame n s) *
        K * Dim.rotation n eta * Dim.signFrame n s := by simp only [Matrix.mul_assoc]
    _ = Dim.signFrame n s * (Kᴴ * K) * Dim.rotation n eta * Dim.signFrame n s := by
      rw [Dim.signFrame_involution, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = Dim.signFrame n s * Dim.rotation n eta * Dim.signFrame n s := by
      rw [hKK, Matrix.mul_one]
    _ = _ := Dim.signFrame_conjugates n eta s

private theorem identity_unitary : (1 : M3) ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  (Matrix.unitaryGroup (Fin 3) ℂ).one_mem

private theorem rawBranch3_identity (eta : ℝ) (s : Bool) :
    rawBranch3 1 eta s = signBranch3 eta s := by
  simp only [rawBranch3, ordinaryOracle3, one_mul]
  exact signFrame3_conjugates eta s

section Protocol

variable (n : ℕ) (K : Dim.M n) (theta phi : ℝ)
  (hc0 : 0 ≤ Real.cos (phi - theta))

/-- Small known feedback lifted to the whole space, after actual K correction.
There is no true-parameter argument. -/
def feedback (stage : ℕ) (s : Bool) : Dim.M n :=
  Qatlib.Concepts.AmplitudeCore.InvFreePhase.frameUnitary (frame n) (feedbackMatrix 1 identity_unitary theta phi hc0 stage s) *
    correction n K s

theorem feedback_unitary (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (stage : ℕ) (s : Bool) :
    feedback n K theta phi hc0 stage s ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ := by
  exact (Matrix.unitaryGroup (Fin (3 + n)) ℂ).mul_mem
    (Qatlib.Concepts.AmplitudeCore.InvFreePhase.frameUnitary_unitary (frame n) (frame_gram n) _
      (feedbackMatrix_spec 1 identity_unitary theta phi hc0 stage s).1)
    (correction_unitary n K hK s)

/-- Actual one-query operator intertwining, valid despite full-space K mixing. -/
theorem feedback_raw_frame (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (eta : ℝ) (stage : ℕ) (s : Bool) :
    feedback n K theta phi hc0 stage s * Dim.rawBranch n K eta s * frame n =
      frame n * (feedbackMatrix 1 identity_unitary theta phi hc0 stage s * rawBranch3 1 eta s) := by
  unfold feedback
  calc
    _ = Qatlib.Concepts.AmplitudeCore.InvFreePhase.frameUnitary (frame n)
        (feedbackMatrix 1 identity_unitary theta phi hc0 stage s) *
        (correction n K s * Dim.rawBranch n K eta s) * frame n := by
      simp only [Matrix.mul_assoc]
    _ = Qatlib.Concepts.AmplitudeCore.InvFreePhase.frameUnitary (frame n)
        (feedbackMatrix 1 identity_unitary theta phi hc0 stage s) *
        (frame n * signBranch3 eta s) := by
      rw [corrected_rawBranch n K hK]
      rw [Matrix.mul_assoc, signRotation_frame]
    _ = _ := by
      rw [← Matrix.mul_assoc, Qatlib.Concepts.AmplitudeCore.InvFreePhase.frameUnitary_frame (frame n) (frame_gram n),
        rawBranch3_identity]
      simp only [Matrix.mul_assoc]

def stepKraus (eta : ℝ) (stage : ℕ) (s : Bool) : Dim.M n :=
  flagWeight • (feedback n K theta phi hc0 stage s * Dim.rawBranch n K eta s)

theorem stepKraus_frame (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (eta : ℝ) (stage : ℕ) (s : Bool) :
    stepKraus n K theta phi hc0 eta stage s * frame n =
      frame n * FreshDeviceKraus.stepKraus 1 identity_unitary theta phi hc0 eta stage s := by
  rw [stepKraus, Matrix.smul_mul, feedback_raw_frame n K theta phi hc0 hK]
  simp only [FreshDeviceKraus.stepKraus, FreshDeviceKraus.stepUnitary, Matrix.mul_smul]

/-- Products execute first sign, then the entire remaining chronological tail. -/
def historyMatrix (eta : ℝ) : (stage T : ℕ) → History T → Dim.M n
  | _, 0, _ => 1
  | stage, T + 1, (s, history) =>
      historyMatrix eta (stage + 1) T history * stepKraus n K theta phi hc0 eta stage s

/-- Every actual whole history intertwines; no final Gram is assumed. -/
theorem historyMatrix_frame (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (eta : ℝ) (stage T : ℕ) (history : History T) :
    historyMatrix n K theta phi hc0 eta stage T history * frame n =
      frame n * FreshDeviceKraus.historyMatrix 1 identity_unitary theta phi hc0 eta stage T history := by
  induction T generalizing stage with
  | zero => simp [historyMatrix, FreshDeviceKraus.historyMatrix]
  | succ T ih =>
      rcases history with ⟨s, history⟩
      change (historyMatrix n K theta phi hc0 eta (stage + 1) T history *
          stepKraus n K theta phi hc0 eta stage s) * frame n =
        frame n * (FreshDeviceKraus.historyMatrix 1 identity_unitary theta phi hc0 eta
          (stage + 1) T history * FreshDeviceKraus.stepKraus 1 identity_unitary theta phi hc0 eta stage s)
      rw [Matrix.mul_assoc, stepKraus_frame n K theta phi hc0 hK,
        ← Matrix.mul_assoc, ih]
      simp only [Matrix.mul_assoc]

/-- The physically weighted actual outputs, on every complete returned history. -/
theorem actual_subnormalized_outputs (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (T : ℕ) (history : History T) :
    historyMatrix n K theta phi hc0 theta 0 T history *ᵥ (frame n *ᵥ anchor) =
        frame n *ᵥ (flagWeight ^ T • leftAt theta phi T) ∧
      historyMatrix n K theta phi hc0 phi 0 T history *ᵥ (frame n *ᵥ anchor) =
        frame n *ᵥ (flagWeight ^ T • rightAt theta phi T) := by
  have hs := FreshDeviceKraus.actual_subnormalized_outputs 1 identity_unitary theta phi hc0 T history
  constructor
  · rw [Matrix.mulVec_mulVec, historyMatrix_frame n K theta phi hc0 hK,
      ← Matrix.mulVec_mulVec, hs.1]
  · rw [Matrix.mulVec_mulVec, historyMatrix_frame n K theta phi hc0 hK,
      ← Matrix.mulVec_mulVec, hs.2]

/-- Every actual history has its physical weight for any normalized input
in the known three-frame, for every true oracle parameter. -/
theorem actual_history_mass (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (eta : ℝ) (stage T : ℕ) (history : History T)
    (x : Fin 3 → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (star (historyMatrix n K theta phi hc0 eta stage T history *ᵥ (frame n *ᵥ x)) ⬝ᵥ
      (historyMatrix n K theta phi hc0 eta stage T history *ᵥ (frame n *ᵥ x))).re =
        (1 / 2 : ℝ) ^ T := by
  have hout : historyMatrix n K theta phi hc0 eta stage T history *ᵥ (frame n *ᵥ x) =
      frame n *ᵥ (FreshDeviceKraus.historyMatrix 1 identity_unitary theta phi hc0 eta stage T history *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, historyMatrix_frame n K theta phi hc0 hK,
      ← Matrix.mulVec_mulVec]
  rw [hout, frame_preserves_inner]
  exact FreshDeviceKraus.historyMatrix_mass 1 identity_unitary theta phi hc0 eta stage T history x hx

/-- Complete physical mass one, summing every actual returned-label history.
No favorable record is selected before the final measurement. -/
theorem actual_history_total_mass (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (eta : ℝ) (stage T : ℕ) (x : Fin 3 → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (∑ history : History T,
      (star (historyMatrix n K theta phi hc0 eta stage T history *ᵥ (frame n *ᵥ x)) ⬝ᵥ
        (historyMatrix n K theta phi hc0 eta stage T history *ᵥ (frame n *ᵥ x))).re) = 1 := by
  have hout (history : History T) :
      historyMatrix n K theta phi hc0 eta stage T history *ᵥ (frame n *ᵥ x) =
      frame n *ᵥ (FreshDeviceKraus.historyMatrix 1 identity_unitary theta phi hc0 eta stage T history *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, historyMatrix_frame n K theta phi hc0 hK,
      ← Matrix.mulVec_mulVec]
  simp_rw [hout, frame_preserves_inner]
  exact FreshDeviceKraus.historyMatrix_total_mass 1 identity_unitary theta phi hc0 eta stage T x hx

/-- The common initial vector is normalized in the actual full data space. -/
theorem initial_normalized : star (frame n *ᵥ anchor) ⬝ᵥ (frame n *ᵥ anchor) = 1 := by
  rw [frame_preserves_inner, FreshDeviceReadout.anchor_normalized]

/-- The final known gate also acts as identity off the frame. -/
def readoutUnitary (T : ℕ) : Dim.M n :=
  Qatlib.Concepts.AmplitudeCore.InvFreePhase.frameUnitary (frame n) (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T)

theorem readoutUnitary_unitary (T : ℕ) :
    readoutUnitary n theta phi hc0 T ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ :=
  Qatlib.Concepts.AmplitudeCore.InvFreePhase.frameUnitary_unitary (frame n) (frame_gram n) _
    (FreshDeviceHelstrom.readoutUnitary_spec theta phi hc0 T).1

/-- Compression of the positive effect; the full complement retains all
directions outside the frame as well. -/
def plusProjector : Dim.M n := frame n * FreshDeviceHelstrom.plusProjector * (frame n)ᴴ
def minusProjector : Dim.M n := 1 - plusProjector n

theorem plusProjector_frame :
    plusProjector n * frame n = frame n * FreshDeviceHelstrom.plusProjector := by
  unfold plusProjector
  rw [Matrix.mul_assoc, frame_gram, Matrix.mul_one]

theorem minusProjector_frame :
    minusProjector n * frame n = frame n * FreshDeviceHelstrom.minusProjector := by
  rw [minusProjector, Matrix.sub_mul, Matrix.one_mul, plusProjector_frame]
  rw [FreshDeviceHelstrom.minusProjector, Matrix.mul_sub, Matrix.mul_one]

theorem projector_pair :
    (plusProjector n)ᴴ = plusProjector n ∧ plusProjector n * plusProjector n = plusProjector n ∧
      (minusProjector n)ᴴ = minusProjector n ∧ minusProjector n * minusProjector n = minusProjector n ∧
      (plusProjector n)ᴴ * plusProjector n + (minusProjector n)ᴴ * minusProjector n = 1 := by
  have hp : (plusProjector n)ᴴ = plusProjector n := by
    simp only [plusProjector, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      FreshDeviceHelstrom.projector_pair.1, Matrix.mul_assoc]
  have hpp : plusProjector n * plusProjector n = plusProjector n := by
    calc
      _ = frame n * (FreshDeviceHelstrom.plusProjector * FreshDeviceHelstrom.plusProjector) * (frame n)ᴴ := by
        unfold plusProjector
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (frame n)ᴴ (frame n),
          frame_gram, Matrix.one_mul]
      _ = _ := by rw [FreshDeviceHelstrom.projector_pair.2.1]; rfl
  have hm : (minusProjector n)ᴴ = minusProjector n := by
    rw [minusProjector, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp]
  have hmm : minusProjector n * minusProjector n = minusProjector n := by
    unfold minusProjector
    simp only [mul_sub, sub_mul, mul_one, one_mul, hpp, sub_self, sub_zero]
  refine ⟨hp, hpp, hm, hmm, ?_⟩
  rw [hp, hm, hpp, hmm, minusProjector]
  calc
    plusProjector n + (1 - plusProjector n) = (1 - plusProjector n) + plusProjector n :=
      add_comm (plusProjector n) (1 - plusProjector n)
    _ = 1 := sub_add_cancel 1 (plusProjector n)

def bornEvent (P : Dim.M n) (x : Fin (3 + n) → ℂ) : ℝ :=
  (star (P *ᵥ x) ⬝ᵥ (P *ᵥ x)).re

def actualReadoutMass (P : Dim.M n) (eta : ℝ) (T : ℕ) : ℝ :=
  ∑ history : History T, bornEvent n P
    (readoutUnitary n theta phi hc0 T *ᵥ
      (historyMatrix n K theta phi hc0 eta 0 T history *ᵥ (frame n *ᵥ anchor)))

/-- Exact Born bridge for either member of the full complete projector pair. -/
theorem actualReadoutMass_bridge (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (eta : ℝ) (T : ℕ) (b : Bool) :
    actualReadoutMass n K theta phi hc0 (if b then plusProjector n else minusProjector n) eta T =
      FreshDeviceHelstrom.actualReadoutMass 1 identity_unitary theta phi hc0
        (if b then FreshDeviceHelstrom.plusProjector else FreshDeviceHelstrom.minusProjector) eta T := by
  unfold actualReadoutMass FreshDeviceHelstrom.actualReadoutMass
  apply Finset.sum_congr rfl
  intro history _
  have hout : historyMatrix n K theta phi hc0 eta 0 T history *ᵥ (frame n *ᵥ anchor) =
      frame n *ᵥ (FreshDeviceKraus.historyMatrix 1 identity_unitary theta phi hc0 eta 0 T history *ᵥ anchor) := by
    rw [Matrix.mulVec_mulVec, historyMatrix_frame n K theta phi hc0 hK,
      ← Matrix.mulVec_mulVec]
  have hU : readoutUnitary n theta phi hc0 T * frame n =
      frame n * FreshDeviceHelstrom.readoutUnitary theta phi hc0 T :=
    Qatlib.Concepts.AmplitudeCore.InvFreePhase.frameUnitary_frame (frame n) (frame_gram n) _
  have hP : (if b then plusProjector n else minusProjector n) * frame n =
      frame n * (if b then FreshDeviceHelstrom.plusProjector else FreshDeviceHelstrom.minusProjector) := by
    cases b
    · exact minusProjector_frame n
    · exact plusProjector_frame n
  have hUv (x : Fin 3 → ℂ) : readoutUnitary n theta phi hc0 T *ᵥ (frame n *ᵥ x) =
      frame n *ᵥ (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, hU, ← Matrix.mulVec_mulVec]
  have hPv (x : Fin 3 → ℂ) :
      (if b then plusProjector n else minusProjector n) *ᵥ (frame n *ᵥ x) =
      frame n *ᵥ ((if b then FreshDeviceHelstrom.plusProjector else FreshDeviceHelstrom.minusProjector) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, hP, ← Matrix.mulVec_mulVec]
  rw [hout, hUv]
  unfold bornEvent FreshDeviceReadout.bornEvent
  rw [hPv, frame_preserves_inner]

/-- Both actual hypotheses have the full attained binary Born curve in the
whole data dimension. Every complete returned history remains in the sum. -/
theorem actual_fullcurve_readout (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (T : ℕ) :
    let q := overlapFloor (Real.cos (phi - theta)) T
    (plusProjector n)ᴴ * plusProjector n + (minusProjector n)ᴴ * minusProjector n = 1 ∧
      actualReadoutMass n K theta phi hc0 (plusProjector n) theta T = successProbability q ∧
      actualReadoutMass n K theta phi hc0 (plusProjector n) phi T = failureProbability q ∧
      actualReadoutMass n K theta phi hc0 (minusProjector n) theta T = failureProbability q ∧
      actualReadoutMass n K theta phi hc0 (minusProjector n) phi T = successProbability q := by
  have hplus (eta : ℝ) : actualReadoutMass n K theta phi hc0 (plusProjector n) eta T =
      FreshDeviceHelstrom.actualReadoutMass 1 identity_unitary theta phi hc0
        FreshDeviceHelstrom.plusProjector eta T := by
    simpa using actualReadoutMass_bridge n K theta phi hc0 hK eta T true
  have hminus (eta : ℝ) : actualReadoutMass n K theta phi hc0 (minusProjector n) eta T =
      FreshDeviceHelstrom.actualReadoutMass 1 identity_unitary theta phi hc0
        FreshDeviceHelstrom.minusProjector eta T := by
    simpa using actualReadoutMass_bridge n K theta phi hc0 hK eta T false
  refine ⟨(projector_pair n).2.2.2.2, ?_⟩
  rw [hplus theta, hplus phi, hminus theta, hminus phi]
  exact (FreshDeviceHelstrom.actual_fullcurve_readout 1 identity_unitary theta phi hc0 T).2.2

end Protocol

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceDimensionAttainment
