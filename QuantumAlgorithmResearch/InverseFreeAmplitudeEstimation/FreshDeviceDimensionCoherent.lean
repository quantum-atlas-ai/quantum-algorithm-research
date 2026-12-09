import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceCoherentAttainment
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceDimensionAttainment
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.RectangularPureDistance
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

/-!
# All-dimensional ordinary-query circuit ledger and coherent `queryRun` attainment

This module extends the conditional ordinary-query `Circuit` ledger of
`FreshDeviceFeedback` and the causal common-control `queryRun` attainment of
`FreshDeviceCoherentAttainment` from `Fin 3` to every dimension `Fin (3 + n)`:

1. **Counted ordinary-query circuit ledger (`Circuit (Fin (3 + n))`)**:
   Each complete returned-sign history has an explicit unitary circuit word
   `dimFeedbackWord` over `FreshDeviceArbitraryDimension.ordinaryOracle n K eta`
   with `QueryCount = history.length`, executing `dimFeedbackRun` and intertwining
   with the embedded 3D canonical pair via `FreshDeviceDimensionAttainment.frame n`.

2. **Causal common-control `queryRun` attainment on `Fin (3 + n)`**:
   In the exact `queryRun (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta)`
   model of `FreshDeviceArbitraryDimension`, delayed known controls `dimCoherentControl`
   and the Gram-one rectangular binary readout `dimBinaryReadoutMatrix` attain the
   full Helstrom curve on `dimInitialVector n (frame n *ᵥ anchor)` for every
   full-space known unitary `K ∈ U(3 + n)`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceDimensionCoherent

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceFeedback FreshDeviceKraus
open FreshDeviceCoherentAttainment (historySnoc historyUnsnoc historySnocEquiv)
open FreshDeviceHelstrom (successProbability failureProbability)
open scoped BigOperators InnerProductSpace Kronecker

private theorem identity_unitary : (1 : M3) ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  (Matrix.unitaryGroup (Fin 3) ℂ).one_mem

/-! ## Part 1: Ordinary-query `Circuit (Fin (3 + n))` ledger for each history -/

/-- Chronological conditional execution on `Fin (3 + n)`: one full-space raw
device branch and one known full-space feedback unitary for each returned sign.
The true oracle parameter `eta` is not an input to `feedback`. -/
def dimFeedbackRun (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (eta : ℝ) :
    ℕ → List Bool → (Fin (3 + n) → ℂ) → (Fin (3 + n) → ℂ)
  | _, [], x => x
  | step, s :: history, x =>
      dimFeedbackRun n K theta phi hc0 eta (step + 1) history
        (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s *ᵥ
          (FreshDeviceArbitraryDimension.rawBranch n K eta s *ᵥ x))

/-- Exact intertwining of the full-space chronological feedback run with the
three-dimensional feedback run along the isometric frame. -/
theorem dimFeedbackRun_frame (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step : ℕ) (history : List Bool) (x : Fin 3 → ℂ) :
    dimFeedbackRun n K theta phi hc0 eta step history
        (FreshDeviceDimensionAttainment.frame n *ᵥ x) =
      FreshDeviceDimensionAttainment.frame n *ᵥ
        feedbackRun 1 identity_unitary theta phi hc0 eta step history x := by
  induction history generalizing step x with
  | nil => rfl
  | cons s history ih =>
      simp only [dimFeedbackRun, feedbackRun]
      have hstep :
          FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s *ᵥ
            (FreshDeviceArbitraryDimension.rawBranch n K eta s *ᵥ
              (FreshDeviceDimensionAttainment.frame n *ᵥ x)) =
          FreshDeviceDimensionAttainment.frame n *ᵥ
            (feedbackMatrix 1 identity_unitary theta phi hc0 step s *ᵥ
              (rawBranch3 1 eta s *ᵥ x)) := by
        calc
          FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s *ᵥ
              (FreshDeviceArbitraryDimension.rawBranch n K eta s *ᵥ
                (FreshDeviceDimensionAttainment.frame n *ᵥ x))
            = (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s *
                FreshDeviceArbitraryDimension.rawBranch n K eta s *
                FreshDeviceDimensionAttainment.frame n) *ᵥ x := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (FreshDeviceDimensionAttainment.frame n *
                (feedbackMatrix 1 identity_unitary theta phi hc0 step s *
                  rawBranch3 1 eta s)) *ᵥ x := by
              rw [FreshDeviceDimensionAttainment.feedback_raw_frame n K theta phi hc0 hK eta step s]
          _ = FreshDeviceDimensionAttainment.frame n *ᵥ
                (feedbackMatrix 1 identity_unitary theta phi hc0 step s *ᵥ
                  (rawBranch3 1 eta s *ᵥ x)) := by
              simp only [Matrix.mulVec_mulVec]
      rw [hstep, ih]

theorem actual_dim_feedback_outputs (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (history : List Bool) :
    dimFeedbackRun n K theta phi hc0 theta 0 history
        (FreshDeviceDimensionAttainment.frame n *ᵥ anchor) =
      FreshDeviceDimensionAttainment.frame n *ᵥ leftAt theta phi history.length ∧
    dimFeedbackRun n K theta phi hc0 phi 0 history
        (FreshDeviceDimensionAttainment.frame n *ᵥ anchor) =
      FreshDeviceDimensionAttainment.frame n *ᵥ rightAt theta phi history.length := by
  have h := actual_feedback_outputs 1 identity_unitary theta phi hc0 history
  rw [dimFeedbackRun_frame n K hK theta phi hc0 theta 0 history anchor,
    dimFeedbackRun_frame n K hK theta phi hc0 phi 0 history anchor, h.1, h.2]
  exact ⟨rfl, rfl⟩

/-- Every complete returned history in dimension `3 + n` produces unit terminal
vectors with exact inner product `overlapFloor (Real.cos (phi - theta)) history.length`. -/
theorem actual_dim_feedback_terminal_gram (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (history : List Bool) :
    let x := dimFeedbackRun n K theta phi hc0 theta 0 history
      (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)
    let y := dimFeedbackRun n K theta phi hc0 phi 0 history
      (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)
    star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧
      star x ⬝ᵥ y = (overlapFloor (Real.cos (phi - theta)) history.length : ℂ) := by
  dsimp only
  rw [dimFeedbackRun_frame n K hK theta phi hc0 theta 0 history anchor,
    dimFeedbackRun_frame n K hK theta phi hc0 phi 0 history anchor,
    FreshDeviceDimensionAttainment.frame_preserves_inner,
    FreshDeviceDimensionAttainment.frame_preserves_inner,
    FreshDeviceDimensionAttainment.frame_preserves_inner]
  exact actual_feedback_terminal_gram 1 identity_unitary theta phi hc0 history

/-- Flat conditional circuit word on `Fin (3 + n)` containing the ordinary
oracle once per returned label. -/
def dimFeedbackWord (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) :
    ℕ → List Bool → Circuit (Fin (3 + n))
  | _, [] => []
  | step, s :: history =>
      Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (FreshDeviceArbitraryDimension.signFrame n s) ::
        Qatlib.Foundations.QueryWordCore.Circuit.Step.query ::
        Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (FreshDeviceArbitraryDimension.signFrame n s) ::
        Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s) ::
          dimFeedbackWord n K theta phi hc0 (step + 1) history

theorem dimFeedbackWord_queryCount (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (step : ℕ) (history : List Bool) :
    QueryCount (dimFeedbackWord n K theta phi hc0 step history) = history.length := by
  induction history generalizing step with
  | nil => rfl
  | cons s history ih =>
      simp only [dimFeedbackWord, QueryCount, List.length_cons, ih]

theorem dimFeedbackWord_unitary (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (step : ℕ) (history : List Bool) :
    IsUnitaryCircuit (dimFeedbackWord n K theta phi hc0 step history) := by
  induction history generalizing step with
  | nil => exact isUnitaryCircuit_nil
  | cons s history ih =>
      simp only [dimFeedbackWord, isUnitaryCircuit_gate, isUnitaryCircuit_query]
      exact ⟨FreshDeviceDimensionAttainment.signFrame_unitary n s,
        FreshDeviceDimensionAttainment.signFrame_unitary n s,
        FreshDeviceDimensionAttainment.feedback_unitary n K theta phi hc0 hK step s,
        ih (step + 1)⟩

/-- The counted ordinary-query word on `Fin (3 + n)` executes `dimFeedbackRun`. -/
theorem dimFeedbackWord_run (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (eta : ℝ)
    (step : ℕ) (history : List Bool) (x : Fin (3 + n) → ℂ) :
    Run (FreshDeviceArbitraryDimension.ordinaryOracle n K eta)
        (dimFeedbackWord n K theta phi hc0 step history) x =
      dimFeedbackRun n K theta phi hc0 eta step history x := by
  induction history generalizing step x with
  | nil => rfl
  | cons s history ih =>
      simp only [dimFeedbackWord, Run, ApplyGate, dimFeedbackRun]
      rw [ih]
      congr 1
      simp only [FreshDeviceArbitraryDimension.rawBranch, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private theorem dimFeedbackRun_smul (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (eta : ℝ)
    (step : ℕ) (history : List Bool) (z : ℂ) (x : Fin (3 + n) → ℂ) :
    dimFeedbackRun n K theta phi hc0 eta step history (z • x) =
      z • dimFeedbackRun n K theta phi hc0 eta step history x := by
  induction history generalizing step x with
  | nil => rfl
  | cons s history ih =>
      simp only [dimFeedbackRun, Matrix.mulVec_smul]
      exact ih (step + 1) _

theorem dimHistoryMatrix_apply (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (eta : ℝ)
    (step T : ℕ) (history : History T) (x : Fin (3 + n) → ℂ) :
    FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta step T history *ᵥ x =
      flagWeight ^ T •
        dimFeedbackRun n K theta phi hc0 eta step (historyList history) x := by
  induction T generalizing step x with
  | zero =>
      simp [FreshDeviceDimensionAttainment.historyMatrix, historyList, dimFeedbackRun]
  | succ T ih =>
      rcases history with ⟨s, history⟩
      change (FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta (step + 1) T history *
        FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step s) *ᵥ x = _
      rw [← Matrix.mulVec_mulVec, ih, FreshDeviceDimensionAttainment.stepKraus,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, dimFeedbackRun_smul]
      simp only [historyList, dimFeedbackRun, pow_succ, smul_smul]

theorem actual_dim_history_queryCount (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (step T : ℕ) (history : History T) :
    QueryCount (dimFeedbackWord n K theta phi hc0 step (historyList history)) = T := by
  rw [dimFeedbackWord_queryCount, historyList_length]

/-! ## Part 2: All-dimensional causal common-control `queryRun` attainment -/

abbrev DimIndex (n T : ℕ) : Type := FlagIndex (Fin (3 + n) × PUnit.{1}) T

def dimInitialVector (n : ℕ) (x : Fin (3 + n) → ℂ) : Space PUnit.{1} (3 + n) 0 :=
  WithLp.toLp 2 (fun i : Fin (3 + n) × PUnit.{1} => x i.1)

/-- Packing of complete-history amplitudes on `Fin (3 + n)` with the newest
returned flag outermost. -/
def dimStackState (n : ℕ) : (T : ℕ) → (History T → Fin (3 + n) → ℂ) → DimIndex n T → ℂ
  | 0, f => fun i => f PUnit.unit i.1
  | T + 1, f => Sum.elim
      (dimStackState n T (fun history => f (historySnoc T history false)))
      (dimStackState n T (fun history => f (historySnoc T history true)))

theorem dimStackState_sum_normSq (n T : ℕ) (f : History T → Fin (3 + n) → ℂ) :
    ∑ i : DimIndex n T, ‖dimStackState n T f i‖ ^ 2 =
      ∑ history : History T, ∑ j : Fin (3 + n), ‖f history j‖ ^ 2 := by
  induction T with
  | zero =>
      change (∑ i : Fin (3 + n) × PUnit.{1}, ‖f PUnit.unit i.1‖ ^ 2) =
        ∑ history : PUnit.{1}, ∑ j : Fin (3 + n), ‖f history j‖ ^ 2
      simp [Fintype.sum_prod_type]
  | succ T ih =>
      change (∑ i : DimIndex n T ⊕ DimIndex n T,
        ‖Sum.elim
          (dimStackState n T (fun history => f (historySnoc T history false)))
          (dimStackState n T (fun history => f (historySnoc T history true))) i‖ ^ 2) = _
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [ih, ih]
      have he := (historySnocEquiv T).sum_comp
        (fun history : History (T + 1) => ∑ j : Fin (3 + n), ‖f history j‖ ^ 2)
      rw [Fintype.sum_prod_type] at he
      simp only [Fintype.sum_bool] at he
      rw [← he]
      change
        (∑ history : History T, ∑ j : Fin (3 + n), ‖f (historySnoc T history false) j‖ ^ 2) +
          (∑ history : History T, ∑ j : Fin (3 + n), ‖f (historySnoc T history true) j‖ ^ 2) =
        ∑ history : History T,
          ((∑ j : Fin (3 + n), ‖f (historySnoc T history true) j‖ ^ 2) +
            (∑ j : Fin (3 + n), ‖f (historySnoc T history false) j‖ ^ 2))
      rw [Finset.sum_add_distrib, add_comm]

theorem liftMatrix_dimStackState (n : ℕ) (A : FreshDeviceArbitraryDimension.M n)
    (T : ℕ) (f : History T → Fin (3 + n) → ℂ) :
    liftMatrix PUnit.{1} A T *ᵥ dimStackState n T f =
      dimStackState n T (fun history => A *ᵥ f history) := by
  induction T with
  | zero =>
      change (A ⊗ₖ (1 : Matrix PUnit.{1} PUnit.{1} ℂ)) *ᵥ
          (fun i : Fin (3 + n) × PUnit.{1} => f PUnit.unit i.1) =
        (fun i : Fin (3 + n) × PUnit.{1} => (A *ᵥ f PUnit.unit) i.1)
      ext i
      rcases i with ⟨i, refPoint⟩
      cases refPoint
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  | succ T ih =>
      change Matrix.fromBlocks (liftMatrix PUnit.{1} A T) 0 0 (liftMatrix PUnit.{1} A T) *ᵥ
          Sum.elim
            (dimStackState n T (fun history => f (historySnoc T history false)))
            (dimStackState n T (fun history => f (historySnoc T history true))) = _
      rw [Matrix.fromBlocks_mulVec]
      simp only [dimStackState, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
        Matrix.zero_mulVec, add_zero, zero_add, ih]

/-- The newest, already returned flag selects the known full-space feedback. -/
def dimPostFeedbackMatrix (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (step : ℕ) :
    Matrix (DimIndex n (step + 1)) (DimIndex n (step + 1)) ℂ :=
  Matrix.fromBlocks
    (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step false) step) 0 0
    (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step true) step)

theorem dimPostFeedbackMatrix_gram (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (step : ℕ) :
    (dimPostFeedbackMatrix n K theta phi hc0 step)ᴴ *
      dimPostFeedbackMatrix n K theta phi hc0 step = 1 := by
  have hblock (s : Bool) :
      (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s) step)ᴴ *
        liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s) step = 1 := by
    have hF : (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s)ᴴ *
        FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        (FreshDeviceDimensionAttainment.feedback_unitary n K theta phi hc0 hK step s).1
    rw [liftMatrix_cross, hF, liftMatrix_one]
  change
    (Matrix.fromBlocks
      (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step false) step) 0 0
      (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step true) step))ᴴ *
      Matrix.fromBlocks
        (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step false) step) 0 0
        (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step true) step) =
      (1 : Matrix (DimIndex n step ⊕ DimIndex n step) (DimIndex n step ⊕ DimIndex n step) ℂ)
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  change Matrix.fromBlocks
      ((liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step false) step)ᴴ *
        liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step false) step) 0 0
      ((liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step true) step)ᴴ *
        liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step true) step) =
    (1 : Matrix (DimIndex n step ⊕ DimIndex n step) (DimIndex n step ⊕ DimIndex n step) ℂ)
  rw [hblock false, hblock true]
  exact Matrix.fromBlocks_one (l := DimIndex n step) (m := DimIndex n step) (α := ℂ)

def dimPostFeedbackIso (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (step : ℕ) :
    Space PUnit.{1} (3 + n) (step + 1) →ₗᵢ[ℂ] Space PUnit.{1} (3 + n) (step + 1) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (dimPostFeedbackMatrix n K theta phi hc0 step)
    (dimPostFeedbackMatrix_gram n K hK theta phi hc0 step)

/-- Causal common controls on `Fin (3 + n)`: step 0 is the identity, and step
`step + 1` applies the known feedback controlled by the preceding returned flag. -/
def dimCoherentControl (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) :
    (step : ℕ) → Space PUnit.{1} (3 + n) step →ₗᵢ[ℂ] Space PUnit.{1} (3 + n) step
  | 0 => LinearIsometry.id
  | step + 1 => dimPostFeedbackIso n K hK theta phi hc0 step

def dimClosedLoopRun (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (x : Fin (3 + n) → ℂ) : (step : ℕ) → Space PUnit.{1} (3 + n) step
  | 0 => dimInitialVector n x
  | step + 1 => dimPostFeedbackIso n K hK theta phi hc0 step
      (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta step
        (dimClosedLoopRun n K hK theta phi hc0 eta x step))

theorem dimDelayed_controls_run (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (x : Fin (3 + n) → ℂ) (T : ℕ) :
    dimCoherentControl n K hK theta phi hc0 T
      (queryRun (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta)
        (dimCoherentControl n K hK theta phi hc0)
        (dimInitialVector n x) T) =
      dimClosedLoopRun n K hK theta phi hc0 eta x T := by
  induction T with
  | zero => rfl
  | succ T ih =>
      change dimPostFeedbackIso n K hK theta phi hc0 T
        (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta T
          (dimCoherentControl n K hK theta phi hc0 T
            (queryRun (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta)
              (dimCoherentControl n K hK theta phi hc0)
              (dimInitialVector n x) T))) =
        dimPostFeedbackIso n K hK theta phi hc0 T
          (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta T
            (dimClosedLoopRun n K hK theta phi hc0 eta x T))
      rw [ih]

theorem dimPostFeedback_query_matrix (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step : ℕ) :
    dimPostFeedbackMatrix n K theta phi hc0 step *
        FreshDeviceArbitraryDimension.queryMatrix PUnit.{1} n K eta step =
      Matrix.fromRows
        (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step false) step)
        (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step true) step) := by
  change
    Matrix.fromBlocks
      (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step false) step) 0 0
      (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step true) step) *
      (flagWeight • Matrix.fromRows
        (liftMatrix PUnit.{1} (FreshDeviceArbitraryDimension.rawBranch n K eta false) step)
        (liftMatrix PUnit.{1} (FreshDeviceArbitraryDimension.rawBranch n K eta true) step)) = _
  rw [Matrix.mul_smul, Matrix.fromBlocks_mul_fromRows]
  simp only [Matrix.zero_mul, add_zero, zero_add]
  rw [← liftMatrix_mul, ← liftMatrix_mul]
  simp only [FreshDeviceDimensionAttainment.stepKraus, liftMatrix_smul]
  ext i j
  cases i <;> rfl

theorem dimHistoryMatrix_snoc (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step T : ℕ) (history : History T) (s : Bool) :
    FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta step (T + 1)
        (historySnoc T history s) =
      FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta (step + T) s *
        FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta step T history := by
  induction T generalizing step with
  | zero =>
      cases history
      simp [historySnoc, FreshDeviceDimensionAttainment.historyMatrix]
  | succ T ih =>
      rcases history with ⟨first, history⟩
      simp only [historySnoc, FreshDeviceDimensionAttainment.historyMatrix, ih]
      rw [show step + 1 + T = step + (T + 1) by omega]
      exact Matrix.mul_assoc _ _ _

theorem dimClosedLoopRun_stack (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (x : Fin (3 + n) → ℂ) (T : ℕ) :
    (dimClosedLoopRun n K hK theta phi hc0 eta x T).ofLp =
      dimStackState n T (fun history =>
        FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta 0 T history *ᵥ x) := by
  induction T with
  | zero =>
      change (fun i : Fin (3 + n) × PUnit.{1} => x i.1) =
        (fun i : Fin (3 + n) × PUnit.{1} => ((1 : FreshDeviceArbitraryDimension.M n) *ᵥ x) i.1)
      simp only [Matrix.one_mulVec]
  | succ T ih =>
      change dimPostFeedbackMatrix n K theta phi hc0 T *ᵥ
          (FreshDeviceArbitraryDimension.queryMatrix PUnit.{1} n K eta T *ᵥ
            (dimClosedLoopRun n K hK theta phi hc0 eta x T).ofLp) = _
      rw [Matrix.mulVec_mulVec, dimPostFeedback_query_matrix]
      have hRows :
          Matrix.fromRows
              (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta T false) T)
              (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta T true) T) *ᵥ
            (dimClosedLoopRun n K hK theta phi hc0 eta x T).ofLp =
          Sum.elim
            (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta T false) T *ᵥ
              (dimClosedLoopRun n K hK theta phi hc0 eta x T).ofLp)
            (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta T true) T *ᵥ
              (dimClosedLoopRun n K hK theta phi hc0 eta x T).ofLp) := by
        ext i
        cases i <;> rfl
      refine hRows.trans ?_
      rw [ih]
      rw [liftMatrix_dimStackState, liftMatrix_dimStackState]
      simp only [dimStackState, dimHistoryMatrix_snoc, zero_add, ← Matrix.mulVec_mulVec]

theorem actual_dim_queryRun_stack (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (x : Fin (3 + n) → ℂ) (T : ℕ) :
    (dimCoherentControl n K hK theta phi hc0 T
      (queryRun (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta)
        (dimCoherentControl n K hK theta phi hc0)
        (dimInitialVector n x) T)).ofLp =
      dimStackState n T (fun history =>
        FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta 0 T history *ᵥ x) := by
  rw [dimDelayed_controls_run, dimClosedLoopRun_stack]

def dimReadoutDataIso (n : ℕ) (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    Space PUnit.{1} (3 + n) T →ₗᵢ[ℂ] Space PUnit.{1} (3 + n) T :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry
    (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T) T) (by
      have hU : (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T)ᴴ *
          FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using
          (FreshDeviceDimensionAttainment.readoutUnitary_unitary n theta phi hc0 T).1
      rw [liftMatrix_cross, hU, liftMatrix_one])

def dimTerminalReadoutIso (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    Space PUnit.{1} (3 + n) T →ₗᵢ[ℂ] Space PUnit.{1} (3 + n) T :=
  (dimReadoutDataIso n theta phi hc0 T).comp (dimCoherentControl n K hK theta phi hc0 T)

theorem dimTerminalReadout_stack (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (x : Fin (3 + n) → ℂ) (T : ℕ) :
    (dimTerminalReadoutIso n K hK theta phi hc0 T
      (queryRun (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta)
        (dimCoherentControl n K hK theta phi hc0)
        (dimInitialVector n x) T)).ofLp =
      dimStackState n T (fun history =>
        FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T *ᵥ
          (FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta 0 T history *ᵥ x)) := by
  change liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T) T *ᵥ
      (dimCoherentControl n K hK theta phi hc0 T
        (queryRun (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta)
          (dimCoherentControl n K hK theta phi hc0)
          (dimInitialVector n x) T)).ofLp = _
  rw [actual_dim_queryRun_stack, liftMatrix_dimStackState]

private theorem dotProduct_self_re_eq_sum_normSq {I : Type*} [Fintype I] [DecidableEq I]
    (y : I → ℂ) :
    (star y ⬝ᵥ y).re = ∑ j : I, ‖y j‖ ^ 2 := by
  change (Qatlib.Foundations.PureStateMath.Inner y y).re = _
  rw [Qatlib.Foundations.PureStateMath.inner_self, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- The embedded initial state `dimInitialVector n (frame n *ᵥ anchor)` has unit
Hilbert norm in `Space PUnit.{1} (3 + n) 0`. -/
theorem dimInitial_anchor_norm (n : ℕ) :
    ‖dimInitialVector n (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)‖ = 1 := by
  have hsq : ‖dimInitialVector n (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum :
        (∑ i : Fin (3 + n) × PUnit.{1},
          ‖(FreshDeviceDimensionAttainment.frame n *ᵥ anchor) i.1‖ ^ 2) =
        ∑ j : Fin (3 + n), ‖(FreshDeviceDimensionAttainment.frame n *ᵥ anchor) j‖ ^ 2 := by
      simp [Fintype.sum_prod_type]
    change (∑ i : Fin (3 + n) × PUnit.{1},
      ‖(FreshDeviceDimensionAttainment.frame n *ᵥ anchor) i.1‖ ^ 2) = 1
    rw [hsum, ← dotProduct_self_re_eq_sum_normSq,
      FreshDeviceDimensionAttainment.initial_normalized n, Complex.one_re]
  nlinarith [norm_nonneg (dimInitialVector n (FreshDeviceDimensionAttainment.frame n *ᵥ anchor))]

def dimCoherentReadoutMass (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (P : FreshDeviceArbitraryDimension.M n) (eta : ℝ) (T : ℕ) : ℝ :=
  ∑ i : DimIndex n T,
    ‖(liftMatrix PUnit.{1} P T *ᵥ
      (dimTerminalReadoutIso n K hK theta phi hc0 T
        (queryRun (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta)
          (dimCoherentControl n K hK theta phi hc0)
          (dimInitialVector n (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)) T)).ofLp) i‖ ^ 2

theorem actual_dim_coherent_readout_mass (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (P : FreshDeviceArbitraryDimension.M n) (eta : ℝ) (T : ℕ) :
    dimCoherentReadoutMass n K hK theta phi hc0 P eta T =
      FreshDeviceDimensionAttainment.actualReadoutMass n K theta phi hc0 P eta T := by
  unfold dimCoherentReadoutMass
  rw [dimTerminalReadout_stack, liftMatrix_dimStackState, dimStackState_sum_normSq]
  unfold FreshDeviceDimensionAttainment.actualReadoutMass
  apply Finset.sum_congr rfl
  intro history _
  exact (dotProduct_self_re_eq_sum_normSq _).symm

theorem actual_dim_coherent_fullcurve (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    let q := overlapFloor (Real.cos (phi - theta)) T
    dimCoherentReadoutMass n K hK theta phi hc0 (FreshDeviceDimensionAttainment.plusProjector n) theta T =
        successProbability q ∧
      dimCoherentReadoutMass n K hK theta phi hc0 (FreshDeviceDimensionAttainment.plusProjector n) phi T =
        failureProbability q ∧
      dimCoherentReadoutMass n K hK theta phi hc0 (FreshDeviceDimensionAttainment.minusProjector n) theta T =
        failureProbability q ∧
      dimCoherentReadoutMass n K hK theta phi hc0 (FreshDeviceDimensionAttainment.minusProjector n) phi T =
        successProbability q := by
  simp only [actual_dim_coherent_readout_mass]
  exact (FreshDeviceDimensionAttainment.actual_fullcurve_readout n K theta phi hc0 hK T).2

def dimControlMatrix (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) :
    (T : ℕ) → Matrix (DimIndex n T) (DimIndex n T) ℂ
  | 0 => 1
  | T + 1 => dimPostFeedbackMatrix n K theta phi hc0 T

theorem dimControlMatrix_gram (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    (dimControlMatrix n K theta phi hc0 T)ᴴ *
      dimControlMatrix n K theta phi hc0 T = 1 := by
  cases T with
  | zero => simp [dimControlMatrix]
  | succ T => exact dimPostFeedbackMatrix_gram n K hK theta phi hc0 T

theorem dimCoherentControl_matrix (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (T : ℕ) (x : Space PUnit.{1} (3 + n) T) :
    dimCoherentControl n K hK theta phi hc0 T x =
      (dimControlMatrix n K theta phi hc0 T).toEuclideanLin x := by
  cases T with
  | zero =>
      change x = WithLp.toLp 2 ((1 : Matrix (DimIndex n 0) (DimIndex n 0) ℂ) *ᵥ x.ofLp)
      rw [Matrix.one_mulVec]
  | succ T => rfl

def dimTerminalReadoutMatrix (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    Matrix (DimIndex n T) (DimIndex n T) ℂ :=
  liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T) T *
    dimControlMatrix n K theta phi hc0 T

theorem dimTerminalReadoutIso_matrix (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (T : ℕ) (x : Space PUnit.{1} (3 + n) T) :
    dimTerminalReadoutIso n K hK theta phi hc0 T x =
      (dimTerminalReadoutMatrix n K theta phi hc0 T).toEuclideanLin x := by
  change (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T) T).toEuclideanLin
    (dimCoherentControl n K hK theta phi hc0 T x) = _
  rw [dimCoherentControl_matrix]
  change WithLp.toLp 2
      (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T) T *ᵥ
        (dimControlMatrix n K theta phi hc0 T *ᵥ x.ofLp)) =
    WithLp.toLp 2
      ((liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T) T *
        dimControlMatrix n K theta phi hc0 T) *ᵥ x.ofLp)
  rw [Matrix.mulVec_mulVec]

theorem dimTerminalReadoutMatrix_gram (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    (dimTerminalReadoutMatrix n K theta phi hc0 T)ᴴ *
      dimTerminalReadoutMatrix n K theta phi hc0 T = 1 := by
  have hU : (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T)ᴴ *
      FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (FreshDeviceDimensionAttainment.readoutUnitary_unitary n theta phi hc0 T).1
  have hL : (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T) T)ᴴ *
      liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T) T = 1 := by
    rw [liftMatrix_cross, hU, liftMatrix_one]
  unfold dimTerminalReadoutMatrix
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (dimControlMatrix n K theta phi hc0 T)ᴴ *
        ((liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T) T)ᴴ *
          liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T) T) *
          dimControlMatrix n K theta phi hc0 T := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hL, Matrix.mul_one, dimControlMatrix_gram n K hK theta phi hc0 T]

/-- Rectangular Gram-one final readout on `Fin (3 + n)` retaining both projector
outcomes. -/
def dimBinaryReadoutMatrix (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    Matrix (DimIndex n T ⊕ DimIndex n T) (DimIndex n T) ℂ :=
  Matrix.fromRows
    (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.plusProjector n) T *
      dimTerminalReadoutMatrix n K theta phi hc0 T)
    (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.minusProjector n) T *
      dimTerminalReadoutMatrix n K theta phi hc0 T)

theorem dimBinaryReadoutMatrix_gram (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    (dimBinaryReadoutMatrix n K theta phi hc0 T)ᴴ *
      dimBinaryReadoutMatrix n K theta phi hc0 T = 1 := by
  have hP : (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.plusProjector n) T)ᴴ *
        liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.plusProjector n) T +
      (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.minusProjector n) T)ᴴ *
        liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.minusProjector n) T = 1 := by
    rw [liftMatrix_cross, liftMatrix_cross, ← liftMatrix_add,
      (FreshDeviceDimensionAttainment.projector_pair n).2.2.2.2, liftMatrix_one]
  unfold dimBinaryReadoutMatrix
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  calc
    _ = (dimTerminalReadoutMatrix n K theta phi hc0 T)ᴴ *
        ((liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.plusProjector n) T)ᴴ *
            liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.plusProjector n) T +
          (liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.minusProjector n) T)ᴴ *
            liftMatrix PUnit.{1} (FreshDeviceDimensionAttainment.minusProjector n) T) *
        dimTerminalReadoutMatrix n K theta phi hc0 T := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hP, Matrix.mul_one, dimTerminalReadoutMatrix_gram n K hK theta phi hc0 T]

/-- Coarse Born event of the complete rectangular final readout on `Fin (3 + n)`. -/
def dimBinaryBornMass (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (b : Bool) (eta : ℝ) (T : ℕ) : ℝ :=
  ∑ i : DimIndex n T,
    ‖(dimBinaryReadoutMatrix n K theta phi hc0 T *ᵥ
      (queryRun (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta)
        (dimCoherentControl n K hK theta phi hc0)
        (dimInitialVector n (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)) T).ofLp)
      (if b then Sum.inl i else Sum.inr i)‖ ^ 2

theorem dimBinaryBornMass_actual (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (b : Bool) (eta : ℝ) (T : ℕ) :
    dimBinaryBornMass n K hK theta phi hc0 b eta T =
      FreshDeviceDimensionAttainment.actualReadoutMass n K theta phi hc0
        (if b then FreshDeviceDimensionAttainment.plusProjector n
          else FreshDeviceDimensionAttainment.minusProjector n) eta T := by
  rw [← actual_dim_coherent_readout_mass n K hK theta phi hc0]
  have hstate := congrArg WithLp.ofLp (dimTerminalReadoutIso_matrix n K hK theta phi hc0 T
    (queryRun (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta)
      (dimCoherentControl n K hK theta phi hc0)
      (dimInitialVector n (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)) T))
  change (dimTerminalReadoutIso n K hK theta phi hc0 T
      (queryRun (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta)
        (dimCoherentControl n K hK theta phi hc0)
        (dimInitialVector n (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)) T)).ofLp =
    dimTerminalReadoutMatrix n K theta phi hc0 T *ᵥ
      (queryRun (FreshDeviceArbitraryDimension.queryIso PUnit.{1} n K hK eta)
        (dimCoherentControl n K hK theta phi hc0)
        (dimInitialVector n (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)) T).ofLp at hstate
  unfold dimBinaryBornMass dimBinaryReadoutMatrix dimCoherentReadoutMass
  rw [Matrix.fromRows_mulVec, hstate]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, Sum.elim_inr,
    ← Matrix.mulVec_mulVec]

/-- Both coarse outcomes of the Gram-one rectangular final readout on `Fin (3 + n)`,
for both original hypotheses, attain the complete Helstrom Born curve. -/
theorem actual_dim_binary_fullcurve (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    let q := overlapFloor (Real.cos (phi - theta)) T
    dimBinaryBornMass n K hK theta phi hc0 true theta T =
        successProbability q ∧
      dimBinaryBornMass n K hK theta phi hc0 true phi T =
        failureProbability q ∧
      dimBinaryBornMass n K hK theta phi hc0 false theta T =
        failureProbability q ∧
      dimBinaryBornMass n K hK theta phi hc0 false phi T =
        successProbability q := by
  simp only [dimBinaryBornMass_actual, Bool.false_eq_true, ↓reduceIte]
  exact (FreshDeviceDimensionAttainment.actual_fullcurve_readout n K theta phi hc0 hK T).2

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceDimensionCoherent
