import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReference
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKraus
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceHelstrom
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.RectangularPureDistance
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# Causal common controls for actual coherent fresh-device attainment

The incoming flag is absent from each input space. Its returned value selects
a block of a known feedback matrix only after that query. Moving this feedback
to the next pre-query control, and keeping the last feedback in a known
terminal operation, gives the existing `queryRun` language exactly.

All kernels and feedback matrices below are the public actual ones. The
controls have no true-parameter argument. No desired output Gram is a premise.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceCoherentAttainment

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceFeedback FreshDeviceKraus
open scoped BigOperators InnerProductSpace Kronecker

abbrev Index (n : ℕ) : Type := FlagIndex (Fin 3 × PUnit.{1}) n

def initialVector (x : Fin 3 → ℂ) : Space PUnit.{1} 3 0 :=
  WithLp.toLp 2 (fun i : Fin 3 × PUnit.{1} => x i.1)

/-- Append a returned label to the existing public chronological history. -/
def historySnoc : (T : ℕ) → History T → Bool → History (T + 1)
  | 0, _, s => (s, PUnit.unit)
  | T + 1, (s, history), last => (s, historySnoc T history last)

def historyUnsnoc : (T : ℕ) → History (T + 1) → History T × Bool
  | 0, (s, _) => (PUnit.unit, s)
  | T + 1, (s, history) =>
      let p := historyUnsnoc T history
      ((s, p.1), p.2)

theorem historyUnsnoc_snoc (T : ℕ) (history : History T) (s : Bool) :
    historyUnsnoc T (historySnoc T history s) = (history, s) := by
  induction T with
  | zero => cases history; rfl
  | succ T ih =>
      rcases history with ⟨first, history⟩
      simp only [historySnoc, historyUnsnoc, ih]

theorem historySnoc_unsnoc (T : ℕ) (history : History (T + 1)) :
    historySnoc T (historyUnsnoc T history).1 (historyUnsnoc T history).2 = history := by
  induction T with
  | zero =>
      rcases history with ⟨s, history⟩
      cases history
      rfl
  | succ T ih =>
      rcases history with ⟨first, history⟩
      simp only [historyUnsnoc, historySnoc, ih]

def historySnocEquiv (T : ℕ) : History T × Bool ≃ History (T + 1) where
  toFun p := historySnoc T p.1 p.2
  invFun := historyUnsnoc T
  left_inv p := historyUnsnoc_snoc T p.1 p.2
  right_inv := historySnoc_unsnoc T

/-- Coordinates retain the newest returned flag outermost; history arguments
remain chronological. This is only a packing of actual branch amplitudes. -/
def stackState : (T : ℕ) → (History T → Fin 3 → ℂ) → Index T → ℂ
  | 0, f => fun i => f PUnit.unit i.1
  | T + 1, f => Sum.elim
      (stackState T (fun history => f (historySnoc T history false)))
      (stackState T (fun history => f (historySnoc T history true)))

/-- Packing retains every history and every data coordinate exactly once. -/
theorem stackState_sum_normSq (T : ℕ) (f : History T → Fin 3 → ℂ) :
    ∑ i : Index T, ‖stackState T f i‖ ^ 2 =
      ∑ history : History T, ∑ j : Fin 3, ‖f history j‖ ^ 2 := by
  induction T with
  | zero =>
      change (∑ i : Fin 3 × PUnit.{1}, ‖f PUnit.unit i.1‖ ^ 2) =
        ∑ history : PUnit.{1}, ∑ j : Fin 3, ‖f history j‖ ^ 2
      simp [Fintype.sum_prod_type]
  | succ T ih =>
      change (∑ i : Index T ⊕ Index T,
        ‖Sum.elim
          (stackState T (fun history => f (historySnoc T history false)))
          (stackState T (fun history => f (historySnoc T history true))) i‖ ^ 2) = _
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [ih, ih]
      have he := (historySnocEquiv T).sum_comp
        (fun history : History (T + 1) => ∑ j : Fin 3, ‖f history j‖ ^ 2)
      rw [Fintype.sum_prod_type] at he
      simp only [Fintype.sum_bool] at he
      rw [← he]
      change
        (∑ history : History T, ∑ j : Fin 3, ‖f (historySnoc T history false) j‖ ^ 2) +
          (∑ history : History T, ∑ j : Fin 3, ‖f (historySnoc T history true) j‖ ^ 2) =
        ∑ history : History T,
          ((∑ j : Fin 3, ‖f (historySnoc T history true) j‖ ^ 2) +
            (∑ j : Fin 3, ‖f (historySnoc T history false) j‖ ^ 2))
      rw [Finset.sum_add_distrib, add_comm]

/-- A repeated data operator acts separately on every actual history sector. -/
theorem liftMatrix_stackState (A : M3) (T : ℕ) (f : History T → Fin 3 → ℂ) :
    liftMatrix PUnit.{1} A T *ᵥ stackState T f =
      stackState T (fun history => A *ᵥ f history) := by
  induction T with
  | zero =>
      change (A ⊗ₖ (1 : Matrix PUnit.{1} PUnit.{1} ℂ)) *ᵥ
          (fun i : Fin 3 × PUnit.{1} => f PUnit.unit i.1) =
        (fun i : Fin 3 × PUnit.{1} => (A *ᵥ f PUnit.unit) i.1)
      ext i
      rcases i with ⟨i, refPoint⟩
      cases refPoint
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  | succ T ih =>
      change Matrix.fromBlocks (liftMatrix PUnit.{1} A T) 0 0 (liftMatrix PUnit.{1} A T) *ᵥ
          Sum.elim
            (stackState T (fun history => f (historySnoc T history false)))
            (stackState T (fun history => f (historySnoc T history true))) = _
      rw [Matrix.fromBlocks_mulVec]
      simp only [stackState, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
        Matrix.zero_mulVec, add_zero, zero_add, ih]

section Protocol

variable (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
  (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))

/-- The newest, already returned flag selects a known data feedback. -/
def postFeedbackMatrix (n : ℕ) : Matrix (Index (n + 1)) (Index (n + 1)) ℂ :=
  Matrix.fromBlocks
    (liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n false) n) 0 0
    (liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n true) n)

theorem postFeedbackMatrix_gram (n : ℕ) :
    (postFeedbackMatrix K hK theta phi hc0 n)ᴴ *
      postFeedbackMatrix K hK theta phi hc0 n = 1 := by
  have hblock (s : Bool) :
      (liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n s) n)ᴴ *
        liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n s) n = 1 := by
    have hF : (feedbackMatrix K hK theta phi hc0 n s)ᴴ *
        feedbackMatrix K hK theta phi hc0 n s = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        (feedbackMatrix_spec K hK theta phi hc0 n s).1.1
    rw [liftMatrix_cross, hF, liftMatrix_one]
  change
    (Matrix.fromBlocks
      (liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n false) n) 0 0
      (liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n true) n))ᴴ *
      Matrix.fromBlocks
        (liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n false) n) 0 0
        (liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n true) n) =
      (1 : Matrix (Index n ⊕ Index n) (Index n ⊕ Index n) ℂ)
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  change Matrix.fromBlocks
      ((liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n false) n)ᴴ *
        liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n false) n) 0 0
      ((liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n true) n)ᴴ *
        liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n true) n) =
    (1 : Matrix (Index n ⊕ Index n) (Index n ⊕ Index n) ℂ)
  rw [hblock false, hblock true]
  exact Matrix.fromBlocks_one (l := Index n) (m := Index n) (α := ℂ)

def postFeedbackIso (n : ℕ) : Space PUnit.{1} 3 (n + 1) →ₗᵢ[ℂ] Space PUnit.{1} 3 (n + 1) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (postFeedbackMatrix K hK theta phi hc0 n)
    (postFeedbackMatrix_gram K hK theta phi hc0 n)

/-- The zero-th control is identity; later controls use only the preceding
call's returned flag. There is deliberately no true-parameter argument. -/
def coherentControl : (n : ℕ) → Space PUnit.{1} 3 n →ₗᵢ[ℂ] Space PUnit.{1} 3 n
  | 0 => LinearIsometry.id
  | n + 1 => postFeedbackIso K hK theta phi hc0 n

/-- Direct chronological execution with each known feedback after its query. -/
def closedLoopRun (eta : ℝ) (x : Fin 3 → ℂ) : (n : ℕ) → Space PUnit.{1} 3 n
  | 0 => initialVector x
  | n + 1 => postFeedbackIso K hK theta phi hc0 n
      (queryIso3 PUnit.{1} K hK eta n (closedLoopRun eta x n))

/-- Moving post-query feedback to the next control and the final operation
preserves the actual state, for every oracle parameter and every input. -/
theorem delayed_controls_run (eta : ℝ) (x : Fin 3 → ℂ) (T : ℕ) :
    coherentControl K hK theta phi hc0 T
      (queryRun (queryIso3 PUnit.{1} K hK eta) (coherentControl K hK theta phi hc0)
        (initialVector x) T) = closedLoopRun K hK theta phi hc0 eta x T := by
  induction T with
  | zero => rfl
  | succ T ih =>
      change postFeedbackIso K hK theta phi hc0 T
        (queryIso3 PUnit.{1} K hK eta T
          (coherentControl K hK theta phi hc0 T
            (queryRun (queryIso3 PUnit.{1} K hK eta) (coherentControl K hK theta phi hc0)
              (initialVector x) T))) =
        postFeedbackIso K hK theta phi hc0 T
          (queryIso3 PUnit.{1} K hK eta T (closedLoopRun K hK theta phi hc0 eta x T))
      rw [ih]

/-- One actual raw query followed by returned-flag feedback is exactly the
coherent row stack of the two actual, subnormalized step Kraus matrices. -/
theorem postFeedback_query_matrix (eta : ℝ) (n : ℕ) :
    postFeedbackMatrix K hK theta phi hc0 n * queryMatrix3 PUnit.{1} K eta n =
      Matrix.fromRows
        (liftMatrix PUnit.{1} (stepKraus K hK theta phi hc0 eta n false) n)
        (liftMatrix PUnit.{1} (stepKraus K hK theta phi hc0 eta n true) n) := by
  change
    Matrix.fromBlocks
      (liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n false) n) 0 0
      (liftMatrix PUnit.{1} (feedbackMatrix K hK theta phi hc0 n true) n) *
      (flagWeight • Matrix.fromRows
        (liftMatrix PUnit.{1} (rawBranch3 K eta false) n)
        (liftMatrix PUnit.{1} (rawBranch3 K eta true) n)) = _
  rw [Matrix.mul_smul, Matrix.fromBlocks_mul_fromRows]
  simp only [Matrix.zero_mul, add_zero, zero_add]
  rw [← liftMatrix_mul, ← liftMatrix_mul]
  simp only [stepKraus, stepUnitary, liftMatrix_smul]
  ext i j
  cases i <;> rfl

/-- Appending the most recently returned label puts its actual step on the
left of the previous chronological product. -/
theorem historyMatrix_snoc (eta : ℝ) (n T : ℕ) (history : History T) (s : Bool) :
    historyMatrix K hK theta phi hc0 eta n (T + 1) (historySnoc T history s) =
      stepKraus K hK theta phi hc0 eta (n + T) s *
        historyMatrix K hK theta phi hc0 eta n T history := by
  induction T generalizing n with
  | zero =>
      cases history
      simp [historySnoc, historyMatrix]
  | succ T ih =>
      rcases history with ⟨first, history⟩
      simp only [historySnoc, historyMatrix, ih]
      rw [show n + 1 + T = n + (T + 1) by omega]
      exact Matrix.mul_assoc _ _ _

/-- The actual closed loop is the coherent packing of all public, physically
weighted chronological Kraus products, for every true oracle and every input. -/
theorem closedLoopRun_stack (eta : ℝ) (x : Fin 3 → ℂ) (T : ℕ) :
    (closedLoopRun K hK theta phi hc0 eta x T).ofLp =
      stackState T (fun history => historyMatrix K hK theta phi hc0 eta 0 T history *ᵥ x) := by
  induction T with
  | zero =>
      change (fun i : Fin 3 × PUnit.{1} => x i.1) =
        (fun i : Fin 3 × PUnit.{1} => ((1 : M3) *ᵥ x) i.1)
      simp only [Matrix.one_mulVec]
  | succ T ih =>
      change postFeedbackMatrix K hK theta phi hc0 T *ᵥ
          (queryMatrix3 PUnit.{1} K eta T *ᵥ (closedLoopRun K hK theta phi hc0 eta x T).ofLp) = _
      rw [Matrix.mulVec_mulVec, postFeedback_query_matrix]
      have hRows :
          Matrix.fromRows
              (liftMatrix PUnit.{1} (stepKraus K hK theta phi hc0 eta T false) T)
              (liftMatrix PUnit.{1} (stepKraus K hK theta phi hc0 eta T true) T) *ᵥ
            (closedLoopRun K hK theta phi hc0 eta x T).ofLp =
          Sum.elim
            (liftMatrix PUnit.{1} (stepKraus K hK theta phi hc0 eta T false) T *ᵥ
              (closedLoopRun K hK theta phi hc0 eta x T).ofLp)
            (liftMatrix PUnit.{1} (stepKraus K hK theta phi hc0 eta T true) T *ᵥ
              (closedLoopRun K hK theta phi hc0 eta x T).ofLp) := by
        ext i
        cases i <;> rfl
      refine hRows.trans ?_
      rw [ih]
      rw [liftMatrix_stackState, liftMatrix_stackState]
      simp only [stackState, historyMatrix_snoc, zero_add, ← Matrix.mulVec_mulVec]

/-- The delayed-control generic raw query run reaches exactly the same entire
coherent history stack after its last known feedback. -/
theorem actual_queryRun_stack (eta : ℝ) (x : Fin 3 → ℂ) (T : ℕ) :
    (coherentControl K hK theta phi hc0 T
      (queryRun (queryIso3 PUnit.{1} K hK eta) (coherentControl K hK theta phi hc0)
        (initialVector x) T)).ofLp =
      stackState T (fun history => historyMatrix K hK theta phi hc0 eta 0 T history *ᵥ x) := by
  rw [delayed_controls_run, closedLoopRun_stack]

def readoutDataIso (T : ℕ) : Space PUnit.{1} 3 T →ₗᵢ[ℂ] Space PUnit.{1} 3 T :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.matrixIsometry (liftMatrix PUnit.{1} (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T) T) (by
    have hU : (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T)ᴴ *
        FreshDeviceHelstrom.readoutUnitary theta phi hc0 T = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        (FreshDeviceHelstrom.readoutUnitary_spec theta phi hc0 T).1.1
    rw [liftMatrix_cross, hU, liftMatrix_one])

/-- A common final known isometry: last feedback, then the public Helstrom gate.
It has no true-parameter argument and does not choose a subset of histories. -/
def terminalReadoutIso (T : ℕ) : Space PUnit.{1} 3 T →ₗᵢ[ℂ] Space PUnit.{1} 3 T :=
  (readoutDataIso theta phi hc0 T).comp (coherentControl K hK theta phi hc0 T)

theorem terminalReadout_stack (eta : ℝ) (x : Fin 3 → ℂ) (T : ℕ) :
    (terminalReadoutIso K hK theta phi hc0 T
      (queryRun (queryIso3 PUnit.{1} K hK eta) (coherentControl K hK theta phi hc0)
        (initialVector x) T)).ofLp =
      stackState T (fun history => FreshDeviceHelstrom.readoutUnitary theta phi hc0 T *ᵥ
        (historyMatrix K hK theta phi hc0 eta 0 T history *ᵥ x)) := by
  change liftMatrix PUnit.{1} (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T) T *ᵥ
      (coherentControl K hK theta phi hc0 T
        (queryRun (queryIso3 PUnit.{1} K hK eta) (coherentControl K hK theta phi hc0)
          (initialVector x) T)).ofLp = _
  rw [actual_queryRun_stack, liftMatrix_stackState]

theorem initial_anchor_norm : ‖initialVector anchor‖ = 1 := by
  have hsq : ‖initialVector anchor‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin 3 × PUnit.{1}, ‖anchor i.1‖ ^ 2) = 1
    norm_num [Fintype.sum_prod_type, FreshDeviceFeedback.anchor, Fin.sum_univ_three,
      Matrix.cons_val_two]
  nlinarith [norm_nonneg (initialVector anchor)]

private theorem bornEvent_eq_sum (P : M3) (x : Fin 3 → ℂ) :
    FreshDeviceReadout.bornEvent P x = ∑ j : Fin 3, ‖(P *ᵥ x) j‖ ^ 2 := by
  change (Qatlib.Foundations.PureStateMath.Inner (P *ᵥ x) (P *ᵥ x)).re = _
  rw [Qatlib.Foundations.PureStateMath.inner_self, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Actual Born event on the coherent generic run: all data/reference/flag
coordinates are included after the common readout and repeated data effect. -/
def coherentReadoutMass (P : M3) (eta : ℝ) (T : ℕ) : ℝ :=
  ∑ i : Index T,
    ‖(liftMatrix PUnit.{1} P T *ᵥ
      (terminalReadoutIso K hK theta phi hc0 T
        (queryRun (queryIso3 PUnit.{1} K hK eta) (coherentControl K hK theta phi hc0)
          (initialVector anchor) T)).ofLp) i‖ ^ 2

/-- The actual generic-run Born mass equals the public complete-history mass.
No target output Gram, mass, or success probability appears among the inputs. -/
theorem actual_coherent_readout_mass (P : M3) (eta : ℝ) (T : ℕ) :
    coherentReadoutMass K hK theta phi hc0 P eta T =
      FreshDeviceHelstrom.actualReadoutMass K hK theta phi hc0 P eta T := by
  unfold coherentReadoutMass
  rw [terminalReadout_stack, liftMatrix_stackState, stackState_sum_normSq]
  unfold FreshDeviceHelstrom.actualReadoutMass
  apply Finset.sum_congr rfl
  intro history _
  exact (bornEvent_eq_sum P _).symm

/-- The four complete Born events of the very same causal generic query run
have the full attained curve already proved for actual Kraus histories. -/
theorem actual_coherent_fullcurve (T : ℕ) :
    let q := overlapFloor (Real.cos (phi - theta)) T
    coherentReadoutMass K hK theta phi hc0 FreshDeviceHelstrom.plusProjector theta T =
        FreshDeviceHelstrom.successProbability q ∧
      coherentReadoutMass K hK theta phi hc0 FreshDeviceHelstrom.plusProjector phi T =
        FreshDeviceHelstrom.failureProbability q ∧
      coherentReadoutMass K hK theta phi hc0 FreshDeviceHelstrom.minusProjector theta T =
        FreshDeviceHelstrom.failureProbability q ∧
      coherentReadoutMass K hK theta phi hc0 FreshDeviceHelstrom.minusProjector phi T =
        FreshDeviceHelstrom.successProbability q := by
  simp only [actual_coherent_readout_mass]
  exact (FreshDeviceHelstrom.actual_fullcurve_readout K hK theta phi hc0 T).2.2

/-- A matrix presentation of the same delayed known control. -/
def controlMatrix : (T : ℕ) → Matrix (Index T) (Index T) ℂ
  | 0 => 1
  | T + 1 => postFeedbackMatrix K hK theta phi hc0 T

theorem controlMatrix_gram (T : ℕ) :
    (controlMatrix K hK theta phi hc0 T)ᴴ * controlMatrix K hK theta phi hc0 T = 1 := by
  cases T with
  | zero => simp [controlMatrix]
  | succ T => exact postFeedbackMatrix_gram K hK theta phi hc0 T

theorem coherentControl_matrix (T : ℕ) (x : Space PUnit.{1} 3 T) :
    coherentControl K hK theta phi hc0 T x =
      (controlMatrix K hK theta phi hc0 T).toEuclideanLin x := by
  cases T with
  | zero =>
      change x = WithLp.toLp 2 ((1 : Matrix (Index 0) (Index 0) ℂ) *ᵥ x.ofLp)
      rw [Matrix.one_mulVec]
  | succ T => rfl

def terminalReadoutMatrix (T : ℕ) : Matrix (Index T) (Index T) ℂ :=
  liftMatrix PUnit.{1} (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T) T *
    controlMatrix K hK theta phi hc0 T

theorem terminalReadoutIso_matrix (T : ℕ) (x : Space PUnit.{1} 3 T) :
    terminalReadoutIso K hK theta phi hc0 T x =
      (terminalReadoutMatrix K hK theta phi hc0 T).toEuclideanLin x := by
  change (liftMatrix PUnit.{1} (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T) T).toEuclideanLin
    (coherentControl K hK theta phi hc0 T x) = _
  rw [coherentControl_matrix]
  change WithLp.toLp 2
      (liftMatrix PUnit.{1} (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T) T *ᵥ
        (controlMatrix K hK theta phi hc0 T *ᵥ x.ofLp)) =
    WithLp.toLp 2 ((liftMatrix PUnit.{1} (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T) T *
      controlMatrix K hK theta phi hc0 T) *ᵥ x.ofLp)
  rw [Matrix.mulVec_mulVec]

theorem terminalReadoutMatrix_gram (T : ℕ) :
    (terminalReadoutMatrix K hK theta phi hc0 T)ᴴ *
      terminalReadoutMatrix K hK theta phi hc0 T = 1 := by
  have hU : (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T)ᴴ *
      FreshDeviceHelstrom.readoutUnitary theta phi hc0 T = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (FreshDeviceHelstrom.readoutUnitary_spec theta phi hc0 T).1.1
  have hL : (liftMatrix PUnit.{1} (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T) T)ᴴ *
      liftMatrix PUnit.{1} (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T) T = 1 := by
    rw [liftMatrix_cross, hU, liftMatrix_one]
  unfold terminalReadoutMatrix
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (controlMatrix K hK theta phi hc0 T)ᴴ *
        ((liftMatrix PUnit.{1} (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T) T)ᴴ *
          liftMatrix PUnit.{1} (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T) T) *
          controlMatrix K hK theta phi hc0 T := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hL, Matrix.mul_one, controlMatrix_gram]

/-- The real final rectangular isometric readout retains both projector
outcomes. A single projector alone is deliberately not called an isometry. -/
def binaryReadoutMatrix (T : ℕ) : Matrix (Index T ⊕ Index T) (Index T) ℂ :=
  Matrix.fromRows
    (liftMatrix PUnit.{1} FreshDeviceHelstrom.plusProjector T * terminalReadoutMatrix K hK theta phi hc0 T)
    (liftMatrix PUnit.{1} FreshDeviceHelstrom.minusProjector T * terminalReadoutMatrix K hK theta phi hc0 T)

theorem binaryReadoutMatrix_gram (T : ℕ) :
    (binaryReadoutMatrix K hK theta phi hc0 T)ᴴ *
      binaryReadoutMatrix K hK theta phi hc0 T = 1 := by
  have hP : (liftMatrix PUnit.{1} FreshDeviceHelstrom.plusProjector T)ᴴ *
        liftMatrix PUnit.{1} FreshDeviceHelstrom.plusProjector T +
      (liftMatrix PUnit.{1} FreshDeviceHelstrom.minusProjector T)ᴴ *
        liftMatrix PUnit.{1} FreshDeviceHelstrom.minusProjector T = 1 := by
    rw [liftMatrix_cross, liftMatrix_cross, ← liftMatrix_add,
      FreshDeviceHelstrom.projector_pair.2.2.2.2, liftMatrix_one]
  unfold binaryReadoutMatrix
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  calc
    _ = (terminalReadoutMatrix K hK theta phi hc0 T)ᴴ *
        ((liftMatrix PUnit.{1} FreshDeviceHelstrom.plusProjector T)ᴴ *
            liftMatrix PUnit.{1} FreshDeviceHelstrom.plusProjector T +
          (liftMatrix PUnit.{1} FreshDeviceHelstrom.minusProjector T)ᴴ *
            liftMatrix PUnit.{1} FreshDeviceHelstrom.minusProjector T) *
        terminalReadoutMatrix K hK theta phi hc0 T := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hP, Matrix.mul_one, terminalReadoutMatrix_gram]

/-- An actual coarse Born event of the complete rectangular final readout. -/
def binaryBornMass (b : Bool) (eta : ℝ) (T : ℕ) : ℝ :=
  ∑ i : Index T,
    ‖(binaryReadoutMatrix K hK theta phi hc0 T *ᵥ
      (queryRun (queryIso3 PUnit.{1} K hK eta) (coherentControl K hK theta phi hc0)
        (initialVector anchor) T).ofLp) (if b then Sum.inl i else Sum.inr i)‖ ^ 2

theorem binaryBornMass_actual (b : Bool) (eta : ℝ) (T : ℕ) :
    binaryBornMass K hK theta phi hc0 b eta T =
      FreshDeviceHelstrom.actualReadoutMass K hK theta phi hc0
        (if b then FreshDeviceHelstrom.plusProjector else FreshDeviceHelstrom.minusProjector) eta T := by
  rw [← actual_coherent_readout_mass]
  have hstate := congrArg WithLp.ofLp (terminalReadoutIso_matrix K hK theta phi hc0 T
    (queryRun (queryIso3 PUnit.{1} K hK eta) (coherentControl K hK theta phi hc0)
      (initialVector anchor) T))
  change (terminalReadoutIso K hK theta phi hc0 T
      (queryRun (queryIso3 PUnit.{1} K hK eta) (coherentControl K hK theta phi hc0)
        (initialVector anchor) T)).ofLp =
    terminalReadoutMatrix K hK theta phi hc0 T *ᵥ
      (queryRun (queryIso3 PUnit.{1} K hK eta) (coherentControl K hK theta phi hc0)
        (initialVector anchor) T).ofLp at hstate
  unfold binaryBornMass binaryReadoutMatrix coherentReadoutMass
  rw [Matrix.fromRows_mulVec, hstate]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, Sum.elim_inr,
    ← Matrix.mulVec_mulVec]

/-- Both coarse outcomes of the actual Gram-one rectangular final readout,
for both original hypotheses, attain the public complete Born curve. -/
theorem actual_binary_fullcurve (T : ℕ) :
    let q := overlapFloor (Real.cos (phi - theta)) T
    binaryBornMass K hK theta phi hc0 true theta T = FreshDeviceHelstrom.successProbability q ∧
      binaryBornMass K hK theta phi hc0 true phi T = FreshDeviceHelstrom.failureProbability q ∧
      binaryBornMass K hK theta phi hc0 false theta T = FreshDeviceHelstrom.failureProbability q ∧
      binaryBornMass K hK theta phi hc0 false phi T = FreshDeviceHelstrom.successProbability q := by
  simp only [binaryBornMass_actual, Bool.false_eq_true, ↓reduceIte]
  exact (FreshDeviceHelstrom.actual_fullcurve_readout K hK theta phi hc0 T).2.2

end Protocol

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceCoherentAttainment
