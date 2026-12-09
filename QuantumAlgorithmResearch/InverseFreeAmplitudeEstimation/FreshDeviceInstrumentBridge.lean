import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKraus
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReadout
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceHelstrom
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceDimensionAttainment
import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Typed instruments for the actual fresh-device matrices in 3D and all dimensions `3 + n`

This bridge reuses the public history type and all actual Kraus matrices in both
three dimensions and arbitrary dimensions `Fin (3 + n)`. The typed instruments
are semantic families indexed by the true oracle parameter; they are not free
known-instrument nodes of an oracle-program compiler.

All histories and both final outcomes are retained before classical labels are
forgotten. The final cost consumer connects the same branch matrices to their
ordinary-query conditional words and pays exactly one query per returned label.
Such a word is a conditional unfolding, not advance access to a future label.
No general causal-program compiler or effective gate synthesis is asserted.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceInstrumentBridge

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceFeedback FreshDeviceKraus FreshDeviceReadout
open FreshDeviceHelstrom (successProbability failureProbability)
open scoped BigOperators

private theorem trace_outerProduct_inner_dim {d : ℕ} (x : Fin d → ℂ) :
    Matrix.trace (outerProduct x) = star x ⬝ᵥ x := by
  change Matrix.trace (Matrix.vecMulVec x (star x)) = _
  rw [Matrix.trace_vecMulVec, dotProduct_comm]

private theorem trace_outerProduct_inner (x : Fin 3 → ℂ) :
    Matrix.trace (outerProduct x) = star x ⬝ᵥ x :=
  trace_outerProduct_inner_dim x

private theorem half_pow_cast (T : ℕ) :
    (1 / 2 : ℂ) ^ T = (((1 / 2 : ℝ) ^ T : ℝ) : ℂ) := by
  push_cast
  norm_num

private theorem weight_star_mul : star flagWeight * flagWeight = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [flagWeight, map_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← pow_two, hs]
  norm_num

/-- Reindex a finite Kraus family along an equivalence of outcome types. -/
def relabelKraus {O P : Type*} {D E : ℕ} (e : P ≃ O)
    (K : O → Matrix (Fin E) (Fin D) ℂ) : P → Matrix (Fin E) (Fin D) ℂ :=
  fun p => K (e p)

theorem relabelKraus_complete {O P : Type*} [Fintype O] [Fintype P] {D E : ℕ}
    (e : P ≃ O) (K : O → Matrix (Fin E) (Fin D) ℂ)
    (hK : ∑ o : O, (K o)ᴴ * K o = 1) :
    ∑ p : P, (relabelKraus e K p)ᴴ * relabelKraus e K p = 1 := by
  unfold relabelKraus
  rw [e.sum_comp (fun o : O => (K o)ᴴ * K o)]
  exact hK

/-- The two actual threshold projectors, depending only on the known pair and budget. -/
def readoutInstrument (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (T : ℕ) : Instrument Bool 3 3 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus
    (fun b : Bool => if b then terminalProjector theta phi T
      else complement (leftAt theta phi T)) (by
    simpa only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, terminalProjector] using
      binary_readout_complete (leftAt theta phi T) (terminal_left_normalized theta phi hc0 T))

theorem readoutInstrument_true_prob (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) (x : Fin 3 → ℂ) :
    instrumentProb (readoutInstrument theta phi hc0 T) (outerProduct x) true =
      bornEvent (terminalProjector theta phi T) x := by
  change (Matrix.trace (conjBranch (terminalProjector theta phi T) (outerProduct x))).re = _
  rw [conjBranch_outerProduct, trace_outerProduct_inner]
  rfl

/-- Three-dimensional full-curve terminal Kraus pair: common Helstrom gate followed
by the complete `{plusProjector, minusProjector}` measurement. -/
def terminalProjectorKraus (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (T : ℕ) (b : Bool) : M3 :=
  (if b then FreshDeviceHelstrom.plusProjector
    else FreshDeviceHelstrom.minusProjector) *
    FreshDeviceHelstrom.readoutUnitary theta phi hc0 T

theorem terminalProjectorKraus_complete (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    ∑ b : Bool, (terminalProjectorKraus theta phi hc0 T b)ᴴ *
      terminalProjectorKraus theta phi hc0 T b = (1 : M3) := by
  have hU : (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T)ᴴ *
      FreshDeviceHelstrom.readoutUnitary theta phi hc0 T = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (FreshDeviceHelstrom.readoutUnitary_spec theta phi hc0 T).1.1
  rw [Fintype.sum_bool]
  unfold terminalProjectorKraus
  simp only [Bool.false_eq_true, ↓reduceIte, Matrix.conjTranspose_mul]
  calc
    _ = (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T)ᴴ *
        (FreshDeviceHelstrom.plusProjectorᴴ * FreshDeviceHelstrom.plusProjector +
          FreshDeviceHelstrom.minusProjectorᴴ * FreshDeviceHelstrom.minusProjector) *
        FreshDeviceHelstrom.readoutUnitary theta phi hc0 T := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 := by
      rw [FreshDeviceHelstrom.projector_pair.2.2.2.2, Matrix.mul_one, hU]

/-- Typed 3D binary readout instrument for the full-curve Helstrom measurement. -/
def terminalBinaryInstrument (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (T : ℕ) : Instrument Bool 3 3 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (terminalProjectorKraus theta phi hc0 T)
    (terminalProjectorKraus_complete theta phi hc0 T)

theorem terminalBinaryInstrument_prob_pure (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) (x : Fin 3 → ℂ) (b : Bool) :
    instrumentProb (terminalBinaryInstrument theta phi hc0 T) (outerProduct x) b =
      bornEvent
        (if b then FreshDeviceHelstrom.plusProjector
          else FreshDeviceHelstrom.minusProjector)
        (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T *ᵥ x) := by
  change (Matrix.trace (conjBranch (terminalProjectorKraus theta phi hc0 T b)
    (outerProduct x))).re = _
  rw [conjBranch_outerProduct, trace_outerProduct_inner]
  unfold terminalProjectorKraus bornEvent
  rw [Matrix.mulVec_mulVec]

section Protocol

variable (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
  (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))

/-- Semantic typed device family: the raw query is charged in the ledger below. -/
def stepInstrument (eta : ℝ) (n : ℕ) : Instrument Bool 3 3 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (stepKraus K hK theta phi hc0 eta n)
    (stepKraus_complete K hK theta phi hc0 eta n)

/-- The public chronological products, with their public complete history type. -/
def historyInstrument (eta : ℝ) (n T : ℕ) : Instrument (History T) 3 3 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (historyMatrix K hK theta phi hc0 eta n T)
    (historyMatrix_complete K hK theta phi hc0 eta n T)

/-- This is the existing channel carrier, not a separately defined CP class. -/
def historyChannel (eta : ℝ) (n T : ℕ) : QuantumChannel 3 3 :=
  (historyInstrument K hK theta phi hc0 eta n T).forget

/-- Frozen bridge 1: every branch is the actual Kraus product on every operator. -/
theorem historyInstrument_branch (eta : ℝ) (n T : ℕ) (history : History T) (rho : M3) :
    (historyInstrument K hK theta phi hc0 eta n T).branch history rho =
      historyMatrix K hK theta phi hc0 eta n T history * rho *
        (historyMatrix K hK theta phi hc0 eta n T history)ᴴ := rfl

theorem historyInstrument_branch_pure (eta : ℝ) (n T : ℕ)
    (history : History T) (x : Fin 3 → ℂ) :
    (historyInstrument K hK theta phi hc0 eta n T).branch history (outerProduct x) =
      outerProduct (historyMatrix K hK theta phi hc0 eta n T history *ᵥ x) :=
  conjBranch_outerProduct (historyMatrix K hK theta phi hc0 eta n T history) x

theorem historyInstrument_trace (eta : ℝ) (n T : ℕ) (history : History T) (rho : M3) :
    Matrix.trace ((historyInstrument K hK theta phi hc0 eta n T).branch history rho) =
      (1 / 2 : ℂ) ^ T * Matrix.trace rho := by
  rw [historyInstrument_branch, Matrix.trace_mul_cycle,
    historyMatrix_gram, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

/-- Frozen bridge 2: real branch masses follow from the actual matrix Gram law.
No positivity or desired probability is assumed for this linear identity. -/
theorem historyInstrument_mass (eta : ℝ) (n T : ℕ) (history : History T) (rho : M3) :
    instrumentProb (historyInstrument K hK theta phi hc0 eta n T) rho history =
      (1 / 2 : ℝ) ^ T * (Matrix.trace rho).re := by
  unfold instrumentProb
  rw [historyInstrument_trace, half_pow_cast]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem historyInstrument_mass_density (eta : ℝ) (n T : ℕ) (history : History T)
    (rho : M3) (hrho : IsDensityOperator rho) :
    instrumentProb (historyInstrument K hK theta phi hc0 eta n T) rho history =
      (1 / 2 : ℝ) ^ T := by
  rw [historyInstrument_mass, hrho.2]
  simp

/-- Every complete record is counted, including zero branches of later readout. -/
theorem historyInstrument_total_mass (eta : ℝ) (n T : ℕ) (rho : M3)
    (hrho : IsDensityOperator rho) :
    ∑ history : History T,
      instrumentProb (historyInstrument K hK theta phi hc0 eta n T) rho history = 1 :=
  sum_instrumentProb_isDensityOperator _ hrho

/-- Frozen bridge 3: the next raw-query/feedback step acts before the tail. -/
theorem historyInstrument_seq_branch (eta : ℝ) (n T : ℕ) (s : Bool)
    (history : History T) (rho : M3) :
    (historyInstrument K hK theta phi hc0 eta n (T + 1)).branch (s, history) rho =
      ((stepInstrument K hK theta phi hc0 eta n).seq
        (historyInstrument K hK theta phi hc0 eta (n + 1) T)).branch (s, history) rho := by
  change
    (historyMatrix K hK theta phi hc0 eta (n + 1) T history *
      stepKraus K hK theta phi hc0 eta n s) * rho *
      (historyMatrix K hK theta phi hc0 eta (n + 1) T history *
        stepKraus K hK theta phi hc0 eta n s)ᴴ =
    historyMatrix K hK theta phi hc0 eta (n + 1) T history *
      (stepKraus K hK theta phi hc0 eta n s * rho *
        (stepKraus K hK theta phi hc0 eta n s)ᴴ) *
      (historyMatrix K hK theta phi hc0 eta (n + 1) T history)ᴴ
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Both actual final outcomes and all preceding labels are retained. -/
def jointReadoutInstrument (eta : ℝ) (T : ℕ) : Instrument (History T × Bool) 3 3 :=
  (historyInstrument K hK theta phi hc0 eta 0 T).seq
    (readoutInstrument theta phi hc0 T)

/-- Classical coarse-graining discards the history, without selecting an outcome. -/
def binaryInstrument (eta : ℝ) (T : ℕ) : Instrument Bool 3 3 :=
  (jointReadoutInstrument K hK theta phi hc0 eta T).coarsen Prod.snd

private theorem binaryInstrument_prob_sum (eta : ℝ) (T : ℕ) (rho : M3) (b : Bool) :
    instrumentProb (binaryInstrument K hK theta phi hc0 eta T) rho b =
      ∑ history : History T,
        instrumentProb (jointReadoutInstrument K hK theta phi hc0 eta T) rho (history, b) := by
  rw [binaryInstrument, instrumentProb_coarsen, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro history _
  cases b <;> simp

/-- Frozen bridge 4: the existing typed probability is the actual full-history
Born event for the same known final measurement, for every true parameter. -/
theorem binaryInstrument_readout_event (eta : ℝ) (T : ℕ) :
    instrumentProb (binaryInstrument K hK theta phi hc0 eta T) (outerProduct anchor) true =
      historyReadoutEvent K hK theta phi hc0 eta T := by
  rw [binaryInstrument_prob_sum]
  unfold historyReadoutEvent
  apply Finset.sum_congr rfl
  intro history _
  change instrumentProb
    ((historyInstrument K hK theta phi hc0 eta 0 T).seq
      (readoutInstrument theta phi hc0 T)) (outerProduct anchor) (history, true) = _
  rw [instrumentProb_seq, historyInstrument_branch_pure, readoutInstrument_true_prob]

theorem binaryInstrument_total_mass (eta : ℝ) (T : ℕ) (rho : M3)
    (hrho : IsDensityOperator rho) :
    ∑ b : Bool, instrumentProb (binaryInstrument K hK theta phi hc0 eta T) rho b = 1 :=
  sum_instrumentProb_isDensityOperator _ hrho

/-- A genuine existing Instrument distinguishes the two original hypotheses at
the finite threshold, using the same binary event and every history. -/
theorem actual_threshold_instrument (T : ℕ)
    (hthreshold : ((1 + Real.cos (phi - theta)) / 2) ^ T ≤ 1 / 2) :
    instrumentProb (binaryInstrument K hK theta phi hc0 theta T) (outerProduct anchor) true = 1 ∧
      instrumentProb (binaryInstrument K hK theta phi hc0 phi T) (outerProduct anchor) true = 0 := by
  rw [binaryInstrument_readout_event, binaryInstrument_readout_event]
  exact actual_threshold_readout K hK theta phi hc0 T hthreshold

/-- Full-curve 3D protocol instrument: sequential composition of the complete
history instrument with the Helstrom binary readout instrument, coarse-grained
to the final Boolean outcome. -/
def protocolInstrument (eta : ℝ) (T : ℕ) : Instrument Bool 3 3 :=
  ((historyInstrument K hK theta phi hc0 eta 0 T).seq
    (terminalBinaryInstrument theta phi hc0 T)).coarsen Prod.snd

theorem protocolInstrument_total_mass (eta : ℝ) (T : ℕ) (rho : M3)
    (hrho : IsDensityOperator rho) :
    ∑ b : Bool, instrumentProb (protocolInstrument K hK theta phi hc0 eta T) rho b = 1 :=
  sum_instrumentProb_isDensityOperator _ hrho

theorem protocolInstrument_readout_mass (eta : ℝ) (T : ℕ) (b : Bool) :
    instrumentProb (protocolInstrument K hK theta phi hc0 eta T) (outerProduct anchor) b =
      FreshDeviceHelstrom.actualReadoutMass K hK theta phi hc0
        (if b then FreshDeviceHelstrom.plusProjector
          else FreshDeviceHelstrom.minusProjector) eta T := by
  rw [protocolInstrument, instrumentProb_coarsen, Finset.sum_filter, Fintype.sum_prod_type]
  unfold FreshDeviceHelstrom.actualReadoutMass
  apply Finset.sum_congr rfl
  intro history _
  have hstep (b' : Bool) :
      instrumentProb
        ((historyInstrument K hK theta phi hc0 eta 0 T).seq
          (terminalBinaryInstrument theta phi hc0 T))
        (outerProduct anchor) (history, b') =
      bornEvent
        (if b' then FreshDeviceHelstrom.plusProjector
          else FreshDeviceHelstrom.minusProjector)
        (FreshDeviceHelstrom.readoutUnitary theta phi hc0 T *ᵥ
          (historyMatrix K hK theta phi hc0 eta 0 T history *ᵥ anchor)) := by
    rw [instrumentProb_seq, historyInstrument_branch_pure,
      terminalBinaryInstrument_prob_pure]
  cases b <;> simp [hstep]

theorem protocolInstrument_left_true (T : ℕ) :
    instrumentProb (protocolInstrument K hK theta phi hc0 theta T) (outerProduct anchor) true =
      successProbability (overlapFloor (Real.cos (phi - theta)) T) := by
  rw [protocolInstrument_readout_mass]
  exact (FreshDeviceHelstrom.actual_fullcurve_readout K hK theta phi hc0 T).2.2.1

theorem protocolInstrument_right_true (T : ℕ) :
    instrumentProb (protocolInstrument K hK theta phi hc0 phi T) (outerProduct anchor) true =
      failureProbability (overlapFloor (Real.cos (phi - theta)) T) := by
  rw [protocolInstrument_readout_mass]
  exact (FreshDeviceHelstrom.actual_fullcurve_readout K hK theta phi hc0 T).2.2.2.1

theorem protocolInstrument_left_false (T : ℕ) :
    instrumentProb (protocolInstrument K hK theta phi hc0 theta T) (outerProduct anchor) false =
      failureProbability (overlapFloor (Real.cos (phi - theta)) T) := by
  rw [protocolInstrument_readout_mass]
  exact (FreshDeviceHelstrom.actual_fullcurve_readout K hK theta phi hc0 T).2.2.2.2.1

theorem protocolInstrument_right_false (T : ℕ) :
    instrumentProb (protocolInstrument K hK theta phi hc0 phi T) (outerProduct anchor) false =
      successProbability (overlapFloor (Real.cos (phi - theta)) T) := by
  rw [protocolInstrument_readout_mass]
  exact (FreshDeviceHelstrom.actual_fullcurve_readout K hK theta phi hc0 T).2.2.2.2.2

/-- All four outcome probabilities of the 3D typed `protocolInstrument` on
`outerProduct anchor` attain the exact Helstrom curve. -/
theorem protocolInstrument_fullcurve (T : ℕ) :
    let q := overlapFloor (Real.cos (phi - theta)) T
    instrumentProb (protocolInstrument K hK theta phi hc0 theta T) (outerProduct anchor) true =
        successProbability q ∧
      instrumentProb (protocolInstrument K hK theta phi hc0 phi T) (outerProduct anchor) true =
        failureProbability q ∧
      instrumentProb (protocolInstrument K hK theta phi hc0 theta T) (outerProduct anchor) false =
        failureProbability q ∧
      instrumentProb (protocolInstrument K hK theta phi hc0 phi T) (outerProduct anchor) false =
        successProbability q :=
  ⟨protocolInstrument_left_true K hK theta phi hc0 T,
    protocolInstrument_right_true K hK theta phi hc0 T,
    protocolInstrument_left_false K hK theta phi hc0 T,
    protocolInstrument_right_false K hK theta phi hc0 T⟩

/-- The same typed branch is the weighted output of an actual counted ordinary
query word. The word is a conditional unfolding for a returned history, and is
not an implementation that reads an incoming label before fixing its input. -/
theorem historyInstrument_branch_query_ledger (eta : ℝ) (n T : ℕ)
    (history : History T) (x : Fin 3 → ℂ) :
    (historyInstrument K hK theta phi hc0 eta n T).branch history (outerProduct x) =
      outerProduct (flagWeight ^ T •
        Run (ordinaryOracle3 K eta)
          (feedbackWord K hK theta phi hc0 n (historyList history)) x) ∧
      QueryCount (feedbackWord K hK theta phi hc0 n (historyList history)) = T := by
  constructor
  · rw [historyInstrument_branch_pure, historyMatrix_apply, feedbackWord_run]
  · exact actual_history_queryCount K hK theta phi hc0 n T history

end Protocol

/-! ## All-dimensional typed instruments on `Fin (3 + n)` -/

section ArbitraryDimension

/-- Full-space one-step Kraus Gram identity in dimension `3 + n`. -/
theorem dimStepKraus_gram (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step : ℕ) (s : Bool) :
    (FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step s)ᴴ *
      FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step s =
      (1 / 2 : ℂ) • (1 : FreshDeviceArbitraryDimension.M n) := by
  have hF : (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s)ᴴ *
      FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (FreshDeviceDimensionAttainment.feedback_unitary n K theta phi hc0 hK step s).1
  have hR : (FreshDeviceArbitraryDimension.rawBranch n K eta s)ᴴ *
      FreshDeviceArbitraryDimension.rawBranch n K eta s = 1 := by
    rw [FreshDeviceArbitraryDimension.rawBranch_cross n K hK, sub_self]
    cases s <;> simp [FreshDeviceArbitraryDimension.signRotation,
      FreshDeviceArbitraryDimension.rotation_zero]
  have hU : (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s *
        FreshDeviceArbitraryDimension.rawBranch n K eta s)ᴴ *
      (FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s *
        FreshDeviceArbitraryDimension.rawBranch n K eta s) = 1 := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = (FreshDeviceArbitraryDimension.rawBranch n K eta s)ᴴ *
          ((FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s)ᴴ *
            FreshDeviceDimensionAttainment.feedback n K theta phi hc0 step s) *
          FreshDeviceArbitraryDimension.rawBranch n K eta s := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hF, Matrix.mul_one, hR]
  unfold FreshDeviceDimensionAttainment.stepKraus
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, weight_star_mul, hU]

theorem dimStepKraus_complete (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step : ℕ) :
    ∑ s : Bool,
      (FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step s)ᴴ *
        FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step s =
      (1 : FreshDeviceArbitraryDimension.M n) := by
  simp_rw [dimStepKraus_gram n K hK theta phi hc0 eta step]
  rw [Fintype.sum_bool, ← add_smul]
  norm_num

/-- Full-space complete-history Kraus Gram identity in dimension `3 + n`. -/
theorem dimHistoryMatrix_gram (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step T : ℕ) (history : History T) :
    (FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta step T history)ᴴ *
      FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta step T history =
      (1 / 2 : ℂ) ^ T • (1 : FreshDeviceArbitraryDimension.M n) := by
  induction T generalizing step with
  | zero => simp [FreshDeviceDimensionAttainment.historyMatrix]
  | succ T ih =>
      rcases history with ⟨s, history⟩
      change
        (FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta (step + 1) T history *
          FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step s)ᴴ *
          (FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta (step + 1) T history *
            FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step s) = _
      rw [Matrix.conjTranspose_mul]
      calc
        _ = (FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step s)ᴴ *
            ((FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta (step + 1) T history)ᴴ *
              FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta (step + 1) T history) *
            FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step s := by
          simp only [Matrix.mul_assoc]
        _ = (1 / 2 : ℂ) ^ T •
            ((FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step s)ᴴ *
              FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step s) := by
          rw [ih]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = _ := by
          rw [dimStepKraus_gram n K hK theta phi hc0 eta step s, smul_smul, pow_succ]

/-- Full-space Kraus completeness over all histories in dimension `3 + n`. -/
theorem dimHistoryMatrix_complete (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step T : ℕ) :
    ∑ history : History T,
      (FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta step T history)ᴴ *
        FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta step T history =
      (1 : FreshDeviceArbitraryDimension.M n) := by
  simp_rw [dimHistoryMatrix_gram n K hK theta phi hc0 eta step T]
  rw [← Finset.sum_smul, history_weights_sum, one_smul]

def dimStepInstrument (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step : ℕ) : Instrument Bool (3 + n) (3 + n) :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus
    (FreshDeviceDimensionAttainment.stepKraus n K theta phi hc0 eta step)
    (dimStepKraus_complete n K hK theta phi hc0 eta step)

/-- Typed complete-history instrument in dimension `3 + n`. -/
def dimHistoryInstrument (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step T : ℕ) : Instrument (History T) (3 + n) (3 + n) :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus
    (FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta step T)
    (dimHistoryMatrix_complete n K hK theta phi hc0 eta step T)

theorem dimHistoryInstrument_branch (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step T : ℕ) (history : History T) (ρ : Operator (3 + n)) :
    (dimHistoryInstrument n K hK theta phi hc0 eta step T).branch history ρ =
      FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta step T history * ρ *
        (FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta step T history)ᴴ := rfl

theorem dimHistoryInstrument_branch_pure (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step T : ℕ) (history : History T) (x : Fin (3 + n) → ℂ) :
    (dimHistoryInstrument n K hK theta phi hc0 eta step T).branch history (outerProduct x) =
      outerProduct
        (FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta step T history *ᵥ x) :=
  conjBranch_outerProduct _ x

theorem dimHistoryInstrument_trace (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step T : ℕ) (history : History T) (ρ : Operator (3 + n)) :
    Matrix.trace ((dimHistoryInstrument n K hK theta phi hc0 eta step T).branch history ρ) =
      (1 / 2 : ℂ) ^ T * Matrix.trace ρ := by
  rw [dimHistoryInstrument_branch, Matrix.trace_mul_cycle,
    dimHistoryMatrix_gram n K hK theta phi hc0 eta step T,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

theorem dimHistoryInstrument_mass (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step T : ℕ) (history : History T) (ρ : Operator (3 + n)) :
    instrumentProb (dimHistoryInstrument n K hK theta phi hc0 eta step T) ρ history =
      (1 / 2 : ℝ) ^ T * (Matrix.trace ρ).re := by
  unfold instrumentProb
  rw [dimHistoryInstrument_trace, half_pow_cast]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem dimHistoryInstrument_mass_density (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step T : ℕ) (history : History T)
    (ρ : Operator (3 + n)) (hρ : IsDensityOperator ρ) :
    instrumentProb (dimHistoryInstrument n K hK theta phi hc0 eta step T) ρ history =
      (1 / 2 : ℝ) ^ T := by
  rw [dimHistoryInstrument_mass, hρ.2]
  simp

theorem dimHistoryInstrument_total_mass (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (step T : ℕ) (ρ : Operator (3 + n)) (hρ : IsDensityOperator ρ) :
    ∑ history : History T,
      instrumentProb (dimHistoryInstrument n K hK theta phi hc0 eta step T) ρ history = 1 :=
  sum_instrumentProb_isDensityOperator _ hρ

/-- Full-space terminal Kraus pair in dimension `3 + n`. -/
def dimTerminalProjectorKraus (n : ℕ) (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) (b : Bool) :
    FreshDeviceArbitraryDimension.M n :=
  (if b then FreshDeviceDimensionAttainment.plusProjector n
    else FreshDeviceDimensionAttainment.minusProjector n) *
    FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T

theorem dimTerminalProjectorKraus_complete (n : ℕ) (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    ∑ b : Bool, (dimTerminalProjectorKraus n theta phi hc0 T b)ᴴ *
      dimTerminalProjectorKraus n theta phi hc0 T b =
      (1 : FreshDeviceArbitraryDimension.M n) := by
  have hU : (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T)ᴴ *
      FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (FreshDeviceDimensionAttainment.readoutUnitary_unitary n theta phi hc0 T).1
  rw [Fintype.sum_bool]
  unfold dimTerminalProjectorKraus
  simp only [Bool.false_eq_true, ↓reduceIte, Matrix.conjTranspose_mul]
  calc
    _ = (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T)ᴴ *
        ((FreshDeviceDimensionAttainment.plusProjector n)ᴴ *
            FreshDeviceDimensionAttainment.plusProjector n +
          (FreshDeviceDimensionAttainment.minusProjector n)ᴴ *
            FreshDeviceDimensionAttainment.minusProjector n) *
        FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 := by
      rw [(FreshDeviceDimensionAttainment.projector_pair n).2.2.2.2, Matrix.mul_one, hU]

/-- Typed binary readout instrument in dimension `3 + n`. -/
def dimTerminalBinaryInstrument (n : ℕ) (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) : Instrument Bool (3 + n) (3 + n) :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (dimTerminalProjectorKraus n theta phi hc0 T)
    (dimTerminalProjectorKraus_complete n theta phi hc0 T)

theorem dimTerminalBinaryInstrument_prob_pure (n : ℕ) (theta phi : ℝ)
    (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) (x : Fin (3 + n) → ℂ) (b : Bool) :
    instrumentProb (dimTerminalBinaryInstrument n theta phi hc0 T) (outerProduct x) b =
      FreshDeviceDimensionAttainment.bornEvent n
        (if b then FreshDeviceDimensionAttainment.plusProjector n
          else FreshDeviceDimensionAttainment.minusProjector n)
        (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T *ᵥ x) := by
  change (Matrix.trace (conjBranch (dimTerminalProjectorKraus n theta phi hc0 T b)
    (outerProduct x))).re = _
  rw [conjBranch_outerProduct, trace_outerProduct_inner_dim]
  unfold dimTerminalProjectorKraus FreshDeviceDimensionAttainment.bornEvent
  rw [Matrix.mulVec_mulVec]

/-- Typed full-curve protocol instrument in dimension `3 + n`. -/
def dimProtocolInstrument (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (T : ℕ) : Instrument Bool (3 + n) (3 + n) :=
  ((dimHistoryInstrument n K hK theta phi hc0 eta 0 T).seq
    (dimTerminalBinaryInstrument n theta phi hc0 T)).coarsen Prod.snd

theorem dimProtocolInstrument_total_mass (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (T : ℕ) (ρ : Operator (3 + n)) (hρ : IsDensityOperator ρ) :
    ∑ b : Bool,
      instrumentProb (dimProtocolInstrument n K hK theta phi hc0 eta T) ρ b = 1 :=
  sum_instrumentProb_isDensityOperator _ hρ

theorem dimProtocolInstrument_readout_mass (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (eta : ℝ) (T : ℕ) (b : Bool) :
    instrumentProb (dimProtocolInstrument n K hK theta phi hc0 eta T)
      (outerProduct (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)) b =
      FreshDeviceDimensionAttainment.actualReadoutMass n K theta phi hc0
        (if b then FreshDeviceDimensionAttainment.plusProjector n
          else FreshDeviceDimensionAttainment.minusProjector n) eta T := by
  rw [dimProtocolInstrument, instrumentProb_coarsen, Finset.sum_filter, Fintype.sum_prod_type]
  unfold FreshDeviceDimensionAttainment.actualReadoutMass
  apply Finset.sum_congr rfl
  intro history _
  have hstep (b' : Bool) :
      instrumentProb
        ((dimHistoryInstrument n K hK theta phi hc0 eta 0 T).seq
          (dimTerminalBinaryInstrument n theta phi hc0 T))
        (outerProduct (FreshDeviceDimensionAttainment.frame n *ᵥ anchor))
        (history, b') =
      FreshDeviceDimensionAttainment.bornEvent n
        (if b' then FreshDeviceDimensionAttainment.plusProjector n
          else FreshDeviceDimensionAttainment.minusProjector n)
        (FreshDeviceDimensionAttainment.readoutUnitary n theta phi hc0 T *ᵥ
          (FreshDeviceDimensionAttainment.historyMatrix n K theta phi hc0 eta 0 T history *ᵥ
            (FreshDeviceDimensionAttainment.frame n *ᵥ anchor))) := by
    rw [instrumentProb_seq, dimHistoryInstrument_branch_pure,
      dimTerminalBinaryInstrument_prob_pure]
  cases b <;> simp [hstep]

theorem dimProtocolInstrument_left_true (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    instrumentProb (dimProtocolInstrument n K hK theta phi hc0 theta T)
      (outerProduct (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)) true =
      successProbability (overlapFloor (Real.cos (phi - theta)) T) := by
  rw [dimProtocolInstrument_readout_mass]
  exact (FreshDeviceDimensionAttainment.actual_fullcurve_readout n K theta phi hc0 hK T).2.1

theorem dimProtocolInstrument_right_true (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    instrumentProb (dimProtocolInstrument n K hK theta phi hc0 phi T)
      (outerProduct (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)) true =
      failureProbability (overlapFloor (Real.cos (phi - theta)) T) := by
  rw [dimProtocolInstrument_readout_mass]
  exact (FreshDeviceDimensionAttainment.actual_fullcurve_readout n K theta phi hc0 hK T).2.2.1

theorem dimProtocolInstrument_left_false (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    instrumentProb (dimProtocolInstrument n K hK theta phi hc0 theta T)
      (outerProduct (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)) false =
      failureProbability (overlapFloor (Real.cos (phi - theta)) T) := by
  rw [dimProtocolInstrument_readout_mass]
  exact (FreshDeviceDimensionAttainment.actual_fullcurve_readout n K theta phi hc0 hK T).2.2.2.1

theorem dimProtocolInstrument_right_false (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    instrumentProb (dimProtocolInstrument n K hK theta phi hc0 phi T)
      (outerProduct (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)) false =
      successProbability (overlapFloor (Real.cos (phi - theta)) T) := by
  rw [dimProtocolInstrument_readout_mass]
  exact (FreshDeviceDimensionAttainment.actual_fullcurve_readout n K theta phi hc0 hK T).2.2.2.2

/-- All four outcome probabilities of the `Fin (3 + n)` typed `dimProtocolInstrument`
on `outerProduct (frame n *ᵥ anchor)` attain the exact Helstrom curve. -/
theorem dimProtocolInstrument_fullcurve (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    let q := overlapFloor (Real.cos (phi - theta)) T
    let ρ₀ := outerProduct (FreshDeviceDimensionAttainment.frame n *ᵥ anchor)
    instrumentProb (dimProtocolInstrument n K hK theta phi hc0 theta T) ρ₀ true =
        successProbability q ∧
      instrumentProb (dimProtocolInstrument n K hK theta phi hc0 phi T) ρ₀ true =
        failureProbability q ∧
      instrumentProb (dimProtocolInstrument n K hK theta phi hc0 theta T) ρ₀ false =
        failureProbability q ∧
      instrumentProb (dimProtocolInstrument n K hK theta phi hc0 phi T) ρ₀ false =
        successProbability q :=
  ⟨dimProtocolInstrument_left_true n K hK theta phi hc0 T,
    dimProtocolInstrument_right_true n K hK theta phi hc0 T,
    dimProtocolInstrument_left_false n K hK theta phi hc0 T,
    dimProtocolInstrument_right_false n K hK theta phi hc0 T⟩

end ArbitraryDimension

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceInstrumentBridge
