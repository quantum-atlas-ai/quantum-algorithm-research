import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownGradientFrame
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.ProjectiveCalibration
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.HhlAlgorithms.Postselection.SignalProcessing

/-!
# Total refinement from known calibration data

Valid known frames run the actual fresh Ramsey program. Degenerate frames
halt without queries and retain their entire mass in `none`. All reports and
program choices depend only on the known calibration and observed record.
The unknown oracle occurs in the executed Born law, never in a known gate.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {d : ℕ}

def knownCalibrationValid (Pi U0 : Matrix (Fin d) (Fin d) ℂ) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) : Prop :=
  0 < localBaseAmplitude Pi U0 v ∧ localBaseAmplitude Pi U0 v < 1

noncomputable def knownGradientSign (Pi U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (b : Bool) : Matrix (Fin d) (Fin d) ℂ :=
  1 - (2 : ℂ) • outerProduct
    (if b then localGradientMinus Pi U0 v else localGradientPlus Pi U0 v)

abbrev KnownFineRecord (L : ℕ) := Option (RamseyScheduleRecord L)

noncomputable def knownFineProgram (Pi U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (L : ℕ) :
    List (FreshStep (Fin d) (ramseyScheduleSize L)) :=
  if knownCalibrationValid Pi U0 v then
    let GP := knownGradientSign Pi U0 v false
    let GQ := knownGradientSign Pi U0 v true
    ramseyScheduledProgram U0 GP GQ (GP * GQ) (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v zero) L
  else []

noncomputable def knownFineReport (Pi U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (L : ℕ) : KnownFineRecord L → ℝ
  | none => localAmplitudeReport (localBaseAmplitude Pi U0 v) 0 0
  | some omega => ramseyAmplitudeEstimate Pi U0 v (localGradientScale Pi U0 v) L omega

/-- Born law of the chosen program; the halted branch keeps all input mass. -/
noncomputable def knownFineMass (Pi U U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (hPi : IsOrthogonalProjector Pi)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (L : ℕ) (r : KnownFineRecord L) : ℝ :=
  if h : knownCalibrationValid Pi U0 v then
    let f := local_gradient_frame d Pi U0 v hPi hU0 hv h.1 h.2
    match r with
    | none => 0
    | some omega => ramseyScheduledMass U U0 (knownGradientSign Pi U0 v false)
        (knownGradientSign Pi U0 v true)
        (knownGradientSign Pi U0 v false * knownGradientSign Pi U0 v true)
        (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v zero) zero (localGradientPlus Pi U0 v)
        (localGradientMinus Pi U0 v) f.1 f.2.1 f.2.2.1 L omega
  else
    match r with
    | none => Qatlib.Foundations.PureStateMath.MeasureProb
        (ApplyGate (evaluateFresh U 1 (knownFineProgram Pi U0 v zero L))
          (Qatlib.Foundations.PureStateMath.Ket (freshZero zero (ramseyScheduleSize L)))) Finset.univ
    | some _ => 0

private theorem known_gradient_sign_unitary (Pi U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hPi : IsOrthogonalProjector Pi)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (h : knownCalibrationValid Pi U0 v) (b : Bool) :
    knownGradientSign Pi U0 v b ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have f := local_gradient_frame d Pi U0 v hPi hU0 hv h.1 h.2
  apply sign_gate_unitary
  · exact (isOrthogonalProjector_outerProduct
      (by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first | exact f.1 | exact f.2.1)).1
  · exact (isOrthogonalProjector_outerProduct
      (by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first | exact f.1 | exact f.2.1)).2

/-- All reports, including the explicit halt record, lie in the physical amplitude interval. -/
theorem known_fine_report_mem (Pi U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (L : ℕ) (r : KnownFineRecord L) :
    0 ≤ knownFineReport Pi U0 v L r ∧ knownFineReport Pi U0 v L r ≤ 1 := by
  cases r with
  | none => exact localAmplitudeReport_mem _ _ _
  | some omega => exact localAmplitudeReport_mem _ _ _

/-- The complete record law is nonnegative, even for nonunitary raw U. -/
theorem known_fine_mass_nonneg (Pi U U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (hPi : IsOrthogonalProjector Pi)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (L : ℕ) (r : KnownFineRecord L) :
    0 ≤ knownFineMass Pi U U0 v zero hPi hU0 hv L r := by
  unfold knownFineMass
  split_ifs with h
  · cases r with
    | none => exact le_rfl
    | some omega => exact freshFamilyMass_nonneg _ _ _ _ _ _
  · cases r with
    | none => exact measureProb_nonneg _ _
    | some omega => exact le_rfl

/-- Every failed or successful record is counted in normalization. -/
theorem known_fine_mass_sum (Pi U U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (hPi : IsOrthogonalProjector Pi)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (L : ℕ) :
    (∑ r, knownFineMass Pi U U0 v zero hPi hU0 hv L r) = 1 := by
  by_cases h : knownCalibrationValid Pi U0 v
  · have f := local_gradient_frame d Pi U0 v hPi hU0 hv h.1 h.2
    have hp := known_gradient_sign_unitary Pi U0 v hPi hU0 hv h false
    have hm := known_gradient_sign_unitary Pi U0 v hPi hU0 hv h true
    simp only [knownFineMass, dif_pos h, Fintype.sum_option, zero_add]
    exact ramsey_scheduled_mass_sum U U0 _ _ _ _ hU hU0 hp hm
      ((Matrix.unitaryGroup _ _).mul_mem hp hm) (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary v zero hv)
      zero _ _ f.1 f.2.1 f.2.2.1 L
  · simp [knownFineMass, h, knownFineProgram, Fintype.sum_option, evaluateFresh,
      ApplyGate, measureProb_univ (normalized_ket (freshZero zero (ramseyScheduleSize L)))]

/-- Unitarity is proved for the same branch-specific located program. -/
theorem known_fine_program_unitary (Pi U U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (hPi : IsOrthogonalProjector Pi)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (L : ℕ) :
    evaluateFresh U 1 (knownFineProgram Pi U0 v zero L) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) (ramseyScheduleSize L)) ℂ := by
  by_cases h : knownCalibrationValid Pi U0 v
  · have f := local_gradient_frame d Pi U0 v hPi hU0 hv h.1 h.2
    have hp := known_gradient_sign_unitary Pi U0 v hPi hU0 hv h false
    have hm := known_gradient_sign_unitary Pi U0 v hPi hU0 hv h true
    simp only [knownFineProgram, if_pos h]
    exact ramsey_scheduled_program_unitary U U0 _ _ _ _ hU hU0 hp hm
      ((Matrix.unitaryGroup _ _).mul_mem hp hm) (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary v zero hv) L
  · simp [knownFineProgram, h, evaluateFresh]

/-- Every branch uses only ordinary U or known matrix gates. -/
theorem known_fine_forward_only (Pi U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (L : ℕ) :
    ∀ s ∈ knownFineProgram Pi U0 v zero L,
      s.source = Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.dataForward ∨ ∃ V, s.source = Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.gate V := by
  by_cases h : knownCalibrationValid Pi U0 v
  · simpa only [knownFineProgram, if_pos h] using
      ramsey_scheduled_forward_only U0 (knownGradientSign Pi U0 v false)
        (knownGradientSign Pi U0 v true) (_ * _) (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v zero) L
  · simp [knownFineProgram, h]

/-- Deterministic query cap applies to all known estimates, not only good ones. -/
theorem known_fine_query_bound (Pi U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (epsilon : ℝ)
    (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4) :
    (freshDataQueries (knownFineProgram Pi U0 v zero (ramseyFinalLevel epsilon)) : ℝ) <
      40000 / epsilon := by
  by_cases h : knownCalibrationValid Pi U0 v
  · simpa only [knownFineProgram, if_pos h] using
      ramsey_scheduled_query_bound U0 (knownGradientSign Pi U0 v false)
        (knownGradientSign Pi U0 v true) (_ * _) (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v zero) epsilon he0 he1
  · simp only [knownFineProgram, if_neg h, freshDataQueries, List.map_nil, preparedDataQueries,
      Nat.cast_zero]
    positivity

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

/-- Precision fixed before the coarse run, using both margins of the original promise. -/
noncomputable def knownCalibrationRadius (alpha beta epsilon : ℝ) : ℝ :=
  min alpha (1 - beta) * Real.sqrt epsilon / 64

/-- The projective good event produces a valid known frame from the original amplitude promise. -/
theorem known_calibration_valid_of_projective (Pi U U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hPi : IsOrthogonalProjector Pi) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon : ℝ) (ha0 : 0 < alpha) (hb1 : beta < 1)
    (htlo : alpha ≤ localBaseAmplitude Pi U v) (hthi : localBaseAmplitude Pi U v ≤ beta)
    (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4)
    (hclose : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U - z • U0‖ ≤ knownCalibrationRadius alpha beta epsilon) :
    knownCalibrationValid Pi U0 v ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U - z • U0‖ ≤ alpha * Real.sqrt epsilon / 64 := by
  obtain ⟨z, hz, hc⟩ := hclose
  let m := min alpha (1 - beta)
  have hm0 : 0 < m := lt_min ha0 (by linarith)
  have hma : m ≤ alpha := min_le_left _ _
  have hmb : m ≤ 1 - beta := min_le_right _ _
  have hs : Real.sqrt epsilon < 1 := by
    nlinarith [Real.sq_sqrt he0.le, Real.sqrt_nonneg epsilon]
  have hd : knownCalibrationRadius alpha beta epsilon < m := by
    have hh := mul_lt_mul_of_pos_left hs hm0
    change m * Real.sqrt epsilon / 64 < m
    nlinarith
  have he := (local_amplitude_projective_lipschitz d Pi U U0 v hPi hv z hz).trans hc
  obtain ⟨hl, hr⟩ := abs_le.mp he
  refine ⟨⟨?_, ?_⟩, z, hz, hc.trans ?_⟩
  · have hda := hd.trans_le hma
    linarith
  · have hdb := hd.trans_le hmb
    linarith
  · unfold knownCalibrationRadius
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hma (Real.sqrt_nonneg epsilon)) (by norm_num)

/-- Same actual total program and output, now without supplied frame/preparation/log data. -/
theorem known_fine_success_and_queries (Pi U U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (hPi : IsOrthogonalProjector Pi)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon : ℝ) (ha0 : 0 < alpha) (hab : alpha < beta) (hb1 : beta < 1)
    (htlo : alpha ≤ localBaseAmplitude Pi U v) (hthi : localBaseAmplitude Pi U v ≤ beta)
    (he0 : 0 < epsilon) (he1 : epsilon < (beta - alpha) / 4)
    (hclose : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U - z • U0‖ ≤ knownCalibrationRadius alpha beta epsilon) :
    (23 / 24 ≤ ∑ r ∈ Finset.univ.filter
      (fun r : KnownFineRecord (ramseyFinalLevel epsilon) =>
        |knownFineReport Pi U0 v (ramseyFinalLevel epsilon) r - localBaseAmplitude Pi U v| ≤ epsilon),
      knownFineMass Pi U U0 v zero hPi hU0 hv (ramseyFinalLevel epsilon) r) ∧
    (freshDataQueries (knownFineProgram Pi U0 v zero (ramseyFinalLevel epsilon)) : ℝ) <
      40000 / epsilon := by
  have ha1 : alpha ≤ 1 := (hab.trans hb1).le
  have hequarter : epsilon < 1 / 4 := by linarith
  obtain ⟨h, hc⟩ := known_calibration_valid_of_projective Pi U U0 v hPi hv
    alpha beta epsilon ha0 hb1 htlo hthi he0 hequarter hclose
  have f := local_gradient_frame d Pi U0 v hPi hU0 hv h.1 h.2
  have hprep : ApplyGate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v zero) (Qatlib.Foundations.PureStateMath.Ket zero) =
      ramseyPhaseState (localGradientPlus Pi U0 v) (localGradientMinus Pi U0 v) 0 :=
    (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_mulVec_ket v zero).trans f.2.2.2.2.2.symm
  have hf := ramsey_projective_amplitude_success_and_queries d Pi U U0
    (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v zero) v (localGradientPlus Pi U0 v) (localGradientMinus Pi U0 v)
    hPi hU hU0 (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary v zero hv) hv f.1 f.2.1 f.2.2.1 zero hprep
    (localGradientScale Pi U0 v) f.2.2.2.2.1 f.2.2.2.1 alpha epsilon ha0 ha1
    htlo he0 hequarter hc
  refine ⟨?_, known_fine_query_bound Pi U0 v zero epsilon he0 hequarter⟩
  simpa only [knownFineMass, dif_pos h, knownFineReport, Finset.sum_filter,
    Fintype.sum_option, ite_self, zero_add, add_zero, knownGradientSign,
    Bool.false_eq_true, ↓reduceIte] using hf.1

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- A degenerate known frame halts at zero fine queries and keeps its full Born mass. -/
theorem known_fine_halt {d : ℕ} (Pi U U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d) (hPi : IsOrthogonalProjector Pi)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (L : ℕ) (h : ¬ knownCalibrationValid Pi U0 v) :
    knownFineProgram Pi U0 v zero L = [] ∧
    freshDataQueries (knownFineProgram Pi U0 v zero L) = 0 ∧
    knownFineMass Pi U U0 v zero hPi hU0 hv L none = 1 ∧
    ∀ omega, knownFineMass Pi U U0 v zero hPi hU0 hv L (some omega) = 0 := by
  simp [knownFineProgram, h, freshDataQueries, preparedDataQueries, knownFineMass,
    evaluateFresh, ApplyGate,
    measureProb_univ (normalized_ket (freshZero zero (ramseyScheduleSize L)))]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
