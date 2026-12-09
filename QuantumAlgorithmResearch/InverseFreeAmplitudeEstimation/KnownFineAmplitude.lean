import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarFiniteDecoder
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownPolarFactor
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AccuracyTransport
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Original-amplitude postprocessing of the same observed fine record

The report uses only known data, the finite phase/root decoder and the fifth
observed leakage frequency. The exact original target identity, not a Taylor
approximation, supplies its statistical center.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator

noncomputable def fineCompressedProbability (C B : Operator 2) : ℝ :=
  ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (C *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))‖^2

noncomputable def knownFinePhaseReport {N : ℕ} (delta tau : ℝ)
    (omega : KnownPhaseLeakageRecord delta tau N) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j => fiveConfidentEstimate delta tau (omega.1 j))

noncomputable def knownFineCompression {N : ℕ} (delta tau h : ℝ)
    (omega : KnownPhaseLeakageRecord delta tau N) : Operator 2 :=
  polarFiniteDecoder (knownLeakageRoot delta omega.2) (knownFinePhaseReport delta tau omega) h

noncomputable def knownFineAmplitudeReport {d N : ℕ}
    (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (delta tau h : ℝ)
    (omega : KnownPhaseLeakageRecord delta tau N) : ℝ :=
  Real.sqrt (leakageClip 1 (fineCompressedProbability (knownTargetCompression Pi U0 v)
    (knownFineCompression delta tau h omega)+knownLeakageReport omega.2 4))

theorem known_fine_amplitude_report_total {d N : ℕ}
    (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (delta tau h : ℝ)
    (omega : KnownPhaseLeakageRecord delta tau N) :
    0 ≤ knownFineAmplitudeReport Pi U0 v delta tau h omega ∧
    knownFineAmplitudeReport Pi U0 v delta tau h omega ≤ 1 := by
  unfold knownFineAmplitudeReport
  refine ⟨Real.sqrt_nonneg _,?_⟩
  have hle := leakageClip_le 1 (fineCompressedProbability (knownTargetCompression Pi U0 v)
    (knownFineCompression delta tau h omega)+knownLeakageReport omega.2 4)
  have hsq := Real.sq_sqrt (leakageClip_nonneg 1 (fineCompressedProbability (knownTargetCompression Pi U0 v)
    (knownFineCompression delta tau h omega)+knownLeakageReport omega.2 4))
  nlinarith [Real.sqrt_nonneg (leakageClip 1 (fineCompressedProbability (knownTargetCompression Pi U0 v)
    (knownFineCompression delta tau h omega)+knownLeakageReport omega.2 4))]

/-- The actual known compression is a contraction, derived from the original invariant frame. -/
theorem known_target_compression_norm {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1) :
    ‖knownTargetCompression Pi U0 v‖ ≤ 1 := by
  let E := knownTargetFrame Pi U0 v
  let A := knownTargetOperator Pi U0
  have hE : E.conjTranspose*E=1 := known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1
  have hAE : A*E=E*knownTargetCompression Pi U0 v := known_target_frame_invariant Pi U0 v hPi hU0 ha ha1
  have hC : compress E A E=knownTargetCompression Pi U0 v := by
    change E.conjTranspose*A*E=knownTargetCompression Pi U0 v
    rw [Matrix.mul_assoc,hAE,← Matrix.mul_assoc,hE,Matrix.one_mul]
  have h := weight_compress_error E hE A 0
  rw [hC] at h
  simp only [compress,Matrix.mul_zero,Matrix.zero_mul,sub_zero] at h
  exact h.trans (IsStarProjection.norm_le A (known_target_operator_projector Pi U0 hPi hU0))

private theorem fine_compressed_vector_norm (C B : Operator 2) (hC : ‖C‖ ≤ 1) :
    ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (C *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))‖ ≤ ‖B‖ := by
  have hn : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))‖=1 :=
    (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket _)
  have hB := Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le B (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))
  rw [hn,mul_one] at hB
  exact (Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le C _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hC).trans hB)

theorem fine_compressed_probability_stability (C B D : Operator 2)
    (hC : ‖C‖ ≤ 1) (hB : ‖B‖ ≤ 65/64) (hD : ‖D‖ ≤ 65/64) :
    |fineCompressedProbability C D-fineCompressedProbability C B| ≤ 3*‖D-B‖ := by
  let u := Qatlib.Concepts.BlockEncoding.Postselection.stateVector (C *ᵥ (D *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))
  let v := Qatlib.Concepts.BlockEncoding.Postselection.stateVector (C *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))
  have hu : ‖u‖ ≤ 65/64 := (fine_compressed_vector_norm C D hC).trans hD
  have hv : ‖v‖ ≤ 65/64 := (fine_compressed_vector_norm C B hC).trans hB
  have he : u-v=Qatlib.Concepts.BlockEncoding.Postselection.stateVector (C *ᵥ ((D-B) *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))) := by
    simp only [Matrix.sub_mulVec,Matrix.mulVec_sub]
    rfl
  have hdiff : |‖u‖-‖v‖| ≤ ‖D-B‖ := (abs_norm_sub_norm_le u v).trans
    (by rw [he]; exact fine_compressed_vector_norm C (D-B) hC)
  change |‖u‖^2-‖v‖^2| ≤ _
  rw [show ‖u‖^2-‖v‖^2=(‖u‖-‖v‖)*(‖u‖+‖v‖) by ring,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
  exact (mul_le_mul_of_nonneg_right hdiff (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
    (by nlinarith [norm_nonneg (D-B)])

theorem fine_compressed_probability_phase (C B : Operator 2) (z : ℂ) (hz : ‖z‖=1) :
    fineCompressedProbability C (z • B)=fineCompressedProbability C B := by
  unfold fineCompressedProbability
  rw [Matrix.smul_mulVec,Matrix.mulVec_smul]
  change ‖z • Qatlib.Concepts.BlockEncoding.Postselection.stateVector (C *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)))‖^2 = _
  rw [norm_smul,hz,one_mul]

private theorem fine_near_identity_norm (S : Operator 2) (hs : ‖S-1‖ ≤ 1/64) : ‖S‖ ≤ 65/64 := by
  have h := norm_add_le (S-1) (1 : Operator 2)
  rw [sub_add_cancel,norm_one] at h
  linarith

/-- The G53 good event transports deterministically to the original Hilbert amplitude.
The accuracy premises describe the same observed record; no true object enters the report. -/
theorem known_fine_report_accuracy {d N : ℕ}
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (h0 : 0 < localBaseAmplitude Pi U0 v) (h1 : localBaseAmplitude Pi U0 v < 1)
    (alpha delta tau kappa h epsilon : ℝ) (ha : 0 < alpha)
    (halpha : alpha ≤ localBaseAmplitude Pi U v) (hd : delta ≤ 1/64)
    (ht : 0 ≤ tau) (hk : 0 ≤ kappa) (hh : 0 < h) (hepsilon : 0 ≤ epsilon)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta)
    (omega : KnownPhaseLeakageRecord delta tau N)
    (hphase : ∀ j, |fiveConfidentEstimate delta tau (omega.1 j)-
      (polarAxisProduct (knownResidualCompression Pi U U0 v) j).arg| ≤ tau)
    (hroot : ‖knownLeakageRoot delta omega.2-knownReferenceRoot Pi U U0 v delta‖ ≤ 3*kappa)
    (hfifth : |knownLeakageReport omega.2 4-knownLeakageProbability Pi U U0 v zero 4| ≤ kappa)
    (hbudget : (15/2)*h+91*kappa+12*tau ≤ alpha*epsilon) :
    |knownFineAmplitudeReport Pi U0 v delta tau h omega-localBaseAmplitude Pi U v| ≤ epsilon := by
  let S := knownReferenceRoot Pi U U0 v delta
  let T := knownLeakageRoot delta omega.2
  let C := knownTargetCompression Pi U0 v
  let theta := knownFinePhaseReport delta tau omega
  let Bhat := knownFineCompression delta tau h omega
  have hd0 : 0 ≤ delta := (norm_nonneg _).trans hc.choose_spec.2
  have hd2 : delta^2 ≤ 1/64 := by nlinarith
  have hS := known_reference_root_gram Pi U U0 v hPi hU hU0 hv h0 h1 delta hd hc
  have hT := known_leakage_root_total omega.2 delta hd0 hd
  have hs : ‖S-1‖ ≤ 1/64 := hS.2.2.2.trans hd2
  have htT : ‖T-1‖ ≤ 1/64 := hT.2.2.2.2.2.trans hd2
  obtain ⟨z,xv,hz,hxv,hB,_⟩ := known_polar_coordinates Pi U U0 v hPi hU hU0 hv h0 h1 delta hd hc
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 xv
  have hx2 : ‖x‖^2=polarVectorSq xv := (polar_vector_sq_euclidean x).symm
  have hx : ‖x‖ ≤ 1/8 := by nlinarith [norm_nonneg x]
  have hQ : polarCoordinateUnitary x=polarQuaternion (Real.sqrt (1-polarVectorSq xv)) xv := by
    unfold polarCoordinateUnitary
    rw [hx2]
  rw [← hQ] at hB
  have hsignal (j : Fin 3) : polarPhaseMap S x j=
      (polarAxisProduct (knownResidualCompression Pi U U0 v) j).arg := by
    rw [hB,polar_axis_product_phase_invariant _ _ _ hz]
    rfl
  have htheta : ‖theta-polarPhaseMap S x‖ ≤ 2*tau := by
    have h := polar_euclidean_uniform_bound (theta-polarPhaseMap S x) tau ht (fun j => by
      change |fiveConfidentEstimate delta tau (omega.1 j)-polarPhaseMap S x j| ≤ tau
      rw [hsignal]
      exact hphase j)
    linarith
  have hST : ‖S-T‖ ≤ 3*kappa := by simpa only [norm_sub_rev] using hroot
  have hdecode := polar_finite_decoder_accuracy S T hS.1.isHermitian hT.2.2.1.isHermitian hs htT
    x theta hx h (3*kappa) (2*tau) hh (by positivity) (by positivity) hST htheta
  have hclose : ‖Bhat-polarCoordinateUnitary x*S‖ ≤ (5/2)*h+30*kappa+4*tau := by
    change ‖polarFiniteDecoder T theta h-polarCoordinateUnitary x*S‖ ≤ _
    calc
      _ ≤ (5/2)*h+10*(3*kappa)+2*(2*tau) := hdecode
      _ = _ := by ring
  have hC : ‖C‖ ≤ 1 := known_target_compression_norm Pi U0 v hPi hU0 hv h0 h1
  have hBn : ‖polarCoordinateUnitary x*S‖ ≤ 65/64 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one (polar_coordinate_unitary x hx))).trans
      (fine_near_identity_norm S hs))
  have hhat : ‖Bhat‖ ≤ 65/64 := by
    have hy := (polar_finite_decoder_total T theta h).1
    change ‖polarCoordinateUnitary (polarFiniteCoordinate T theta h)*T‖ ≤ _
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one
        (polar_coordinate_unitary _ hy))).trans (fine_near_identity_norm T htT))
  have hp := (fine_compressed_probability_stability C (polarCoordinateUnitary x*S) Bhat hC hBn hhat).trans
    (mul_le_mul_of_nonneg_left hclose (by norm_num))
  have hsplit : (localBaseAmplitude Pi U v)^2=
      fineCompressedProbability C (polarCoordinateUnitary x*S)+knownLeakageProbability Pi U U0 v zero 4 := by
    have hsplit := known_target_amplitude_split Pi U U0 v hPi hU0 hv h0 h1 zero
    change (localBaseAmplitude Pi U v)^2=fineCompressedProbability C (knownResidualCompression Pi U U0 v)+
      knownLeakageProbability Pi U U0 v zero 4 at hsplit
    rw [hB,fine_compressed_probability_phase _ _ _ hz] at hsplit
    exact hsplit
  let q := fineCompressedProbability C Bhat+knownLeakageReport omega.2 4
  have hraw : |q-(localBaseAmplitude Pi U v)^2| ≤ alpha*epsilon := by
    rw [hsplit]
    change |(fineCompressedProbability C Bhat+knownLeakageReport omega.2 4)-
      (fineCompressedProbability C (polarCoordinateUnitary x*S)+knownLeakageProbability Pi U U0 v zero 4)| ≤ _
    have he (a b c d : ℝ) : (a+b)-(c+d)=(a-c)+(b-d) := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith)
  have hamem := local_amplitude_mem d Pi U v hPi hU hv
  have ha2 : (localBaseAmplitude Pi U v)^2 ≤ 1^2 :=
    (sq_le_sq₀ hamem.1 (by norm_num)).mpr hamem.2
  have hclip := leakageClip_lipschitz 1 q ((localBaseAmplitude Pi U v)^2)
  rw [leakageClip_eq 1 _ (sq_nonneg _) ha2] at hclip
  exact amplitude_error_of_probability_error _ _ alpha epsilon ha halpha
    (leakageClip_nonneg _ _) hepsilon (hclip.trans hraw)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
