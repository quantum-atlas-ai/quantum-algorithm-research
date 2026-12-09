import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaAECost
import QuantumAlgorithmResearch.DenseHistory.PaidFiniteFreshMedian
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
import Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
Finite squared-request scheduling and a thin same-known-word native AE
consumer. T, B and eps are rational producer inputs; the unknown actual
amplitude and target center enter only theorem statements. Existing native
lowering, same-record BHMT, finite decoder and whole-event 1/32 transport
are reused unchanged.

The center-bias theorem is explicitly conditional: an original history
consumer must prove its actual mass bound and bias internally. This file
does not build history, a projector-all-zero flag, unknown-oracle lowering,
or a general PSD square-root access interface. No CPU/fixed-alphabet claim
follows from the known-word resource ledger.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.SmallProbabilityAEBudget

open Matrix Qatlib TaylorFiniteInstructions
open FiniteKnownControlWord
open scoped Classical BigOperators Matrix.Norms.L2Operator



/-- The existing native producer, using this new finite counter width.
Neither p nor a target center is an input. -/
def trial (T B eps : ℚ) {D : ℕ} (Aword : List (Instruction D)) (r : Fin D) :
    PaidFiniteFreshMedian.Trial where
  width := PaidAECommonFrame.physicalWidth (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps) D
  word := PaidAEPhysicalStatistics.instructions (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps) D Aword r
  decode z := T*nativeAEDecode (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps) (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.decoderBits T eps)
    (PaidAEMeasurement.label (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps) D z)

noncomputable def amplitude {D : ℕ} (Aword : List (Instruction D)) (r : Fin D) : ℝ :=
  MeasureProb (preparedAAState (matrix Aword) (ZeroStr D)) (PaidAEReference.goodEvent r)

theorem amplitude_nonneg {D : ℕ} (Aword : List (Instruction D)) (r : Fin D) :
    0≤amplitude Aword r := measureProb_nonneg _ _

theorem amplitude_le_one {D : ℕ} (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) : amplitude Aword r≤1 :=
  measureProb_le_one
    (normalized_applyGate (reflectionProgramMatrix_unitary _ hA) (normalized_ket _)) _

/-- Actual known-word output at its own actual mass. The amplitude upper
bound is an analytic middle premise, not data read by the producer. -/
theorem success_actual_mass (T B eps : ℚ) (hT : 0<T) (heps : 0<eps)
    {D : ℕ} (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret))
    (hpB : (T:ℝ)*amplitude Aword r≤(B:ℝ)) :
    MeasureProb (PaidFiniteFreshMedian.execute (trial T B eps Aword r))
      (Finset.univ.filter (fun z => |((trial T B eps Aword r).decode z:ℝ)-
        (T:ℝ)*amplitude Aword r|≤5*(eps:ℝ)/8))≥3/4 := by
  let p := amplitude Aword r
  let G : Finset (Fin (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps)) := Finset.univ.filter (fun z =>
    |(nativeAEDecode (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps) (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.decoderBits T eps) z:ℝ)-p|≤
      PauliClockAEStatistics.bhmtRadius (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps) p+((2:ℝ)⁻¹)^(Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.decoderBits T eps))
  let law := aeLaw (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps) (matrix Aword) (ZeroStr D)
    (PaidAEReference.goodEvent r) (reflectionProgramMatrix_unitary _ hA) (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.two_le_grid T B eps)
  have href : (∑ z ∈ G,law.prob z)≥8/Real.pi^2 := by
    simpa only [G,law,p,amplitude,PauliClockAEStatistics.bhmtRadius] using
      native_ae_same_record_bhmt_success (Reg D) (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps) (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.decoderBits T eps)
        (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.two_le_grid T B eps) (matrix Aword) (ZeroStr D) (PaidAEReference.goodEvent r)
        (reflectionProgramMatrix_unitary _ hA)
  have he := PaidAEPhysicalStatistics.probability_aeLaw_error (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps) D
    Aword r hA (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.two_le_grid T B eps) G
  change |PaidAEPhysicalStatistics.probability (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps) D Aword r G-
    ∑ z ∈ G,law.prob z|≤1/32 at he
  have hG : (3:ℝ)/4≤MeasureProb
      (PaidFiniteFreshMedian.execute (trial T B eps Aword r))
      (PaidAEMeasurement.physicalEvent (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps) D G) := by
    change (3:ℝ)/4≤PaidAEPhysicalStatistics.probability (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps) D Aword r G
    have hl := (abs_le.mp he).1
    linarith [PaidAEPhysicalStatistics.success_constant]
  apply hG.trans
  apply measureProb_mono
  intro z hz
  have hzG : PaidAEMeasurement.label (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps) D z∈G :=
    (Finset.mem_filter.mp hz).2
  have hdev := (Finset.mem_filter.mp hzG).2
  have hTp : (0:ℝ)≤T := by exact_mod_cast hT.le
  have hs := Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.statistical_budget T B eps hT heps p
    (amplitude_nonneg Aword r) (amplitude_le_one Aword r hA) hpB
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  change |((T*nativeAEDecode (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps) (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.decoderBits T eps)
    (PaidAEMeasurement.label (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps) D z):ℚ):ℝ)-(T:ℝ)*p|≤_
  push_cast
  rw [← mul_sub,abs_mul,abs_of_nonneg hTp]
  exact (mul_le_mul_of_nonneg_left hdev hTp).trans hs

/-- CONDITIONAL middle consumer. A history endpoint must prove both hpB and
hbias from its SAME actual word; neither is an original-input success law. -/
theorem success_to_center (T B eps : ℚ) (hT : 0<T) (heps : 0<eps)
    {D : ℕ} (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret))
    (hpB : (T:ℝ)*amplitude Aword r≤(B:ℝ)) (mu : ℝ)
    (hbias : |(T:ℝ)*amplitude Aword r-mu|≤(eps:ℝ)/4) :
    MeasureProb (PaidFiniteFreshMedian.execute (trial T B eps Aword r))
      (Finset.univ.filter (fun z => |((trial T B eps Aword r).decode z:ℝ)-mu|≤7*(eps:ℝ)/8))≥3/4 := by
  apply (success_actual_mass T B eps hT heps Aword r hA hpB).trans
  apply measureProb_mono
  intro z hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have hh := abs_sub_le ((trial T B eps Aword r).decode z:ℝ)
    ((T:ℝ)*amplitude Aword r) mu
  have hz' := (Finset.mem_filter.mp hz).2
  linarith

def gateBudget (T B eps : ℚ) {D : ℕ} (Aword : List (Instruction D)) : ℕ :=
  PaidAEProgram.gateBudget (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps) D Aword

theorem resources (T B eps : ℚ) {D : ℕ} (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) :
    reflectionLegal ((trial T B eps Aword r).word.map interpret) ∧
      QueryCount (reflectionCompile ((trial T B eps Aword r).word.map interpret))=0 ∧
      GateCount (reflectionCompile ((trial T B eps Aword r).word.map interpret))≤gateBudget T B eps Aword :=
  PaidAEPhysicalStatistics.resources (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps) D Aword r hA

theorem output_normalized (T B eps : ℚ) {D : ℕ} (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) :
    Normalized (PaidFiniteFreshMedian.execute (trial T B eps Aword r)) :=
  PaidFiniteFreshMedian.execute_normalized _ (resources T B eps Aword r hA).1

theorem trial_legal (T B eps : ℚ) {D : ℕ} (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) :
    reflectionLegal ((trial T B eps Aword r).word.map interpret) :=
  (resources T B eps Aword r hA).1

theorem word_length_le (T B eps : ℚ) {D : ℕ} (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) :
    (trial T B eps Aword r).word.length≤gateBudget T B eps Aword := by
  simpa only [gateCount_reflectionCompile,List.length_map] using
    (resources T B eps Aword r hA).2.2

theorem inverse_resources (T B eps : ℚ) {D : ℕ} (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) :
    reflectionLegal ((wordAdjoint (trial T B eps Aword r).word).map interpret) ∧
      (wordAdjoint (trial T B eps Aword r).word).length=(trial T B eps Aword r).word.length ∧
      QueryCount (reflectionCompile ((wordAdjoint (trial T B eps Aword r).word).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (trial T B eps Aword r).word).map interpret))≤gateBudget T B eps Aword :=
  PaidAEPrecision.inverse_resources (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps) D Aword r hA

theorem inverse_matrix (T B eps : ℚ) {D : ℕ} (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) :
    matrix (wordAdjoint (trial T B eps Aword r).word)=(matrix (trial T B eps Aword r).word)ᴴ :=
  matrix_wordAdjoint _ (trial_legal T B eps Aword r hA)

theorem gateBudget_expand (T B eps : ℚ) {D : ℕ} (Aword : List (Instruction D)) :
    gateBudget T B eps Aword=Aword.length+(Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps-1)*
      (62*Aword.length+31*TaylorZeroReflection.cost D+5+2*(600*Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps+301))+
        2*PaidNumericalQFT.gateBudget (localQFT (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits T B eps)) := by
  simp only [gateBudget,Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid,PaidAEProgram.gateBudget,PaidAEProgram.blockCost]

end QuantumAlgorithmResearch.DenseHistory.SmallProbabilityAEBudget
