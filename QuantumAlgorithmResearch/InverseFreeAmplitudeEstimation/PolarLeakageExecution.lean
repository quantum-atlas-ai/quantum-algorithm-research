import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarLeakageProbes
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointWord
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.Postselection

/-! # One-query physical leakage probes

Known isometric input columns are prepared from a basis state. The binary
measurement retains both outcomes, including zero-mass branches. Its actual
Born probabilities supply the four masses used in Gram reconstruction.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator BigOperators
variable {d : ℕ}

/-- The actual known preparation and single forward query. -/
noncomputable def polarLeakageCircuit (U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin 4) : Circuit (Fin d) :=
  [.gate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare (E *ᵥ polarLeakageProbe k) zero),
    .query, .gate U0.conjTranspose]

/-- Unconditional probability weight of either physical projective outcome. -/
noncomputable def polarLeakageProbability (P0 U U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin 4) (b : Bool) : ℝ :=
  ProjectiveBranchMass P0 b (Run U (polarLeakageCircuit U0 E zero k) (Qatlib.Foundations.PureStateMath.Ket zero))

/-- Isometric columns preserve the normalization of every actual probe. -/
theorem polar_leakage_input_normalized (E : Matrix (Fin d) (Fin 2) ℂ)
    (hE : E.conjTranspose * E = 1) (k : Fin 4) :
    Qatlib.Foundations.PureStateMath.Normalized (E *ᵥ polarLeakageProbe k) := by
  have h := matrix_gram_inner E E (toEuclidean_fromVec (polarLeakageProbe k))
    (toEuclidean_fromVec (polarLeakageProbe k))
  change inner ℂ (toEuclidean_fromVec (E *ᵥ polarLeakageProbe k))
      (toEuclidean_fromVec (E *ᵥ polarLeakageProbe k)) =
    inner ℂ (toEuclidean_fromVec (polarLeakageProbe k))
      (toEuclidean_fromVec ((E.conjTranspose * E) *ᵥ polarLeakageProbe k)) at h
  rw [hE, Matrix.one_mulVec] at h
  simp only [inner_euclidean_fromVec] at h
  rw [normalized_iff_inner_self, h]
  exact (normalized_iff_inner_self _).mp (polar_leakage_probe_normalized k)

theorem polar_leakage_circuit_run (U U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin 4) :
    Run U (polarLeakageCircuit U0 E zero k) (Qatlib.Foundations.PureStateMath.Ket zero) =
      (U0.conjTranspose * U * E) *ᵥ polarLeakageProbe k := by
  simp only [polarLeakageCircuit, Run, ApplyGate,
    Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_mulVec_ket, Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem polar_leakage_circuit_queries (U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin 4) :
    QueryCount (polarLeakageCircuit U0 E zero k) = 1 ∧
      GateCount (polarLeakageCircuit U0 E zero k) = 2 := by
  simp [polarLeakageCircuit, QueryCount, GateCount]

theorem polar_leakage_circuit_unitary (U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin 4)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hE : E.conjTranspose * E = 1) :
    IsUnitaryCircuit (polarLeakageCircuit U0 E zero k) := by
  simp only [polarLeakageCircuit, isUnitaryCircuit_gate, isUnitaryCircuit_query,
    isUnitaryCircuit_nil, and_true]
  exact ⟨Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary _ _ (polar_leakage_input_normalized E hE k),
    Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0⟩

theorem polar_leakage_probability_nonneg (P0 U U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin 4) (b : Bool) :
    0 ≤ polarLeakageProbability P0 U U0 E zero k b :=
  projectiveBranchMass_nonneg _ _ _

/-- Both outputs sum to one; the leakage event is not postselected. -/
theorem polar_leakage_probability_sum (P0 U U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin 4)
    (hP : IsOrthogonalProjector P0) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hE : E.conjTranspose * E = 1) :
    (∑ b : Bool, polarLeakageProbability P0 U U0 E zero k b) = 1 := by
  have hn := Qatlib.Foundations.QueryWordCore.Circuit.normalized_run U hU _
    (polar_leakage_circuit_unitary U0 E zero k hU0 hE) (normalized_ket zero)
  have hs := Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws.projectiveBranchMass_add hP
    (Run U (polarLeakageCircuit U0 E zero k) (Qatlib.Foundations.PureStateMath.Ket zero))
  rw [measureProb_univ hn] at hs
  simpa only [polarLeakageProbability, Fintype.sum_bool, add_comm] using hs

/-- The finite law is derived from the actual circuit and projective readout. -/
noncomputable def polarLeakageLaw (P0 U U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin 4)
    (hP : IsOrthogonalProjector P0) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hE : E.conjTranspose * E = 1) :
    FinDist Bool where
  prob := polarLeakageProbability P0 U U0 E zero k
  nonneg := polar_leakage_probability_nonneg P0 U U0 E zero k
  sum_one := polar_leakage_probability_sum P0 U U0 E zero k hP hU hU0 hE

/-- The observed true outcome supplies exactly the G26 rectangular mass. -/
theorem polar_leakage_probability_eq (P0 U U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) (k : Fin 4) :
    polarLeakageProbability P0 U U0 E zero k true =
      polarLeakageMass (P0 * U0.conjTranspose * U * E) k := by
  simp only [polarLeakageProbability, polar_leakage_circuit_run, ProjectiveBranchMass,
    ProjectiveBranch, ite_true, ApplyGate, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [polarLeakageMass, norm_toEuclidean_fromVec_sq]
  rfl

/-- The same four physical probabilities reconstruct the same residual Gram. -/
theorem polar_leakage_executed_gram (P0 U U0 : Operator d)
    (E : Matrix (Fin d) (Fin 2) ℂ) (zero : Fin d) :
    polarLeakageReconstruct (fun k => polarLeakageProbability P0 U U0 E zero k true) =
      (P0 * U0.conjTranspose * U * E).conjTranspose * (P0 * U0.conjTranspose * U * E) := by
  simp_rw [polar_leakage_probability_eq]
  exact polar_leakage_reconstruction _

/-- Full projective calibration makes each physical leakage outcome rare. -/
theorem polar_leakage_probability_rare
    (P0 U U0 : Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin d) (Fin 2) ℂ)
    (zero : Fin d) (k : Fin 4) (hP : IsOrthogonalProjector P0)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hE : E.conjTranspose * E = 1)
    (hPE : P0 * E = 0) (delta : ℝ)
    (hclose : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U - z • U0‖ ≤ delta) :
    polarLeakageProbability P0 U U0 E zero k true ≤ delta^2 := by
  obtain ⟨z, _, hc⟩ := hclose
  let v := E *ᵥ polarLeakageProbe k
  have hv : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector v‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec v).mp (polar_leakage_input_normalized E hE k)
  have hzero : P0 *ᵥ v = 0 := by
    dsimp only [v]; rw [Matrix.mulVec_mulVec, hPE]; simp
  have hleft : U0.conjTranspose * U0 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU0
  have he : P0 *ᵥ (U0.conjTranspose *ᵥ (U *ᵥ v)) =
      P0 *ᵥ (U0.conjTranspose *ᵥ ((U - z • U0) *ᵥ v)) := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec,
      hzero, smul_zero, sub_zero]
  have hn : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (P0 *ᵥ (U0.conjTranspose *ᵥ (U *ᵥ v)))‖ ≤ delta := by
    rw [he]
    have hp : ‖P0‖ ≤ 1 := IsStarProjection.norm_le P0 hP
    have hu : ‖U0.conjTranspose‖ ≤ 1 :=
      Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_unitary_le_one
        (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0)
    calc
      _ ≤ ‖P0‖ * ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector
          (U0.conjTranspose *ᵥ ((U - z • U0) *ᵥ v))‖ :=
        Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le _ _
      _ ≤ ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (U0.conjTranspose *ᵥ ((U - z • U0) *ᵥ v))‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hp
      _ ≤ ‖U0.conjTranspose‖ * ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector ((U - z • U0) *ᵥ v)‖ :=
        Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le _ _
      _ ≤ ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector ((U - z • U0) *ᵥ v)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hu
      _ ≤ delta := by
        simpa only [hv, mul_one] using
          (Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le (U - z • U0) v).trans
            (by rw [hv, mul_one]; exact hc)
  rw [polar_leakage_probability_eq, polarLeakageMass]
  have hevec : (P0 * U0.conjTranspose * U * E) *ᵥ polarLeakageProbe k =
      P0 *ᵥ (U0.conjTranspose *ᵥ (U *ᵥ v)) := by
    simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hevec]
  have hnon := norm_nonneg (Qatlib.Concepts.BlockEncoding.Postselection.stateVector (P0 *ᵥ (U0.conjTranspose *ᵥ (U *ᵥ v))))
  change ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (P0 *ᵥ (U0.conjTranspose *ᵥ (U *ᵥ v)))‖^2 ≤ _
  nlinarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
