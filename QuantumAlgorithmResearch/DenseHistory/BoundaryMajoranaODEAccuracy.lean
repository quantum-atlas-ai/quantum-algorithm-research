import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEData
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaInitialError
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseFlowNorm
set_option backward.isDefEq.respectTransparency false
/-! Complete accuracy of the same stored dense rational ODE output.
Every seed-error, small-step, reference-isometry and precision premise of the
intermediate bootstrap is discharged from the actual original finite arrays,
time and positive rational tolerance. The endpoint is the original full-H
boundary-Y integral. No numerical-success or coefficient-value law is input.
The positive-spin endpoint is separate from the original n=0 scalar T*I.
This is a mathematical accuracy theorem, not a CPU/bit-time or sampling bound. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEAccuracy

open Matrix
open BoundaryMajoranaSparseGenerator (Input n fieldsReal bondsReal realSource)
open BoundaryMajoranaODEParameters (k precision smallTime normalizedError)
open BoundaryMajoranaODEData (smallTable seed actualState tailInput)
open BoundaryMajoranaExactDoubling (evolution average time)
open BoundaryMajoranaDoublingStability (vectorNorm)
open scoped Classical Matrix.Norms.L2Operator

theorem seed_errors (x : Input) (T eps : ℚ) (hn : 0 < n x) :
    ‖BoundaryMajoranaDyadicRoundNorm.realMatrix (precision x T eps) (seed x T eps)-
      evolution (BoundaryMajoranaSparseGenerator.realMatrix x) (smallTime x T:ℝ)‖ ≤
        BoundaryMajoranaODEBootstrap.budget (2*n x) (precision x T eps) 0 ∧
    vectorNorm (BoundaryMajoranaDyadicRoundNorm.realVector (precision x T eps) (seed x T eps)-
      average (BoundaryMajoranaSparseGenerator.realMatrix x) (smallTime x T:ℝ) (realSource x)) ≤
        BoundaryMajoranaODEBootstrap.budget (2*n x) (precision x T eps) 0 := by
  have hA : ‖BoundaryMajoranaBaseState.inputRealMatrix (smallTable x T)‖ ≤ 1/2 := by
    rw [BoundaryMajoranaODEData.smallTable_real]
    exact BoundaryMajoranaODEParameters.actual_smallStep_norm x T
  have hs : ‖(WithLp.toLp 2
      (BoundaryMajoranaBaseState.inputRealSource (BoundaryMajoranaSparseGenerator.source x)):
        EuclideanSpace ℝ (Fin (2*n x)))‖ ≤ 1 := by
    rw [BoundaryMajoranaODEData.source_real]
    exact (BoundaryMajoranaSparseFlowNorm.source_norm x hn).le
  have hh := BoundaryMajoranaInitialError.initial_errors (smallTable x T)
    (BoundaryMajoranaSparseGenerator.source x) (precision x T eps) hA hs
  rw [BoundaryMajoranaODEData.smallTable_real,BoundaryMajoranaODEData.source_real,
    ← BoundaryMajoranaTaylorAverage.average_rescale] at hh
  simpa only [seed,evolution,one_smul] using hh

theorem budget_eq (x : Input) (T eps : ℚ) :
    BoundaryMajoranaODEBootstrap.budget (2*n x) (precision x T eps) (k x T)=
      (normalizedError x T eps:ℝ) := by
  simp [normalizedError,BoundaryMajoranaODEBootstrap.budget,BoundaryMajoranaDoublingStability.rho]

/-- The exact same materialized final state, with every intermediate
stability premise internally established from the actual original input. -/
theorem state_error (x : Input) (T eps : ℚ) (heps : 0 < eps) (hn : 0 < n x) :
    ‖BoundaryMajoranaDyadicRoundNorm.realMatrix (precision x T eps) (actualState x T eps)-
      evolution (BoundaryMajoranaSparseGenerator.realMatrix x) (T:ℝ)‖ ≤
        (normalizedError x T eps:ℝ) ∧
    vectorNorm (BoundaryMajoranaDyadicRoundNorm.realVector (precision x T eps) (actualState x T eps)-
      average (BoundaryMajoranaSparseGenerator.realMatrix x) (T:ℝ) (realSource x)) ≤
        (normalizedError x T eps:ℝ) := by
  obtain ⟨hm,hv⟩ := seed_errors x T eps hn
  have hsmall : BoundaryMajoranaODEBootstrap.budget (2*n x) (precision x T eps) (k x T) ≤ 1 :=
    (BoundaryMajoranaODEParameters.actual_bootstrap_budget x T eps heps).trans (by norm_num)
  have hh := BoundaryMajoranaODEBootstrap.run_error
    (BoundaryMajoranaSparseGenerator.realMatrix x) (smallTime x T:ℝ) (realSource x)
    (precision x T eps) (k x T) (seed x T eps)
    (fun j _ => BoundaryMajoranaSparseFlowNorm.evolution_operator_norm x
      (time (smallTime x T:ℝ) j))
    (fun j _ => BoundaryMajoranaSparseFlowNorm.source_average_norm x hn
      (time (smallTime x T:ℝ) j)) hm hv hsmall (k x T) le_rfl
  have ht : time (smallTime x T:ℝ) (k x T)=(T:ℝ) := by
    simp only [smallTime,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
    exact BoundaryMajoranaODEBootstrap.endpoint_time (T:ℝ) (k x T)
  rw [ht,budget_eq] at hh
  simpa only [actualState] using hh

/-- The complete actual produced array, reindexed into the physical
Majorana space, approximates the true original coefficient integral. -/
theorem coefficient_integral_error (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x) :
    ‖(WithLp.toLp 2
      (BoundaryMajoranaArrayNorm.arrayCoefficients (tailInput x T eps)-
        BoundaryMajoranaIntegral.integratedCoefficients (n x) (fieldsReal x) (bondsReal x)
          (BoundaryMajoranaIntegral.boundarySeed (n x) hn) (T:ℝ)):
        EuclideanSpace ℝ (BoundaryMajoranaAlgebra.MajoranaIndex (n x)))‖ ≤ (eps:ℝ)/16 := by
  let v := BoundaryMajoranaDyadicRoundNorm.realVector (precision x T eps)
    (BoundaryMajoranaODEData.produce x T eps).state
  let a := average (BoundaryMajoranaSparseGenerator.realMatrix x) (T:ℝ) (realSource x)
  have hv : vectorNorm (v-a) ≤ (normalizedError x T eps:ℝ) := by
    simpa only [v,a,BoundaryMajoranaODEData.produce_state] using (state_error x T eps heps hn).2
  have hcoeff :
      BoundaryMajoranaArrayNorm.arrayCoefficients (tailInput x T eps)-
        BoundaryMajoranaSparseFlowNorm.read x ((T:ℝ) • a)=
      BoundaryMajoranaSparseFlowNorm.read x ((T:ℝ) • (v-a)) := by
    rw [BoundaryMajoranaODEData.tailInput_coefficients]
    funext z
    change (T:ℝ)*v _-(T:ℝ)*a _=(T:ℝ)*(v _-a _)
    ring
  rw [← BoundaryMajoranaSparseFlowNorm.source_time_mul_average x hn (T:ℝ)]
  change ‖(WithLp.toLp 2
    (BoundaryMajoranaArrayNorm.arrayCoefficients (tailInput x T eps)-
      BoundaryMajoranaSparseFlowNorm.read x ((T:ℝ) • a)):
        EuclideanSpace ℝ (BoundaryMajoranaAlgebra.MajoranaIndex (n x)))‖ ≤ _
  rw [hcoeff,BoundaryMajoranaSparseFlowNorm.read_norm]
  change vectorNorm ((T:ℝ) • (v-a)) ≤ _
  rw [BoundaryMajoranaDoublingStability.vectorNorm_smul]
  have hbudget := (Rat.cast_le (K := ℝ)).mpr
    (BoundaryMajoranaODEParameters.outputError_budget x T eps heps)
  push_cast at hbudget
  exact (mul_le_mul_of_nonneg_left hv (abs_nonneg (T:ℝ))).trans hbudget

/-- Original full Hamiltonian and original boundary Y, not a replacement
ODE or a caller-supplied observable law. Arbitrary signed time is allowed. -/
theorem observable_integral_error (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x) :
    ‖BoundaryMajoranaLinear.observable
        (BoundaryMajoranaArrayNorm.arrayCoefficients (tailInput x T eps))-
      (FilteredEvolution.hamiltonianDynamics
        (FilteredEvolution.PauliChain.full (n x) (fieldsReal x) (bondsReal x))
        (FilteredEvolution.PauliChain.full_hermitian (n x) (fieldsReal x) (bondsReal x))).timeIntegral
        (T:ℝ) (PaidLocalY.localTarget (n x))‖ ≤ (eps:ℝ)/16 := by
  rw [BoundaryMajoranaIntegral.boundary_timeIntegral (n x) hn (fieldsReal x) (bondsReal x) (T:ℝ),
    BoundaryMajoranaLinear.observable_sub,BoundaryMajoranaLinear.observable_norm_euclidean]
  exact coefficient_integral_error x T eps heps hn

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEAccuracy
