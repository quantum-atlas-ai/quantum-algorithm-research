import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarLeakageExecution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Matrix.Norms.L2Operator BigOperators

example {d : ℕ} (P0 U U0 : Operator d) (E : Matrix (Fin d) (Fin 2) ℂ)
    (zero : Fin d) (k : Fin 4) (hP : IsOrthogonalProjector P0)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hE : E.conjTranspose * E = 1)
    (hPE : P0 * E = 0) (delta : ℝ)
    (hc : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U - z • U0‖ ≤ delta) :
    polarLeakageProbability P0 U U0 E zero k true ≤ delta^2 :=
  polar_leakage_probability_rare P0 U U0 E zero k hP hU0 hE hPE delta hc

example {d : ℕ} (P0 U U0 : Operator d) (E : Matrix (Fin d) (Fin 2) ℂ)
    (zero : Fin d) :
    polarLeakageReconstruct (fun k => polarLeakageProbability P0 U U0 E zero k true) =
      (P0 * U0.conjTranspose * U * E).conjTranspose * (P0 * U0.conjTranspose * U * E) :=
  polar_leakage_executed_gram P0 U U0 E zero

private noncomputable def embed : Matrix (Fin 3) (Fin 2) ℂ := !![1,0; 0,1; 0,0]
private noncomputable def leakP : Operator 3 := !![0,0,0; 0,0,0; 0,0,1]
private noncomputable def leakU : Operator 3 :=
  !![7/9,-4/9,-4/9; -4/9,1/9,-8/9; -4/9,-8/9,1/9]

private theorem embed_isometry : embed.conjTranspose * embed = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [embed, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]

private theorem leak_projector : IsOrthogonalProjector leakP := by
  refine ⟨?_, ?_⟩
  · change leakP * leakP = leakP
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [leakP, Matrix.mul_apply, Fin.sum_univ_succ]
  · change leakP.conjTranspose = leakP
    ext i j
    fin_cases i <;> fin_cases j <;> simp [leakP, Matrix.conjTranspose_apply]

private theorem leak_unitary : leakU ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leakU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]

-- The actual preparation starts from Ket 2, not from an unknown supplied state.
example (k : Fin 4) :
    (∑ b, polarLeakageProbability leakP leakU 1 embed 2 k b) = 1 ∧
      QueryCount (polarLeakageCircuit (1 : Operator 3) embed 2 k) = 1 :=
  ⟨polar_leakage_probability_sum leakP leakU 1 embed 2 k leak_projector leak_unitary
    (Matrix.unitaryGroup _ _).one_mem embed_isometry,
    (polar_leakage_circuit_queries 1 embed 2 k).1⟩

-- The physical true probability is strictly nonzero for a leaking oracle.
example : polarLeakageProbability leakP leakU 1 embed 2 0 true = 16/81 := by
  rw [polar_leakage_probability_eq, polarLeakageMass, norm_toEuclidean_fromVec_sq]
  norm_num [leakP, leakU, embed, Projector, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, polarLeakageProbe, Qatlib.Foundations.PureStateMath.Ket, Fin.sum_univ_succ, Complex.norm_def,
    Complex.normSq_apply, Real.sq_sqrt]
  rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]

-- No leakage is not failure to terminate: the other outcome keeps mass one.
example (k : Fin 4) : polarLeakageProbability leakP 1 1 embed 2 k true = 0 := by
  have he : leakP * (1 : Operator 3).conjTranspose * 1 * embed = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [leakP, embed, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [polar_leakage_probability_eq, he]
  rw [polarLeakageMass, norm_toEuclidean_fromVec_sq]
  simp

#print axioms polar_leakage_input_normalized
#print axioms polar_leakage_circuit_run
#print axioms polar_leakage_circuit_queries
#print axioms polar_leakage_circuit_unitary
#print axioms polar_leakage_probability_sum
#print axioms polar_leakage_probability_eq
#print axioms polar_leakage_executed_gram
#print axioms polar_leakage_probability_rare
