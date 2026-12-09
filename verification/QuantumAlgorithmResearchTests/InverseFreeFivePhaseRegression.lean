import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseBasis
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseReadout
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseTwirl
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped BigOperators

-- Full-space coherence and actual independent records, not a supplied signal law.
example {I : Type} [Fintype I] [DecidableEq I] (R rho : Matrix I I ℂ)
    (p m : I) (hpm : p ≠ m) (q : ℕ) :
    fivePhasePathAverage R rho p m q p m =
      (R p p * star (R m m))^q * rho p m :=
  five_phase_path_coherence R rho p m hpm q

example {I : Type} [Fintype I] [DecidableEq I] (U U0 : Matrix I I ℂ)
    (p m : I) (q : ℕ) (r : FivePhaseRecord q) (psi : Qatlib.Foundations.PureStateMath.QState I) :
    Run U (fivePhasePathCircuit U0 p m q r) psi =
      ApplyGate (fivePhasePathMatrix (U0.conjTranspose * U) p m q r) psi ∧
    QueryCount (fivePhasePathCircuit U0 p m q r) = q :=
  ⟨five_phase_path_run U U0 p m q r psi, five_phase_path_queries U0 p m q r⟩

private noncomputable def leakUnitary : Matrix (Fin 3) (Fin 3) ℂ :=
  !![7/9, -4/9, -4/9; -4/9, 1/9, -8/9; -4/9, -8/9, 1/9]
private noncomputable def leakInput : Qatlib.Foundations.PureStateMath.QState (Fin 3) := ![1/3, 2/3, 2/3]

private theorem leak_unitary : leakUnitary ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leakUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]

private theorem leak_input_normalized : Qatlib.Foundations.PureStateMath.Normalized leakInput := by
  rw [normalized_iff_inner_self]
  norm_num [Qatlib.Foundations.PureStateMath.Inner, dotProduct, leakInput, Fin.sum_univ_succ, map_ofNat]

example : leakUnitary 0 2 ≠ 0 ∧ leakUnitary 1 2 ≠ 0 := by
  change (-4/9 : ℂ) ≠ 0 ∧ (-8/9 : ℂ) ≠ 0
  norm_num

-- Two-way complement leakage survives in the path, but not as a nuisance coherence in the mean.
example : fivePhaseAverage leakUnitary 0 1 (outerProduct leakInput) 0 1 = 14/729 := by
  rw [five_phase_coherence _ _ _ _ (by decide)]
  norm_num [leakUnitary, leakInput, outerProduct_apply, map_ofNat]

-- At k=0 a real physical path differs from its random average.
example : (fivePhasePulse leakUnitary 0 1 0 * outerProduct leakInput *
    (fivePhasePulse leakUnitary 0 1 0).conjTranspose) 0 1 = 2/9 := by
  have hp : fivePhasePulse leakUnitary 0 1 0 = leakUnitary := by
    simp [fivePhasePulse, fivePhaseGate]
  rw [hp]
  have he : ApplyGate leakUnitary leakInput = -leakInput := by
    ext i
    fin_cases i <;> norm_num [ApplyGate, Matrix.mulVec, dotProduct, leakUnitary,
      leakInput, Fin.sum_univ_succ]
  have ho := conjBranch_outerProduct leakUnitary leakInput
  change leakUnitary * outerProduct leakInput * leakUnitary.conjTranspose = _ at ho
  change leakUnitary *ᵥ leakInput = -leakInput at he
  rw [ho, he]
  norm_num [outerProduct_apply, leakInput, map_ofNat]

example (q : ℕ) : Matrix.trace
    (fivePhasePathAverage leakUnitary (outerProduct leakInput) 0 1 q) = 1 := by
  induction q with
  | zero => simpa only [five_phase_path_average_zero] using
      (outerProduct_density leak_input_normalized).2
  | succ q ih =>
    rw [five_phase_path_average_succ, five_phase_average_trace _ _ leak_unitary, ih]


-- Both readout axes consume the newly executed random-record law.
example (d : ℕ) (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q : ℕ) (axis : Bool) :
    2 * fivePhaseOutcomeMass U U0 p m zero hpm (fivePhaseInput p m) q axis true - 1 =
      fivePhaseQuadrature axis
        (((U0.conjTranspose * U) p p * star ((U0.conjTranspose * U) m m))^q) :=
  five_phase_ramsey_mean U U0 hU hU0 p m zero hpm q axis

example (q : ℕ) (axis : Bool) :
    (∑ r, ∑ b, fivePhaseJointMass leakUnitary 1 0 1 2 (by decide)
      leakInput q axis r b) = 1 :=
  five_phase_joint_sum _ _ leak_unitary (Matrix.unitaryGroup _ _).one_mem
    0 1 2 (by decide) _ leak_input_normalized q axis

example (q : ℕ) :
    2 * fivePhaseOutcomeMass leakUnitary 1 0 1 2 (by decide) (fivePhaseInput 0 1)
      q false true - 1 = (7/81 : ℝ)^q := by
  rw [five_phase_ramsey_mean _ _ leak_unitary (Matrix.unitaryGroup _ _).one_mem]
  norm_num [fivePhaseQuadrature, leakUnitary, map_ofNat]
  rw [show (7/81 : ℂ) = ((7/81 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_pow, Complex.ofReal_re]

#print axioms five_phase_coherence
#print axioms five_phase_path_average_succ
#print axioms five_phase_path_coherence
#print axioms five_phase_path_run
#print axioms five_phase_path_queries
#print axioms five_phase_joint_sum
#print axioms five_phase_outcome_born
#print axioms five_phase_ramsey_mean

-- Arbitrary known basis must be compiled against the original U, not a free B-adjoint U B oracle.
example (d : ℕ) (B U U0 : Matrix (Fin d) (Fin d) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q : ℕ) (axis : Bool) :
    2 * (∑ r, fiveBasisJointMass B U U0 p m zero hpm (fivePhaseInput p m) q axis r true) - 1 =
      fivePhaseQuadrature axis
        (((B.conjTranspose * (U0.conjTranspose * U) * B) p p *
          star ((B.conjTranspose * (U0.conjTranspose * U) * B) m m))^q) :=
  five_basis_ramsey_mean B U U0 hB hU hU0 p m zero hpm q axis

-- Nonidentity known basis and a nonzero preparation label are actual program inputs.
example (q : ℕ) :
    2 * (∑ r, fiveBasisJointMass leakUnitary 1 1 0 1 2 (by decide)
      (fivePhaseInput 0 1) q false r true) - 1 = 1 := by
  rw [five_basis_ramsey_mean _ _ _ leak_unitary (Matrix.unitaryGroup _ _).one_mem
    (Matrix.unitaryGroup _ _).one_mem]
  have hu : leakUnitary.conjTranspose * leakUnitary = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp leak_unitary
  simp [hu, fivePhaseQuadrature]

#print axioms five_basis_compile_run
#print axioms five_basis_compile_queries
#print axioms five_basis_joint_sum
#print axioms five_basis_ramsey_mean
#print axioms five_basis_prepared_unitary
