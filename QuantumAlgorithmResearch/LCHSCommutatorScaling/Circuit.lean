import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.BlockEncoding

/-! # The explicit three-term rescaled LCU circuit

This module identifies the actual PREPARE–SELECT–PREPARE† corner and its macro
counts. It does not assume or assert an exponential identity, a success bound,
or an elementary-gate implementation of the supplied Pauli operations.
-/
set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- The coefficient list represents the independently defined rescaled step. -/
theorem rescaled_weighted_sum_eq (P Q : Matrix I I ℂ) (a ω c s : ℝ) :
    (∑ j : Fin 3, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s j • Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q j) =
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s := by
  simp [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries, Fin.sum_univ_succ,
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator, smul_add, smul_smul,
    mul_comm, mul_left_comm]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]

/-- Every SELECT branch is unitary whenever the two supplied branches are. -/
theorem rescaledUnitaries_unitary (P Q : Matrix I I ℂ)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ) :
    ∀ j, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q j ∈ Matrix.unitaryGroup I ℂ := by
  intro j
  fin_cases j
  · simp [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries]
  · simpa [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries] using hP
  · simpa [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries] using hQ

/-- G3: the actual standard-ancilla block encoding and its precise macro counts. -/
theorem rescaled_lcu_blockEncoding_and_counts
    (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω c s : ℝ)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (hα : 0 < coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s)) :
    BlockEncoding (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s)
      (coefficientLCUUnitary (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q) 0)
      (prepareLift (I := I) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)))
      (prepareLift (I := I) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)))
      (coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s)) 0 ∧
    QueryCount (scaledLCUCircuit (I := I) (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) 0) = 1 ∧
    GateCount (scaledLCUCircuit (I := I) (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) 0) = 2 := by
  have hE := coefficientLCUUnitary_blockEncoding
    (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q) (0 : Fin 3) hα
    (rescaledUnitaries_unitary P Q hP hQ)
  rw [rescaled_weighted_sum_eq] at hE
  exact ⟨hE, rfl, rfl⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
