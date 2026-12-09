import QuantumAlgorithmResearch.LCHSCommutatorScaling.RationalModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.CoefficientError
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # The actual rational preparation circuit for the rescaled family

The backend generates two rational rotations and uses their actual inverse
word. Its successful corner is compared directly with the target operator;
coefficient phases may change discontinuously without invalidating this bound.
The input rational coefficients and the supplied SELECT operations remain
explicit. Their generation and local implementation are separate obligations.
-/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The executable rational weights are exactly the signed coefficient norms. -/
theorem rational_rescaled_weight_norm (c h d : ℚ) (j : Option (Fin 2)) :
    (rationalRescaledWeights c h d j : ℝ) =
      ‖rationalRescaledCoefficients c h d j‖ := by
  cases j with
  | none => simp [rationalRescaledWeights, rationalRescaledCoefficients, Rat.cast_abs]
  | some j =>
    fin_cases j <;>
      simp [rationalRescaledWeights, rationalRescaledCoefficients, Rat.cast_abs, norm_mul]

/-- Rational table mass agrees with the existing coefficient normalization. -/
theorem rational_rescaled_mass_eq (c h d : ℚ) :
    (rationalWeightMass (rationalRescaledWeights c h d) : ℝ) =
      coefficientMass (rationalRescaledCoefficients c h d) := by
  unfold rationalWeightMass coefficientMass
  push_cast
  exact Finset.sum_congr rfl fun j _ => rational_rescaled_weight_norm c h d j

/-- The native backend label does not change the three supplied operations. -/
theorem rational_rescaled_unitaries_unitary
    (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ) :
    ∀ j, rationalRescaledUnitaries P Q j ∈ Matrix.unitaryGroup I ℂ := by
  intro j
  cases j with
  | none => simp [rationalRescaledUnitaries]
  | some j =>
    fin_cases j
    · simpa [rationalRescaledUnitaries] using hP
    · simpa [rationalRescaledUnitaries] using hQ

/-- The rational coefficient list inherits both perturbation bounds, before
any numerical approximation of PREPARE. -/
theorem rational_rescaled_coefficient_perturbation
    (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ)
    (a ω c s : ℝ) (c' h' d' : ℚ)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ) :
    ‖(∑ j, rationalRescaledCoefficients c' h' d' j •
        rationalRescaledUnitaries P Q j) - Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s‖ ≤
      rationalRescaledCoefficientError a ω c s c' h' d' ∧
    |(rationalWeightMass (rationalRescaledWeights c' h' d') : ℝ) -
        coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s)| ≤
      rationalRescaledCoefficientError a ω c s c' h' d' := by
  let r : Fin 3 → ℂ := ![(c' : ℂ), Complex.I * (h' : ℂ), (d' : ℂ)]
  have hsum : (∑ j, rationalRescaledCoefficients c' h' d' j •
        rationalRescaledUnitaries P Q j) = ∑ j, r j • Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q j := by
    simp [rationalRescaledCoefficients, rationalRescaledUnitaries,
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries, r, Fintype.sum_option, Fin.sum_univ_succ,
      add_assoc, add_comm, add_left_comm]
  have hmass : (rationalWeightMass (rationalRescaledWeights c' h' d') : ℝ) =
      coefficientMass r := by
    simp [rationalWeightMass, rationalRescaledWeights, coefficientMass, r,
      Fintype.sum_option, Fin.sum_univ_succ, Rat.cast_abs, norm_mul,
      add_assoc, add_comm, add_left_comm]
  have hreal (q : ℚ) (x : ℝ) : ‖(q : ℂ) - (x : ℂ)‖ = |(q : ℝ) - x| := by
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have himag : ‖Complex.I * (h' : ℂ) - Complex.I * (ω : ℂ) * (s : ℂ)‖ =
      |(h' : ℝ) - ω * s| := by
    have he : Complex.I * (h' : ℂ) - Complex.I * (ω : ℂ) * (s : ℂ) =
        Complex.I * (((h' : ℝ) - ω * s : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have herr : (∑ j, ‖r j - Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s j‖) =
      rationalRescaledCoefficientError a ω c s c' h' d' := by
    simp [r, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients, Fin.sum_univ_succ,
      rationalRescaledCoefficientError, hreal, himag, ← Complex.ofReal_mul, add_assoc]
  have h := rescaled_coefficient_perturbation I P Q r
    (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) hP hQ
  rw [rescaled_weighted_sum_eq, herr, ← hsum, ← hmass] at h
  exact h

/-- G17: actual finite rational PREPARE, its counted accesses and computation,
and the raw target error of the very operator evaluated from that word. -/
theorem rational_rescaled_actual_block_encoding
    (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ)
    (a ω c s : ℝ) (c' h' d' : ℚ) (k : ℕ)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ) :
    let coeff := rationalRescaledCoefficients c' h' d'
    let w := rationalRescaledWeights c' h' d'
    let β : ℝ := (rationalWeightMass w : ℚ)
    let V := phaseAbsorbed coeff (rationalRescaledUnitaries P Q)
    let W := rationalWeightLCUWord I w k
    let A := Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate (select V) W
    let F := prepareLift (I := I) (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2)))
    0 < β →
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 1 ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 4 ∧
    (rationalWeightData w k).length = 2 ∧ rationalWeightComparisons w k = 4 * k ∧
    BlockEncoding (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s) A F F β
      (rationalRescaledCoefficientError a ω c s c' h' d' + 128 * β / (2 : ℝ) ^ k) := by
  dsimp only
  intro hβ
  let coeff := rationalRescaledCoefficients c' h' d'
  let w := rationalRescaledWeights c' h' d'
  let β : ℝ := (rationalWeightMass w : ℚ)
  let U := rationalRescaledUnitaries P Q
  let V := phaseAbsorbed coeff U
  let W := rationalWeightLCUWord I w k
  let A := evaluate (select V) W
  let F := prepareLift (I := I) (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin 2)))
  let T := ∑ j, (((w j / rationalWeightMass w : ℚ) : ℂ)) • V j
  let R := ∑ j, coeff j • U j
  have hw : ∀ j, 0 ≤ w j := by
    intro j
    cases j with
    | none => exact abs_nonneg c'
    | some j =>
      fin_cases j
      · exact abs_nonneg h'
      · exact abs_nonneg d'
  have hβrat : 0 < rationalWeightMass w := by exact_mod_cast hβ
  have hβmass : β = coefficientMass coeff := rational_rescaled_mass_eq c' h' d'
  have hα : 0 < coefficientMass coeff := by rw [← hβmass]; exact hβ
  have hV : ∀ j, V j ∈ Matrix.unitaryGroup I ℂ :=
    phaseAbsorbed_unitary coeff U (rational_rescaled_unitaries_unitary I P Q hP hQ)
  obtain ⟨hwf, hA, hq, hg, _, he⟩ :=
    rational_weight_actual_lcu_error_and_accesses 2 k I w V hw hβrat hV
  obtain ⟨_, hlen, hcomparisons⟩ :=
    rational_weight_data_ranges_and_actual_comparisons 2 k w hw
  have hamp : rationalWeightTarget w = coefficientAmplitude coeff := by
    ext j
    simp only [rationalWeightTarget, coefficientAmplitude, Rat.cast_div]
    rw [show (w j : ℝ) = ‖coeff j‖ from rational_rescaled_weight_norm c' h' d' j]
    change (Real.sqrt (‖coeff j‖ / β) : ℂ) =
      (Real.sqrt (‖coeff j‖ / coefficientMass coeff) : ℂ)
    rw [hβmass]
  have hT : T = ∑ j, (coeff j / (β : ℂ)) • U j := by
    dsimp only [T]
    rw [← weight_target_lcu I w hw hβrat V, hamp]
    change lcuMatrix (coefficientAmplitude coeff) (phaseAbsorbed coeff U) = _
    rw [coefficientLCU_matrix coeff U hα, ← hβmass]
  have hrescale : β • T = R := by
    rw [hT, hβmass]
    exact coefficientLCU_rescale coeff U hα
  have hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F := prepareLift_isIsometry _ (by simp [Qatlib.Foundations.PureStateMath.Ket])
  have he' : ‖compress F A F - T‖ ≤ 128 / (2 : ℝ) ^ k := by
    simpa only [Nat.cast_ofNat, show (64 : ℝ) * 2 = 128 by norm_num] using he
  have hraw : BlockEncoding R A F F β (128 * β / (2 : ℝ) ^ k) := by
    refine ⟨hA, hF, hF, hβ, by positivity, ?_⟩
    calc
      ‖R - β • compress F A F‖ = β * ‖compress F A F - T‖ := by
        rw [← hrescale, ← smul_sub, norm_smul, Real.norm_of_nonneg hβ.le, norm_sub_rev]
      _ ≤ β * (128 / (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left he' hβ.le
      _ = 128 * β / (2 : ℝ) ^ k := by ring
  have hcoeff := (rational_rescaled_coefficient_perturbation
    I P Q a ω c s c' h' d' hP hQ).1
  have hδ : 0 ≤ rationalRescaledCoefficientError a ω c s c' h' d' := by
    unfold rationalRescaledCoefficientError
    positivity
  have htarget : ‖Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s - R‖ ≤
      rationalRescaledCoefficientError a ω c s c' h' d' := by
    rw [norm_sub_rev]
    exact hcoeff
  refine ⟨hwf, hq, ?_, hlen, ?_, ?_⟩
  · simpa using hg
  · simpa using hcomparisons
  · simpa only [add_comm] using hraw.perturb hδ htarget

end QuantumAlgorithmResearch.LCHSCommutatorScaling
