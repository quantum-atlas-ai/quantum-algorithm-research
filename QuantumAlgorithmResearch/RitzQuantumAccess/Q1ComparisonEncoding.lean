import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonPreparation
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonAverage
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.ProjectedUnitaryEncoding

/-!
# Exact block encoding by the actual variable-threshold mean program

The corner uses the physical Hadamard preparation, the proved clean comparison
phase and exact finite counting. The frame and unitary come from those same
programs; no comparison or state preparation oracle is supplied as a premise.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped BigOperators

private theorem q1_input_pair_eq_iff (b : ℕ) (m n u v : Reg b) :
    q1ComparisonInput b m u false = q1ComparisonInput b n v false ↔
      m = n ∧ u = v := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h (q1ComparisonMWire b i)
      simpa using hi
    · funext i
      have hi := congrFun h (q1ComparisonUWire b i)
      simpa using hi
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem q1_uniform_inner (b : ℕ) (m n : Reg b) (f g : Reg b → ℂ) :
    Qatlib.Foundations.PureStateMath.Inner (∑ u, f u • Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b m u false))
      (∑ v, g v • Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b n v false)) =
      if m = n then ∑ u, g u * star (f u) else 0 := by
  classical
  simp only [Qatlib.Foundations.PureStateMath.Inner, star_sum, star_smul, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  change (∑ v, ∑ u, g v * (star (f u) *
    Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b m u false))
      (Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b n v false)))) = _
  simp_rw [inner_ket_ket, q1_input_pair_eq_iff]
  by_cases h : m = n
  · simp [h, mul_ite]
  · simp [h]

private theorem q1_prepared_column (b : ℕ) (m : Reg b) :
    (fun x => (reflectionProgramMatrix (q1ComparisonHadamardSteps b) *
      q1ComparisonFrame b) x m) =
      ((Real.sqrt 2 : ℂ)⁻¹)^b • ∑ u : Reg b, Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b m u false) := by
  have hp := q1_comparison_hadamard_prepare b m
  rw [run_reflectionCompile] at hp
  exact hp

private theorem q1_phase_uniform (b : ℕ) (m : Reg b) :
    ApplyGate (reflectionProgramMatrix (q1ComparisonPhaseSteps b))
      (((Real.sqrt 2 : ℂ)⁻¹)^b • ∑ u : Reg b, Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b m u false)) =
      ((Real.sqrt 2 : ℂ)⁻¹)^b • ∑ u : Reg b,
        (if (bitVecEquiv b m).val ≤ (bitVecEquiv b u).val then (-1 : ℂ) else 1) •
          Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b m u false) := by
  rw [← run_reflectionCompile]
  simp only [run_reflectionCompile_smul, run_reflectionCompile_sum,
    q1_comparison_phase_basis]

/-- The actual mean program has the frozen threshold corner. -/
theorem q1_comparison_mean_corner (b : ℕ) :
    (q1ComparisonFrame b)ᴴ * reflectionProgramMatrix (q1ComparisonMeanSteps b) *
      q1ComparisonFrame b =
      Matrix.diagonal (fun m : Reg b => (q1ComparisonValue b m : ℂ)) := by
  classical
  have hleg : reflectionLegal (q1ComparisonHadamardSteps b) := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    exact hadamard_unitary
  have he : (q1ComparisonFrame b)ᴴ *
      reflectionProgramMatrix (q1ComparisonMeanSteps b) * q1ComparisonFrame b =
      (reflectionProgramMatrix (q1ComparisonHadamardSteps b) * q1ComparisonFrame b)ᴴ *
        reflectionProgramMatrix (q1ComparisonPhaseSteps b) *
        (reflectionProgramMatrix (q1ComparisonHadamardSteps b) * q1ComparisonFrame b) := by
    rw [q1ComparisonMeanSteps, reflectionProgramMatrix_append,
      reflectionProgramMatrix_append, reflectionAdjoint_matrix _ hleg,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [he]
  ext m n
  rw [Matrix.mul_assoc]
  change Qatlib.Foundations.PureStateMath.Inner
    (fun x => (reflectionProgramMatrix (q1ComparisonHadamardSteps b) *
      q1ComparisonFrame b) x m)
    (ApplyGate (reflectionProgramMatrix (q1ComparisonPhaseSteps b))
      (fun x => (reflectionProgramMatrix (q1ComparisonHadamardSteps b) *
        q1ComparisonFrame b) x n)) = _
  rw [q1_prepared_column, q1_prepared_column, q1_phase_uniform]
  simp only [Finset.smul_sum, smul_smul]
  rw [q1_uniform_inner, Matrix.diagonal_apply]
  by_cases hmn : m = n
  · subst n
    have hc : star (((Real.sqrt 2 : ℂ)⁻¹)^b) = ((Real.sqrt 2 : ℂ)⁻¹)^b := by
      simp
    rw [hc]
    have hs : (∑ u : Reg b,
        (((Real.sqrt 2 : ℂ)⁻¹)^b *
          (if (bitVecEquiv b m).val ≤ (bitVecEquiv b u).val then (-1 : ℂ) else 1)) *
            ((Real.sqrt 2 : ℂ)⁻¹)^b) =
        ((Real.sqrt 2 : ℂ)⁻¹)^(2*b) *
          (∑ u : Reg b, if (bitVecEquiv b m).val ≤ (bitVecEquiv b u).val
            then (-1 : ℂ) else 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [show 2*b = b+b by omega, pow_add]
      ring
    rw [hs]
    simpa only [ite_true] using q1_comparison_sign_mean b m
  · simp [hmn]

/-- Actual unitary, actual frame, and actual corner give exact normalization 1. -/
theorem q1_comparison_mean_block_encoding (b : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding
      (Matrix.diagonal (fun m : Reg b => (q1ComparisonValue b m : ℂ)))
      (reflectionProgramMatrix (q1ComparisonMeanSteps b))
      (q1ComparisonFrame b) (q1ComparisonFrame b) 1 0 := by
  apply Qatlib.Concepts.BlockEncoding.ProjectedUnitaryEncoding.toBlockEncoding
  exact ⟨(q1_comparison_programs_unitary b).2,
    q1_comparison_frame_isometry b, q1_comparison_frame_isometry b,
    q1_comparison_mean_corner b⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
