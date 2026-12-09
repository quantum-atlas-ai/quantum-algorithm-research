import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonEncoding
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding

open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess

-- G24's complete basis and coherent clean-work types, including the dummy bit.
example (b : ℕ) (m u : Reg b) (q : Bool) :
    Run (1 : Matrix (Reg (4*b+1)) (Reg (4*b+1)) ℂ)
      (reflectionCompile (q1ComparisonPhaseSteps b)) (Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b m u q)) =
      (if (bitVecEquiv b m).val ≤ (bitVecEquiv b u).val then (-1 : ℂ) else 1) •
        Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b m u q) := q1_comparison_phase_basis b m u q

example (b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState ((Reg b × Reg b) × Bool)) :
    Run (1 : Matrix (Reg (4*b+1)) (Reg (4*b+1)) ℂ)
      (reflectionCompile (q1ComparisonPhaseSteps b)) (q1ComparisonEmbed b ψ) =
      q1ComparisonEmbed b (fun p =>
        (if (bitVecEquiv b p.1.1).val ≤ (bitVecEquiv b p.1.2).val then (-1 : ℂ) else 1) *
          ψ p) := q1_comparison_phase_coherent b ψ

-- The exact same physical frame/program is consumed by the corner and encoding.
example (b : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1ComparisonFrame b) ∧
    (q1ComparisonFrame b)ᴴ * reflectionProgramMatrix (q1ComparisonMeanSteps b) *
      q1ComparisonFrame b = Matrix.diagonal (fun m : Reg b => (q1ComparisonValue b m : ℂ)) :=
  ⟨q1_comparison_frame_isometry b, q1_comparison_mean_corner b⟩

example (b : ℕ) : Qatlib.Concepts.BlockEncoding.BlockEncoding
    (Matrix.diagonal (fun m : Reg b => (q1ComparisonValue b m : ℂ)))
    (reflectionProgramMatrix (q1ComparisonMeanSteps b))
    (q1ComparisonFrame b) (q1ComparisonFrame b) 1 0 :=
  q1_comparison_mean_block_encoding b

-- Width zero is a real one-wire -I program, for either dummy basis value.
example (q : Bool) :
    Run (1 : Matrix (Reg 1) (Reg 1) ℂ)
      (reflectionCompile (q1ComparisonPhaseSteps 0))
      (Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput 0 (ZeroStr 0) (ZeroStr 0) q)) =
      (-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput 0 (ZeroStr 0) (ZeroStr 0) q) := by
  simpa using q1_comparison_phase_basis 0 (ZeroStr 0) (ZeroStr 0) q

-- Both strict order directions consume actual binary register values.
example (q : Bool) :
    Run (1 : Matrix (Reg 9) (Reg 9) ℂ)
      (reflectionCompile (q1ComparisonPhaseSteps 2))
      (Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput 2 ((bitVecEquiv 2).symm 1) ((bitVecEquiv 2).symm 2) q)) =
      (-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput 2
        ((bitVecEquiv 2).symm 1) ((bitVecEquiv 2).symm 2) q) := by
  have h := q1_comparison_phase_basis 2 ((bitVecEquiv 2).symm 1) ((bitVecEquiv 2).symm 2) q
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  norm_num at h
  simpa [neg_one_smul] using h

example (q : Bool) :
    Run (1 : Matrix (Reg 9) (Reg 9) ℂ)
      (reflectionCompile (q1ComparisonPhaseSteps 2))
      (Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput 2 ((bitVecEquiv 2).symm 2) ((bitVecEquiv 2).symm 1) q)) =
      Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput 2 ((bitVecEquiv 2).symm 2) ((bitVecEquiv 2).symm 1) q) := by
  have h := q1_comparison_phase_basis 2 ((bitVecEquiv 2).symm 2) ((bitVecEquiv 2).symm 1) q
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  norm_num at h
  exact h

-- The true mean corner is -1 at zero, and -1/2 at binary threshold 01.
example : ((q1ComparisonFrame 0)ᴴ *
    reflectionProgramMatrix (q1ComparisonMeanSteps 0) * q1ComparisonFrame 0)
      (ZeroStr 0) (ZeroStr 0) = (-1 : ℂ) := by
  rw [q1_comparison_mean_corner]
  norm_num [q1ComparisonValue]

example : ((q1ComparisonFrame 2)ᴴ *
    reflectionProgramMatrix (q1ComparisonMeanSteps 2) * q1ComparisonFrame 2)
      ((bitVecEquiv 2).symm 1) ((bitVecEquiv 2).symm 1) = (-1/2 : ℂ) := by
  rw [q1_comparison_mean_corner]
  norm_num [q1ComparisonValue]

#print axioms q1_comparison_phase_basis
#print axioms q1_comparison_phase_coherent
#print axioms q1_comparison_hadamard_prepare
#print axioms q1_comparison_mean_corner
#print axioms q1_comparison_mean_block_encoding
