import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RetainedRitzPipelineData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedThreshold
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-!
# Explicit scalar sharing preserves the Ritz output and declared scan ledger

The same six paid scalar outputs feed both inverse assembly and the lift.
Whole-result equalities preserve denominator, entries and charge, including
the zero-label branch. These are scalar-core scan certificates; outer cosine,
angle/pi production, label dispatch and coherent DAG implementation are separate.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false

section
attribute [local irreducible] q1DyadicTScan q1DyadicSScan q1DyadicRScan
  q1DyadicTNumerator q1DyadicSNumerator q1IntegerSchurMatrixScan
  q1IntegerSchurInverseScan q1IntegerRitzLiftScan q1IntegerRitzCorrectionScan

theorem q1_retained_parameter_values (z₁ z₂ : ℤ) (q : ℕ) :
    let R := q1RetainedParameterScan z₁ z₂ q
    R.t₁ = q1DyadicTNumerator z₁ q q ∧ R.t₂ = q1DyadicTNumerator z₂ q q ∧
      R.r₁ = q1DyadicRNumerator z₁ q q q ∧ R.r₂ = q1DyadicRNumerator z₂ q q q ∧
      R.s₁ = q1DyadicSNumerator z₁ q q ∧ R.s₂ = q1DyadicSNumerator z₂ q q := by
  dsimp only [q1RetainedParameterScan]
  exact ⟨q1_dyadic_t_scan_value z₁ q q,q1_dyadic_t_scan_value z₂ q q,
    rfl,rfl,q1_dyadic_s_scan_value z₁ q q,q1_dyadic_s_scan_value z₂ q q⟩

theorem q1_angle_retained_correction_eq (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    q1AngleRetainedRitzCorrectionScan N j l B d b =
      q1AngleRitzCorrectionScan N j l B d b := by
  simp only [q1AngleRetainedRitzCorrectionScan,q1RetainedRitzCoreScan,
    q1RetainedParameterScan,q1AngleRitzCorrectionScan,q1AnglePipelineInverseScan,
    q1AngleRitzLiftScan,q1AngleTScan,q1AngleSScan,q1AngleRScan,
    q1AngleTNumerator,q1AngleRNumerator,q1DyadicRNumerator,
    q1_dyadic_t_scan_value,q1_dyadic_s_scan_value,Nat.add_assoc]

theorem q1_angle_retained_all_eq (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    q1AngleRetainedAllRitzCorrectionScan N j l B d b =
      q1AngleAllRitzCorrectionScan N j l B d b := by
  simp only [q1AngleRetainedAllRitzCorrectionScan,q1AngleAllRitzCorrectionScan,
    q1_angle_retained_correction_eq]

theorem q1_angle_retained_threshold_eq (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1AngleRetainedEntryThresholdScan N j l B d b i k =
      q1AngleEntryThresholdScan N j l B d b i k := by
  simp only [q1AngleRetainedEntryThresholdScan,q1AngleEntryThresholdScan,
    q1_angle_retained_all_eq]

end

section
attribute [local irreducible] q1AngleAllRitzCorrectionScan
  q1AngleRetainedAllRitzCorrectionScan q1AngleEntryThresholdScan
  q1AngleRetainedEntryThresholdScan q1SignedThresholdScan

theorem q1_angle_retained_pipeline (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let q := 2*N.size+B+7
    let C := q1AngleRetainedAllRitzCorrectionScan N j l B d b
    let T := q1AngleRetainedEntryThresholdScan N j l B d b i k
    let m := q1SignedThresholdWord b (C.entries i k)
    let D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun u v => (((C.entries u v : ℝ)/(2 : ℝ)^b : ℝ) : ℂ)
    0 < C.denominator ∧
      (∀ u v, -(18*(2 : ℤ)^b) ≤ C.entries u v ∧ C.entries u v ≤ 18*(2 : ℤ)^b) ∧
      (∀ u v, (C.entries u v).natAbs.size ≤ b+6) ∧
      ‖D-q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l)‖ ≤
        16/(2 : ℝ)^B+15/(2 : ℝ)^d+4/(2 : ℝ)^b ∧
      C.charge ≤ 268435456*(q+d+b+8)^3 ∧
      0 ≤ T.threshold ∧ T.threshold < (2 : ℤ)^(b+6) ∧
      q1ComparisonValue (b+6) m = (C.entries i k : ℝ)/(32*(2 : ℝ)^b) ∧
      T.charge ≤ 536870912*(q+d+b+8)^3 ∧
      ((q1ComparisonFrame (b+6))ᴴ *
        reflectionProgramMatrix (q1ComparisonMeanSteps (b+6)) *
        q1ComparisonFrame (b+6)) m m =
          (((C.entries i k : ℝ)/(32*(2 : ℝ)^b) : ℝ) : ℂ) := by
  simp only [q1_angle_retained_all_eq,q1_angle_retained_threshold_eq]
  obtain ⟨hden,hrange,hword,herror,hcore⟩ :=
    q1_angle_executed_ritz_block_error N j l B d b
  obtain ⟨hlo,hhi,hmean,hfee,hcorner,_,_⟩ :=
    q1_angle_entry_threshold N j l B d b i k
  exact ⟨hden,hrange,hword,herror,hcore,hlo,hhi,hmean,hfee,hcorner⟩

end
end QuantumAlgorithmResearch.RitzQuantumAccess
