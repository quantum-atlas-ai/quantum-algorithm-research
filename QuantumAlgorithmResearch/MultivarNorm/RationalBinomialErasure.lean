module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialErasedProducer
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketProgram

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Whole-producer erasure and the original quantum-query consumer

Exact records survive; counters and root-trial lists are not executed by the new
entry. The counted program remains an analysis specification, not a runtime oracle.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.BinomialErased

theorem source_eq (τ : ℚ) : source τ = (binomialSourcePreprocessed τ).1 := by
  simp only [source,binomialSourcePreprocessed,ratAdd_eq,ratMul_eq,ratDiv_eq,grid_eq]

theorem precision_eq (η : ℚ) : precision η = (binomialPrecisionPreprocessed η).1 := by
  simp only [precision,binomialPrecisionPreprocessed,ratMul_eq,ratDiv_eq,grid_eq]

theorem upper_eq (c : ℚ × ℚ) (N : ℕ) : upper c N = (binomialComplexUpperComputed c N).1.1 := by
  simp only [upper,binomialComplexUpperComputed,ratAdd_eq,ratMul_eq,ratDiv_eq,floor_eq,root_eq]

theorem parameters_eq (d z : ℚ × ℚ) (D Z ε : ℚ) (N : ℕ) :
    parameters d z D Z ε N = (binomialParametersComputed d z D Z ε N).1.1 := by
  simp only [parameters,binomialParametersComputed,ratAdd_eq,ratSub_eq,ratMul_eq,ratDiv_eq,floor_eq,root_eq]

theorem assembly_eq (A B D N k : ℤ) :
    assembly A B D N k = (binomialScalarAssemblyComputed A B D N k).1 := by
  simp only [assembly,binomialScalarAssemblyComputed,intMul_eq,intAdd_eq,intSub_eq]

theorem scalar_eq (c : ℚ × ℚ) (N : ℕ) : scalar c N = (binomialScalarPacketComputed c N).1.1 := by
  simp only [scalar,binomialScalarPacketComputed,intMul_eq,ratMul_eq,ratAdd_eq,ratSub_eq,
    floor_eq,root_eq,assembly_eq]

theorem grades_eq (t : ℚ) (u : ℚ × ℚ) : grades t u = (binomialGradesComputed t u).1 := by
  simp only [grades,binomialGradesComputed,any_eq]

theorem program_eq (p : BinomialParameterValues) (M : ℕ) :
    program p M = (binomialProgramComputed p M).1.1 := by
  simp only [program,binomialProgramComputed,scalar_eq,grades_eq]

/-- Unconditional equality of every original integer field, not just decoded gate values. -/
theorem target_eq (d z : ℚ × ℚ) (τ η : ℚ) :
    target d z τ η = (binomialTargetPacketArithmetic d z τ η).1.1 := by
  simp only [target,binomialTargetPacketArithmetic,source_eq,precision_eq,upper_eq,parameters_eq,program_eq]

end QuantumAlgorithmResearch.MultivarNorm.BinomialErased

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The value-only record retains the original contract, without claiming a machine-time bound. -/
theorem binomial_erased_target_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let p := BinomialErased.target d z τ η
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    p.bits ≤ 20000+7200*binomialTargetInputBits d z τ η ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  rw [BinomialErased.target_eq]
  obtain ⟨_,_,hb,_,_,rest⟩ := binomial_packet_arithmetic_target_resources d z τ η hτ hc hη S A U hU hs
  exact ⟨hb,rest⟩

end QuantumAlgorithmResearch.MultivarNorm
