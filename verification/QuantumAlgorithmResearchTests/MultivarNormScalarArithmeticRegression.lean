import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketProgram
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import Qatlib.Concepts.BlockEncoding.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormScalarArithmetic
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example : (binomialIntMulBits (-3) 4).1 = -12 := by decide
example : (binomialIntAddBits (-7) 7).1 = 0 := by decide
example : (binomialIntSubBits (-7) 3).1 = -10 := by decide
example : (binomialScalarAssemblyComputed (-2) 3 7 5 4).1 = ⟨-1260,1890,3644,4294⟩ := by
  rw [(binomial_scalar_assembly_computed _ _ _ _ _).1]
  norm_num

-- Raw record identity holds even outside the disk and at grid zero.
example (N : ℕ) : (binomialScalarPacketComputed (2,-3) N).1 =
    (binomialRationalPacketDivided (2,-3) N).1 := (binomial_scalar_packet_computed _ _).1
example (c : ℚ × ℚ) : (binomialScalarPacketComputed c 0).1 =
    (binomialRationalPacketDivided c 0).1 := (binomial_scalar_packet_computed _ _).1
example (N : ℕ) : (binomialScalarPacketComputed (1/2^256,-1/2^256) N).1 =
    (binomialRationalPacketDivided (1/2^256,-1/2^256) N).1 := (binomial_scalar_packet_computed _ _).1

example (u : ℚ × ℚ) : (binomialGradesComputed 0 u).1 = (false,false) := by
  rw [(binomial_grades_computed _ _).1]
  simp [binomialGradeEnabled]
example (t : ℚ) (ht : t ≠ 0) : (binomialGradesComputed t (0,0)).1 = (true,false) := by
  rw [(binomial_grades_computed _ _).1]
  simp [binomialGradeEnabled,ht]
example : (binomialGradesComputed (-1/2) (0,-1/3)).1 = (true,true) := by
  rw [(binomial_grades_computed _ _).1]
  norm_num [binomialGradeEnabled]

example (τ η : ℚ) : (binomialTargetPacketArithmetic (0,0) (0,0) τ η).1 =
    (binomialTargetPacketParametersComputed (0,0) (0,0) τ η).1 := (binomial_target_arithmetic _ _ _ _).1

-- A noncommuting original oracle consumes the actual fully arithmetic output.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let r := binomialTargetPacketArithmetic (1,1) (1,-1) (1/10) (1/1000)
    let L := binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000)
    let p := r.1.1
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+
      r.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2.2 ≤ binomialArithmeticTotalGateCap L ∧
    r.2.1 ≤ binomialProgramOpGateCap (1454+492*L) (5+2*L) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ 126+36*L ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_packet_arithmetic_target_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

#eval binomialScalarAssemblyComputed (-2) 3 7 5 4
#eval let r := binomialScalarPacketComputed (-2/7,3/7) 5
      (r.1.1,r.1.2.length,r.2)
#eval let r := binomialScalarPacketComputed (2,-3) 0
      (r.1.1,r.1.2.length,r.2)
#eval binomialGradesComputed (-1/2) (0,-1/3)
#eval let r := binomialTargetPacketArithmetic (1,1) (1,-1) (1/10) (1/1000)
      (r.1.2.map List.length,r.2,r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+
        r.2.2.2.2.2.1+r.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2.2,r.1.1.bits)
#eval let r := binomialTargetPacketArithmetic (0,0) (2,0) 1 0
      (r.1.2.map List.length,r.2,r.1.1.bits)

end Tests.MultivarNormScalarArithmetic
