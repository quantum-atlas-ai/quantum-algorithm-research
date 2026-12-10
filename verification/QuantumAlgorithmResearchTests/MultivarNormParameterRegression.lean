import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialParameterProgram
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import Qatlib.Concepts.BlockEncoding.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormParameter
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example (d z : ℚ × ℚ) (D Z ε : ℚ) :
    (binomialParametersComputed d z D Z ε 0).1.1.amplitude = 0 := by
  rw [(binomial_parameters_computed _ _ _ _ _ _).1]
  simp [binomialParameterReference,binomialSqrtDownDivided]

-- Pure xy reaches t=1. The zero coupling defect is retained rather than excluded.
example : (binomialParametersComputed (0,0) (2,0) 0 2 0 1).1.1.amplitude = 1 := by
  rw [(binomial_parameters_computed _ _ _ _ _ _).1]
  simp only [binomialParameterReference,binomial_sqrt_down_divided_value]
  norm_num [rationalBinomialScale,rationalBinomialNorm,rationalBinomialSqrtDown]

example : (binomialParametersComputed (0,0) (2,0) 0 2 0 1).1.1.coupling = (0,0) := by
  rw [(binomial_parameters_computed _ _ _ _ _ _).1]
  simp [binomialParameterReference,binomialRationalCoupling]

-- Complete old output and all six previous bills, including degenerate totalized inputs.
example (η : ℚ) :
    (binomialTargetPacketParametersComputed (0,0) (0,0) (-1) η).1 =
      (binomialTargetPacketNormComputed (0,0) (0,0) (-1) η).1 :=
  (binomial_target_parameters_computed _ _ _ _).1

-- The program consumes the supplied coupling, not a newly recomputed diagonal/(1-t^2).
example (p : BinomialParameterValues) (δ : ℚ × ℚ) (M : ℕ) :
    binomialProgramFromParameters {p with diagonal := δ} M = binomialProgramFromParameters p M := rfl

example (d z : ℚ × ℚ) (τ η : ℚ) :
    let r := binomialTargetPacketParametersComputed d z τ η
    let old := binomialTargetPacketNormComputed d z τ η
    old.2.1+old.2.2.1+old.2.2.2.1+old.2.2.2.2.1+old.2.2.2.2.2.1+old.2.2.2.2.2.2 ≤
      r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+r.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2 := by
  dsimp only
  rw [(binomial_target_parameters_computed _ _ _ _).2.1]
  omega

example (τ η : ℚ) :
    (binomialTargetPacketParametersComputed (1/(2^256),0) (0,-1/(2^256)) τ η).1 =
      (binomialTargetPacketNormComputed (1/(2^256),0) (0,-1/(2^256)) τ η).1 :=
  (binomial_target_parameters_computed _ _ _ _).1

-- The new parameter input chain is consumed by a realizable noncommuting original oracle.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let r := binomialTargetPacketParametersComputed (1,1) (1,-1) (1/10) (1/1000)
    let L := binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000)
    let p := r.1.1
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+r.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2 ≤
      binomialParameterTotalGateCap L ∧ r.2.1 ≤ binomialParameterOpGateCap (1454+492*L) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ 126+36*L ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_parameters_target_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

#eval let r := binomialParametersComputed (0,0) (2,0) 0 2 0 1
      (r.1.1,r.1.1.heightBits,r.1.2.length,r.2)
#eval let r := binomialParametersComputed (1,-1) (2,-3) 0 0 (-1) 0
      (r.1.1,r.1.2.length,r.2)
#eval let r := binomialTargetPacketParametersComputed (1,1) (1,-1) (1/10) (1/1000)
      (r.1.2.map List.length,r.2,
        r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+r.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2,r.1.1.bits)
#eval let r := binomialTargetPacketParametersComputed (0,0) (2,0) 1 0
      (r.1.2.map List.length,r.2,r.1.1.bits)

end Tests.MultivarNormParameter
