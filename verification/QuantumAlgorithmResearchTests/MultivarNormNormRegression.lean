import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialNormProgram
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
import Qatlib.Concepts.BlockEncoding.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormNorm
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example (c : ℚ × ℚ) : (binomialComplexUpperComputed c 0).1.1 = 0 := by
  rw [congrArg (fun r => r.1) (binomial_complex_upper_computed c 0).1]
  simp [binomialComplexUpperAtGrid,binomialSqrtDownDivided]

example (N : ℕ) : (binomialComplexUpperComputed (0,0) N).1.1 = 0 := by
  rw [congrArg (fun r => r.1) (binomial_complex_upper_computed (0,0) N).1]
  simp [binomialComplexUpperAtGrid,rationalBinomialComplexSize]

example : (binomialComplexUpperComputed (-3,4) 14).1.1 = 11/2 := by
  rw [congrArg (fun r => r.1) (binomial_complex_upper_computed (-3,4) 14).1]
  simp only [binomialComplexUpperAtGrid,binomial_sqrt_down_divided_value]
  have hs : Nat.sqrt 100 = 10 := Nat.sqrt_eq 10
  norm_num [rationalBinomialComplexSize,rationalBinomialComplexSquare,rationalBinomialSqrtDown,hs]

-- The actual output is still a relative enclosure, not merely an equal stored trace.
example (c : ℚ × ℚ) (ε : ℚ) (hε : 0 < ε) :
    ‖rationalBinomialComplex c‖ ≤ ((binomialComplexUpperComputed c (rationalBinomialGrid ε)).1.1 : ℝ) ∧
    ((binomialComplexUpperComputed c (rationalBinomialGrid ε)).1.1 : ℝ) ≤
      (1+(ε : ℝ))*‖rationalBinomialComplex c‖ := by
  have hv : (binomialComplexUpperComputed c (rationalBinomialGrid ε)).1.1 =
      rationalBinomialComplexUpper c ε := by
    rw [congrArg (fun r => r.1) (binomial_complex_upper_computed c (rationalBinomialGrid ε)).1]
    simp only [binomialComplexUpperAtGrid,binomial_sqrt_down_divided_value]
    rfl
  rw [hv]
  exact rational_binomial_complex_upper c ε hε

example (N : ℕ) : (binomialComplexUpperComputed ((1 : ℚ)/2^256,-1/2^256) N).1 =
    (binomialComplexUpperAtGrid ((1 : ℚ)/2^256,-1/2^256) N).1 :=
  (binomial_complex_upper_computed _ _).1

example (η : ℚ) : (binomialTargetPacketNormComputed (0,0) (0,0) (-1) η).1 =
    (binomialTargetPacketSourcePreprocessed (0,0) (0,0) (-1) η).1 :=
  (binomial_target_norm_computed _ _ _ _).1

example (d z : ℚ × ℚ) (τ η : ℚ) :
    let r := binomialTargetPacketNormComputed d z τ η
    let old := binomialTargetPacketSourcePreprocessed d z τ η
    old.2.1+old.2.2.1+old.2.2.2.1+old.2.2.2.2.1+old.2.2.2.2.2 ≤
      r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+r.2.2.2.2.2.2 := by
  dsimp only
  rw [(binomial_target_norm_computed _ _ _ _).2.1]
  omega

-- The same actual run supplies a realizable noncommuting original oracle consumer.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let r := binomialTargetPacketNormComputed (1,1) (1,-1) (1/10) (1/1000)
    let L := binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000)
    let J := 15+4*L
    let K := 2141+800*L
    let W := 126+36*L
    let p := r.1.1
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+r.2.2.2.2.2.2 ≤
      2*binomialNormOpGateCap (108+36*L)+binomialSourceOpGateCap J+
        2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*L)+(44*J^2+24*J+10)+132*K^2+
          W*(11*(2*W+1)^2+20*(2*W+1)) ∧ r.2.1 ≤ 2*binomialNormOpGateCap (108+36*L) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_norm_computed_target_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

#eval let r := binomialComplexUpperComputed (-3,4) 14
      (r.1.1,r.1.2.length,r.2)
#eval let r := binomialComplexUpperComputed (0,0) 0
      (r.1.1,r.1.2.length,r.2)
#eval let r := binomialTargetPacketNormComputed (1,1) (1,-1) (1/10) (1/1000)
      (r.1.2.map List.length,r.2,
        r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+r.2.2.2.2.2.2,r.1.1.bits)
#eval let r := binomialTargetPacketNormComputed (0,0) (2,0) 1 0
      (r.1.2.map List.length,r.2,r.1.1.bits)

end Tests.MultivarNormNorm
