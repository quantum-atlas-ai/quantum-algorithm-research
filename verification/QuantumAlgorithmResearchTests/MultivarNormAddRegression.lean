import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSourcePreprocess
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Addition
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
import Qatlib.Concepts.BlockEncoding.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormAdd
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedAddBits false true [true,true] [true,false,true] = (-2,34) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedAddBits false true [true,false,true] [true,true] = (2,34) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedAddBits true true [true,true] [true,false,true] = (-8,16) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedAddBits false true [true,true] [true,true] = (0,23) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedAddBits true false [] [] = (0,1) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedAddBits true false [false,false] [false] = (0,23) := by decide

example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits (-2/3) (1/4)).1 = -5/12 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits _ _).1]; norm_num
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits (-2/3) (-1/4)).1 = -11/12 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits _ _).1]; norm_num
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatSubBits (1/4) (-2/3)).1 = 11/12 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_sub_bits _ _).1]; norm_num
example (a : ℚ) : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits a (-a)).1 = 0 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits _ _).1]; ring
example (a : ℚ) : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatSubBits a a).1 = 0 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_sub_bits _ _).1,sub_self]
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits (1/2^256) (-1/2^256)).1 = 0 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits _ _).1]; ring

example : (binomialSourcePreprocessed 0).1 = (0,1) := by
  apply Prod.ext
  · rw [(binomial_source_preprocessed _).1]; norm_num [rationalBinomialComplexSlack]
  · rw [(binomial_source_preprocessed _).2.1]
    norm_num [rationalBinomialComplexSlack,rationalBinomialGrid]
example : (binomialSourcePreprocessed (-1)).1 = (0,1) := by
  apply Prod.ext
  · rw [(binomial_source_preprocessed _).1]; norm_num [rationalBinomialComplexSlack]
  · rw [(binomial_source_preprocessed _).2.1]
    norm_num [rationalBinomialComplexSlack,rationalBinomialGrid]
example (η : ℚ) : (binomialTargetPacketSourcePreprocessed (0,0) (0,0) (-1) η).1 =
    (binomialTargetPacketPreprocessed (0,0) (0,0) (-1) η).1 :=
  (binomial_target_source_preprocessed _ _ _ _).1

example (d z : ℚ × ℚ) (τ η : ℚ) :
    let r := binomialTargetPacketSourcePreprocessed d z τ η
    let old := binomialTargetPacketPreprocessed d z τ η
    old.2.1+old.2.2.1+old.2.2.2.1+old.2.2.2.2 ≤
      r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2 := by
  dsimp only
  rw [(binomial_target_source_preprocessed _ _ _ _).2.1]
  omega

-- The actual source-preprocessed output serves a realizable noncommuting original oracle.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let r := binomialTargetPacketSourcePreprocessed (1,1) (1,-1) (1/10) (1/1000)
    let L := binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000)
    let J := 15+4*L
    let K := 2141+800*L
    let W := 126+36*L
    let p := r.1.1
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2 ≤
      binomialSourceOpGateCap J+2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*L)+(44*J^2+24*J+10)+
        132*K^2+W*(11*(2*W+1)^2+20*(2*W+1)) ∧ r.2.1 ≤ binomialSourceOpGateCap J ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_source_preprocessed_target_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

#eval Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits (-2/3) (1/4)
#eval Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatSubBits (1/4) (-2/3)
#eval Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits (-2/3) (2/3)
#eval binomialSourcePreprocessed (1/10)
#eval binomialSourcePreprocessed (-1)
#eval let r := binomialTargetPacketSourcePreprocessed (1,1) (1,-1) (1/10) (1/1000)
      (r.1.2.map List.length,r.2,
        r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2,r.1.1.bits)
#eval let r := binomialTargetPacketSourcePreprocessed (0,0) (2,0) 1 0
      (r.1.2.map List.length,r.2,r.1.1.bits)

end Tests.MultivarNormAdd
