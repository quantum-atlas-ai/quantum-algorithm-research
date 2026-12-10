import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPrecisionPreprocess
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Product
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
import Qatlib.Concepts.BlockEncoding.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormSigned
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example (a : ℤ) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedRat a 0 = (0,0) := by simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedRat]
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedRat (-48) 18).1 = -8/3 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_signed_rat _ _).1]
  norm_num
example : ((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedRat (-48) 18).1.num,(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedRat (-48) 18).1.den) = (-8,3) := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_signed_rat _ _).1]
  norm_num
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedRat (-(3*2^128)) (2*2^128)).1 = -3/2 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_signed_rat _ _).1,Rat.mkRat_eq_div]
  norm_num

example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits (-2/3) (3/4)).1 = -1/2 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits _ _).1]
  norm_num
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits (-2/3) (-3/4)).1 = 1/2 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits _ _).1]
  norm_num
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits (2/3) (-4/5)).1 = -5/6 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits _ _).1]
  norm_num

example (a : ℚ) : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits a 0).1 = 0 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits _ _).1,div_zero]
example (a : ℚ) : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits 0 a).1 = 0 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits _ _).1,zero_div]
example (η : ℚ) : (binomialPrecisionPreprocessed (-η)).1 = binomialScalarPrecisionGrid η := by
  rw [(binomial_precision_preprocessed _).1]
  simp [binomialScalarPrecisionGrid]
example : (binomialPrecisionPreprocessed 0).1 = 1 := by
  rw [(binomial_precision_preprocessed _).1]
  norm_num [binomialScalarPrecisionGrid]

example (η : ℚ) : (binomialTargetPacketPreprocessed (0,0) (0,0) (-1) η).1 =
    (binomialTargetPacketGridded (0,0) (0,0) (-1) η).1 :=
  (binomial_target_preprocessed _ _ _ _).1
example (d z : ℚ × ℚ) (τ η : ℚ) :
    let r := binomialTargetPacketPreprocessed d z τ η
    let old := binomialTargetPacketGridded d z τ η
    old.2.1+old.2.2.1+old.2.2.2 ≤ r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2 := by
  dsimp only
  rw [(binomial_target_preprocessed _ _ _ _).2.1]
  omega

-- One realizable noncommuting oracle consumes the actual preprocessed result and full bill.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let r := binomialTargetPacketPreprocessed (1,1) (1,-1) (1/10) (1/1000)
    let L := binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000)
    let J := 15+4*L
    let K := 2141+800*L
    let W := 126+36*L
    let P := 2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*L)
    let G := 44*J^2+24*J+10
    let R := W*(11*(2*W+1)^2+20*(2*W+1))
    let p := r.1.1
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2 ≤ P+G+132*K^2+R ∧ r.2.1 ≤ P ∧
    r.2.2.1+r.2.2.2.1+r.2.2.2.2 ≤ G+132*K^2+R ∧ r.2.2.1 ≤ G ∧
    r.2.2.2.1+r.2.2.2.2 ≤ 132*K^2+R ∧ r.2.2.2.1 ≤ 132*K^2 ∧ r.2.2.2.2 ≤ R ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_preprocessed_target_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

#eval Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedRat (-48) 18
#eval Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits (-2/3) (3/4)
#eval Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits (2/3) (-4/5)
#eval Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits (-2/3) 0
#eval binomialPrecisionPreprocessed (1/1000)
#eval let r := binomialTargetPacketPreprocessed (1,1) (1,-1) (1/10) (1/1000)
      (r.1.2.map List.length,r.2,r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2,r.1.1.bits)
#eval let r := binomialTargetPacketPreprocessed (0,0) (2,0) 1 0
      (r.1.2.map List.length,r.2,r.1.1.bits)

end Tests.MultivarNormSigned
