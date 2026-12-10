import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialErasure
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Erased
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Product
import Qatlib.Concepts.BlockEncoding.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormErasure
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

-- The erased functions really run, without producing gate counts or trial lists.
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.add 3 [true,true,true] [true] false = [false,false,false,true] := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.divmod [true,true] [true,true,true] = ([false,true,false],[true,false,false]) := by
  decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.gcdRun 4 0 [true,false] [true] = [true,false] := rfl
example : BinomialErased.root 10 = 3 := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduce 48 18 = (8,3) := by decide
example : BinomialErased.signed (-48) 18 = -8/3 := by
  rw [BinomialErased.signed_eq,(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_signed_rat _ _).1]
  norm_num
example (a : ℚ) : BinomialErased.ratDiv a 0 = 0 := by
  rw [BinomialErased.ratDiv_eq,(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits _ _).1,div_zero]
example : BinomialErased.assembly (-2) 3 7 5 4 = ⟨-1260,1890,3644,4294⟩ := by decide
example (τ η : ℚ) : BinomialErased.target (1/(2^256),0) (0,-1/(2^256)) τ η =
    (binomialTargetPacketArithmetic (1/(2^256),0) (0,-1/(2^256)) τ η).1.1 :=
  BinomialErased.target_eq _ _ _ _
example (η : ℚ) : BinomialErased.target (0,0) (0,0) (-1) η =
    (binomialTargetPacketArithmetic (0,0) (0,0) (-1) η).1.1 := BinomialErased.target_eq _ _ _ _

-- No accounted target is evaluated to supply this oracle's packet.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let p := BinomialErased.target (1,1) (1,-1) (1/10) (1/1000)
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    p.bits ≤ 20000+7200*binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000) ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_erased_target_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

#eval let p := BinomialErased.target (1,1) (1,-1) (1/10) (1/1000)
      let old := binomialTargetPacketArithmetic (1,1) (1,-1) (1/10) (1/1000)
      (p == old.1.1,p.bits,binomialTraceSteps old.1.2)
#eval let p := BinomialErased.target (0,0) (2,0) 1 0
      (p == (binomialTargetPacketArithmetic (0,0) (2,0) 1 0).1.1,p.bits)
#eval BinomialErased.assembly (-2) 3 7 5 4
#eval BinomialErased.root 10

end Tests.MultivarNormErasure
