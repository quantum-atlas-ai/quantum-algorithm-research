import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinPrefixData
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.SingletonCoinPrefixDataRegression
open SingletonCoinPrefixData

example (a : ℕ) (bits : Reg a) (tail : Bits) :
 input a bits tail=natBits a++(List.ofFn bits++tail) := rfl
example (a : ℕ) (bits : Reg a) (tail : Bits) :
 output a bits tail=[(FiniteBinaryCoin.counted DyadicSingletonPreparation.singletonCDF a bits).1]++tail := rfl
example (a : ℕ) (bits : Reg a) (tail : Bits) :
 output a bits tail=[SingletonCoinScanData.output (List.ofFn bits)]++tail := output_eq_scan a bits tail
example (a : ℕ) (bits : Reg a) (tail : Bits) :
 a≤(input a bits tail).length ∧ tail.length≤(input a bits tail).length ∧
 (output a bits tail).length≤(input a bits tail).length :=
 ⟨a_le a bits tail,tail_le a bits tail,output_length_le a bits tail⟩

example (bits : Reg 0) (tail : Bits) : output 0 bits tail=false::tail := by
 rw [output_eq_scan]
 simp only [List.ofFn_zero,SingletonCoinScanData.output_nil,List.singleton_append]
end QuantumAlgorithmResearchTests.SingletonCoinPrefixDataRegression
