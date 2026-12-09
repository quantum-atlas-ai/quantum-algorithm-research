import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonCoinScan
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! One explicit natural length, one original MSB-first singleton block, and
an arbitrary real remaining tape. This is not yet graph-level block selection. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinPrefixData

def input (a : ℕ) (bits : Reg a) (tail : Bits) := natBits a++(List.ofFn bits++tail)
def bit (a : ℕ) (bits : Reg a) :=
 (FiniteBinaryCoin.counted DyadicSingletonPreparation.singletonCDF a bits).1
def output (a : ℕ) (bits : Reg a) (tail : Bits) := [bit a bits]++tail

theorem input_length (a : ℕ) (bits : Reg a) (tail : Bits) :
 (input a bits tail).length=(natBits a).length+a+tail.length := by
 simp only [input,List.length_append,List.length_ofFn]
 omega

theorem output_length (a : ℕ) (bits : Reg a) (tail : Bits) :
 (output a bits tail).length=1+tail.length := by
 simp only [output,List.length_append,List.length_singleton]

theorem a_le (a : ℕ) (bits : Reg a) (tail : Bits) : a≤(input a bits tail).length := by
 rw [input_length];omega

theorem tail_le (a : ℕ) (bits : Reg a) (tail : Bits) : tail.length≤(input a bits tail).length := by
 rw [input_length];omega

theorem output_length_le (a : ℕ) (bits : Reg a) (tail : Bits) :
 (output a bits tail).length≤(input a bits tail).length := by
 rw [input_length,output_length,natBits_length]
 omega

theorem output_eq_scan (a : ℕ) (bits : Reg a) (tail : Bits) :
 output a bits tail=[SingletonCoinScanData.output (List.ofFn bits)]++tail := by
 rw [SingletonCoinScanData.output_eq_counted]
 rfl
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinPrefixData
