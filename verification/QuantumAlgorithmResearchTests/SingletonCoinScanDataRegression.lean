import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinScanData
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FiniteBinaryCoin DyadicSingletonPreparation SingletonCoinScanData
namespace QuantumAlgorithmResearchTests.SingletonCoinScanDataRegression

example : output []=false := rfl
example : output [false]=true := by decide
example : output [true]=false := by decide
example : output [false,true]=true := by decide
example : output [true,true]=false := by decide
example : output [true,true,true,true,true]=false := by decide
example : output [true,true,true,true,false]=true := by decide
example (a : ℕ) (bits : Reg a) :
 (counted singletonCDF a bits).1=true ↔ 50*((bitVecEquiv a bits).val+1)≤49*2^a := counted_iff_threshold a bits
example (a : ℕ) (bits : Reg a) : value (List.ofFn bits)=(bitVecEquiv a bits).val := value_reg a bits
example (a : ℕ) (bits : Reg a) : output (List.ofFn bits)=(counted singletonCDF a bits).1 := output_eq_counted a bits
example (bits : List Bool) : (scan bits).1.val=remainder bits.length ∧
 (scan bits).2=orderOf (value bits) (threshold bits.length) := scan_spec bits
example (a : ℕ) : threshold (a+1)=2*threshold a+(if 25≤remainder a then 1 else 0) := threshold_succ a
example (a : ℕ) : remainder (a+1)=2*remainder a%50 := remainder_succ a

-- The tempting comparison without the extra one is wrong at a=1,k=1.
example : 50*1<49*2^1 := by decide
example : ¬50*(1+1)≤49*2^1 := by decide
end QuantumAlgorithmResearchTests.SingletonCoinScanDataRegression
