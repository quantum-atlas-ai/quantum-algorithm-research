import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonCoinScan
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidSingletonCoinScanRegression
open SingletonCoinScanData PaidSingletonCoinScan

-- The empty block and the exact cutoff boundary return false. The preceding
-- value and low strings return true; all bits are in original MSB order.
example : output []=false := by decide
example : output [false]=true := by decide
example : output [true]=false := by decide
example : output [true,true,true,true,true]=false := by decide
example : output [true,true,true,true,false]=true := by decide
example : output [true,true,true,true,true,false]=false := by decide
example : output [true,true,true,true,false,true]=true := by decide

example (bits : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initialConfig bits)
 ⟨none,default,finalState bits⟩ (budget bits) := source_exec bits

-- The same fixed machine handles every length and every actual bit string.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<coef ∧
 ∀ bits : Bits, Runs M bits [output bits]
  (coef*(1+bits.length)^2) (coef*(1+bits.length)^2) := raw_scan

-- The actual original bit register is the complete input; no externally
-- decoded integer, bit width field, or threshold is supplied to the machine.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<coef ∧
 ∀ (a : ℕ) (bits : Reg a), Runs M (List.ofFn bits)
  [(FiniteBinaryCoin.counted DyadicSingletonPreparation.singletonCDF a bits).1]
  (coef*(1+a)^2) (coef*(1+a)^2) := raw_counted

-- The global raw input consists of the isolated coin block itself. In
-- particular this contract does not receive an integer decoded by the host.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<coef ∧
 Runs M [] [false] coef coef ∧
 Runs M [false] [true] (coef*4) (coef*4) ∧
 Runs M [true] [false] (coef*4) (coef*4) := by
 obtain ⟨q,coef,M,hcoef,hM⟩:=raw_scan
 refine ⟨q,coef,M,hcoef,?_,?_,?_⟩
 · simpa only [List.length_nil, Nat.add_zero, one_pow, Nat.mul_one, show output []=false by decide] using hM []
 · simpa only [List.length_singleton, show (1 + 1 : ℕ) ^ 2 = 4 by decide,
     show output [false]=true by decide] using hM [false]
 · simpa only [List.length_singleton, show (1 + 1 : ℕ) ^ 2 = 4 by decide,
     show output [true]=false by decide] using hM [true]
end QuantumAlgorithmResearchTests.PaidSingletonCoinScanRegression
