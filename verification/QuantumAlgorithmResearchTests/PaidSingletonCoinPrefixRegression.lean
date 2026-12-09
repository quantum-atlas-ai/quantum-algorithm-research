import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonCoinPrefix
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
namespace QuantumAlgorithmResearchTests.PaidSingletonCoinPrefixRegression
open PaidSingletonCoinPrefix

def emptyBits : Reg 0 := fun i=>Fin.elim0 i
def cutoffBits : Reg 5 := fun _=>true

-- The empty block and equality with the 5-bit cutoff both emit false;
-- arbitrary following bytes are retained, including a nonempty suffix.
example (tail : Bits) : output 0 emptyBits tail=false::tail := by
 have h:(FiniteBinaryCoin.counted DyadicSingletonPreparation.singletonCDF 0 emptyBits).1=false := by
  rw [←SingletonCoinScanData.output_eq_counted]
  decide
 simp [output,SingletonCoinPrefixData.output,SingletonCoinPrefixData.bit,h]

example (tail : Bits) : output 5 cutoffBits tail=false::tail := by
 have h:(FiniteBinaryCoin.counted DyadicSingletonPreparation.singletonCDF 5 cutoffBits).1=false := by
  rw [←SingletonCoinScanData.output_eq_counted]
  decide
 simp [output,SingletonCoinPrefixData.output,SingletonCoinPrefixData.bit,h]

-- The actual isolated-block producer is the child of the very same source
-- program; no Boolean outcome or untouched suffix is supplied as a result.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<coef ∧
 ∀ (a : ℕ) (bits : Reg a) (tail : Bits),
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial a bits tail) ⟨none,default,finalState a bits tail⟩
  (budget a bits tail (coef*(1+a)^2)) := by
 obtain ⟨q,coef,M,hcoef,hM⟩:=PaidSingletonCoinScan.raw_counted
 refine ⟨q,coef,M,hcoef,?_⟩
 intro a bits tail
 exact source_exec M a bits tail (coef*(1+a)^2) (coef*(1+a)^2) (hM a bits)

example (a : ℕ) (bits : Reg a) (tail : Bits) :
 finalState a bits tail outputSlot=(output a bits tail).reverse := output_only a bits tail
example (a : ℕ) (bits : Reg a) (tail : Bits) (k : Slot) (h:k≠outputSlot) :
 finalState a bits tail k=[] := outside a bits tail k h
end QuantumAlgorithmResearchTests.PaidSingletonCoinPrefixRegression
