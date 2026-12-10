import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinPrefixResources
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.SingletonCoinPrefixResourcesRegression
open SingletonCoinPrefixData SingletonCoinPrefixResources

-- One machine is fixed before all block lengths, bit blocks and remaining tapes.
example :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (a : ℕ) (bits : Reg a) (tail : Bits),
 Runs M (natBits a++(List.ofFn bits++tail))
  ([(FiniteBinaryCoin.counted DyadicSingletonPreparation.singletonCDF a bits).1]++tail)
  (coef*sizeBudget P (input a bits tail).length) (coef*sizeBudget P (input a bits tail).length) := raw_prefix

-- The zero-length block must not consume the first bit of the real suffix.
example :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (bits : Reg 0) (tail : Bits),
 Runs M (input 0 bits tail) (false::tail)
  (coef*sizeBudget P (input 0 bits tail).length) (coef*sizeBudget P (input 0 bits tail).length) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_prefix
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro bits tail
 have hb : bit 0 bits=false := by
  unfold bit
  rw [←SingletonCoinScanData.output_eq_counted 0 bits]
  simp only [List.ofFn_zero,SingletonCoinScanData.output_nil]
 simpa only [output,hb,List.singleton_append] using hM 0 bits tail

example (P : Constants) {m n : ℕ} (h:m≤n) : sizeBudget P m ≤ sizeBudget P n := sizeBudget_mono P h
example (P : Constants) (n : ℕ) : sizeBudget P n ≤ polyCoef P*(1+n)^4 := sizeBudget_four P n
example :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (a : ℕ) (bits : Reg a) (tail : Bits),
 Runs M (natBits a++(List.ofFn bits++tail))
  ([(FiniteBinaryCoin.counted DyadicSingletonPreparation.singletonCDF a bits).1]++tail)
  (coef*(1+(input a bits tail).length)^4) (coef*(1+(input a bits tail).length)^4) := raw_prefix_polynomial
end QuantumAlgorithmResearchTests.SingletonCoinPrefixResourcesRegression
