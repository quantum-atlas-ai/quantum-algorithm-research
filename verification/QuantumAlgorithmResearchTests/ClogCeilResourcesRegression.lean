import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.ClogCeilResourcesRegression

-- One machine precedes every original fraction. There is no supplied ceiling,
-- loop count, seed, measured header, trajectory or execution hypothesis.
example :
 ∃ (states : ℕ) (P : ClogCeilResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
 Runs M (RedundantGridTable.encode q)
  (natBits (Nat.clog 2 (Nat.ceil (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q))))
  (coef*ClogCeilResources.sizeBudget P (RedundantGridTable.encode q).length)
  (coef*ClogCeilResources.sizeBudget P (RedundantGridTable.encode q).length) :=
 ClogCeilResources.raw_clog_ceil

-- The same machine accepts unreduced inputs with negative denominators.
example :
 ∃ (states : ℕ) (P : ClogCeilResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (a b c d : ℕ) (h:c≠d),
 Runs M (RedundantGridTable.encode ⟨(a,b),(c,d),h⟩)
  (natBits (Nat.clog 2 (Nat.ceil (((a:ℚ)-b)/(c-d)))))
  (coef*ClogCeilResources.sizeBudget P (RedundantGridTable.encode ⟨(a,b),(c,d),h⟩).length)
  (coef*ClogCeilResources.sizeBudget P (RedundantGridTable.encode ⟨(a,b),(c,d),h⟩).length) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=ClogCeilResources.raw_clog_ceil
 exact ⟨states,P,coef,M,hcoef,fun a b c d h=>hM ⟨(a,b),(c,d),h⟩⟩

example (P : ClogCeilResources.Constants) {m n : ℕ} (h:m≤n) :
 ClogCeilResources.sizeBudget P m ≤ ClogCeilResources.sizeBudget P n :=
 ClogCeilResources.sizeBudget_mono P h

end QuantumAlgorithmResearchTests.ClogCeilResourcesRegression
