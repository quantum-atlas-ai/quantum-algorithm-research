import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellModularAdd
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellModularAddBounds
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalComparison
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalSubtraction
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Close all three child-machine premises of the actual modular-add body.
The same fixed raw machine preserves the original q and c fields and returns
only the updated canonical triple; no sum, flag or prepared bank is supplied. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellModularAddResources

/-- Actual arithmetic and exact original codecs, with one fixed machine before
all moduli, coefficients and residues. This total step needs no range premise. -/
theorem raw_step :
 ∃ (states : ℕ) (P : PellModularAddBounds.Constants) (coef : ℕ)
  (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ q c a : ℕ,
 Runs M (natBits q++(natBits c++natBits a))
  (natBits q++(natBits c++natBits (PellMeshAddressRecurrence.modularAdd q c a)))
  (coef*PellModularAddBounds.sizeBudget P (natBits q++(natBits c++natBits a)).length)
  (coef*PellModularAddBounds.sizeBudget P (natBits q++(natBits c++natBits a)).length) := by
 obtain ⟨qA,CA,A,hCA,hA⟩:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.raw_adder
 obtain ⟨qC,CC,C,hCC,hC⟩:=PaidNaturalComparison.raw_le
 obtain ⟨qS,CS,S,hCS,hS⟩:=PaidNaturalSubtraction.raw_subtraction
 let P:PellModularAddBounds.Constants:=⟨CA,CC,CS⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidPellModularAdd.program A C S)
  PaidPellModularAdd.rawSlot PaidPellModularAdd.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro q c a
 let tA:=CA*(1+(natBits a++natBits c).length)^2
 let tC:=CC*(1+(natBits q++natBits (a+c)).length)^2
 let tS:=CS*(1+(natBits (a+c)++natBits q).length)^2
 obtain ⟨ticks,hr,hclock⟩:=PaidPellModularAdd.source_exec A C S q c a tA tC tS
  (hA a c) (hC q (a+c)) (hS (a+c) q)
 have h:=hM (PaidPellModularAdd.input q c a) (PaidPellModularAdd.output q c a) ticks default hr
 have hs:=PellModularAddBounds.sourceBudget_bound P q c a
 change PaidPellModularAdd.budget q c a tA tC tS ≤
  PellModularAddBounds.sourceSize P (PaidPellModularAdd.input q c a).length at hs
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPellModularAdd.program A C S) ticks
  (TM2.init PaidPellModularAdd.rawSlot (PaidPellModularAdd.input q c a).reverse) ≤
  PaidPellModularAdd.budget q c a tA tC tS at hclock
 have hb:=PellModularAddBounds.compiler_fee_bound P q c a _ (hclock.trans hs)
 have hf:=Nat.mul_le_mul_left coef hb
 exact runs_mono h hf hf

/-- Under the proved one-subtraction conditions the same physical output is
exactly modular addition. The inclusive c≤q includes q=1,c=q,a=0. -/
theorem raw_modulo_step :
 ∃ (states : ℕ) (P : PellModularAddBounds.Constants) (coef : ℕ)
  (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ q c a : ℕ,
  0<q → c ≤ q → a<q →
 Runs M (natBits q++(natBits c++natBits a))
  (natBits q++(natBits c++natBits ((a+c)%q)))
  (coef*PellModularAddBounds.sizeBudget P (natBits q++(natBits c++natBits a)).length)
  (coef*PellModularAddBounds.sizeBudget P (natBits q++(natBits c++natBits a)).length) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_step
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro q c a hq hc ha
 simpa only [PellMeshAddressRecurrence.modularAdd_eq_mod q c a hq hc ha] using hM q c a

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellModularAddResources
