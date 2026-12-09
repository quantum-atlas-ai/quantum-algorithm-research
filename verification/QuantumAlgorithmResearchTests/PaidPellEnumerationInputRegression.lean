import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellEnumerationInput
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The only runtime source is the original canonical natural field.
example (q : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellEnumerationInput.program
 (TM2.init PaidPellEnumerationInput.rawSlot (natBits q).reverse)
 ⟨none,default,Function.update (fun _=>[]) PaidPellEnumerationInput.outputSlot
   (emitterInput PaidPellIndexEnumeration.plan [q.bits] 0).reverse⟩
 (1000000*(1+PaidPellEnumerationInput.prefixWord.length+(natBits q).length)^3) :=
 PaidPellEnumerationInput.source_exec q

-- The fixed actual machine precedes every q; no q.bits/header bank is supplied.
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ q : ℕ, Runs M (natBits q)
  (planBits PaidPellIndexEnumeration.plan++natBits 1++framed q.bits++natBits 0)
  (coef*(1+(natBits q).length)^3) (coef*(1+(natBits q).length)^3) := by
 obtain ⟨states,coef,M,hcoef,hM⟩:=PaidPellEnumerationInput.raw_input
 refine ⟨states,coef,M,hcoef,?_⟩
 intro q
 simpa only [PaidPellIndexEnumeration.input,emitterInput,List.length_singleton,
  List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using hM q

-- The same run continues through the actual frozen emitter, including both signs.
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ q : ℕ, Runs M (natBits q)
  ((List.range q).flatMap fun r=>(List.range q).flatMap fun s=>
   (List.range q).flatMap fun t=>
    (natBits r++natBits s++natBits t++natBits 0)++
    (natBits r++natBits s++natBits t++natBits 1))
  (coef*((2*q+2)^3+(PaidPellIndexEnumeration.budgetBase q)^12+1))
  (coef*((2*q+2)^3+(PaidPellIndexEnumeration.budgetBase q)^12+1)) := by
 obtain ⟨states,coef,M,hcoef,hM⟩:=PaidPellEnumerationInput.raw_enumeration
 refine ⟨states,coef,M,hcoef,?_⟩
 intro q
 simpa only [PaidPellIndexEnumeration.naturalOutput,PaidPellIndexEnumeration.encodeNatural,
  Bool.false_eq_true,ite_false,ite_true,PaidPellEnumerationInput.enumerationSize] using hM q

-- Literal original Pell index ABI consumer, with machine fixed before k.
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ k : ℕ, Runs M (natBits (PellGateParameters.denominator k))
  ((PellRationalSelection.indices k).flatMap PaidPellIndexEnumeration.encodeIndex)
  (coef*PaidPellEnumerationInput.enumerationSize (PellGateParameters.denominator k))
  (coef*PaidPellEnumerationInput.enumerationSize (PellGateParameters.denominator k)) :=
 PaidPellEnumerationInput.pell_enumeration

example : PaidPellIndexEnumeration.naturalOutput 0=[] := rfl
example : PaidPellIndexEnumeration.naturalOutput 1=
 PaidPellIndexEnumeration.encodeNatural 0 0 0 false++
 PaidPellIndexEnumeration.encodeNatural 0 0 0 true := rfl
example : PaidPellEnumerationInput.output 0=
 planBits PaidPellIndexEnumeration.plan++natBits 1++natBits 0++natBits 0 := by
 simpa only [PaidPellEnumerationInput.prefixWord,framed,Nat.zero_bits,List.length_nil,List.append_nil,
  List.append_assoc] using PaidPellEnumerationInput.output_layout 0
example (q : ℕ) : PaidPellEnumerationInput.finalState q (.read .value)=[] := by
 simp [PaidPellEnumerationInput.finalState,PaidPellEnumerationInput.outputSlot]
example (q : ℕ) : PaidPellEnumerationInput.finalState q (.frame .source)=[] := by
 simp [PaidPellEnumerationInput.finalState,PaidPellEnumerationInput.outputSlot]
example (q : ℕ) : PaidPellEnumerationInput.finalState q PaidPellEnumerationInput.rawSlot=[] := by
 simp [PaidPellEnumerationInput.finalState,PaidPellEnumerationInput.rawSlot,PaidPellEnumerationInput.outputSlot]
