import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellModularAddResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- No prepared sum, guard, bank or child execution in the original-input ABI.
example : ∃ (states : ℕ) (P : PellModularAddBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ q c a : ℕ,
 Runs M (natBits q++(natBits c++natBits a))
  (natBits q++(natBits c++natBits (if q ≤ a+c then a+c-q else a+c)))
  (coef*PellModularAddBounds.sizeBudget P (natBits q++(natBits c++natBits a)).length)
  (coef*PellModularAddBounds.sizeBudget P (natBits q++(natBits c++natBits a)).length) :=
 PellModularAddResources.raw_step

-- Equality at the guard must subtract; the opposite branch keeps the sum.
example : ∃ (states : ℕ) (P : PellModularAddBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 (∀ q : ℕ, Runs M (natBits q++(natBits q++natBits 0))
  (natBits q++(natBits q++natBits 0))
  (coef*PellModularAddBounds.sizeBudget P (natBits q++(natBits q++natBits 0)).length)
  (coef*PellModularAddBounds.sizeBudget P (natBits q++(natBits q++natBits 0)).length)) ∧
 Runs M (natBits 5++(natBits 3++natBits 0)) (natBits 5++(natBits 3++natBits 3))
  (coef*PellModularAddBounds.sizeBudget P (natBits 5++(natBits 3++natBits 0)).length)
  (coef*PellModularAddBounds.sizeBudget P (natBits 5++(natBits 3++natBits 0)).length) ∧
 Runs M (natBits 5++(natBits 3++natBits 4)) (natBits 5++(natBits 3++natBits 2))
  (coef*PellModularAddBounds.sizeBudget P (natBits 5++(natBits 3++natBits 4)).length)
  (coef*PellModularAddBounds.sizeBudget P (natBits 5++(natBits 3++natBits 4)).length) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PellModularAddResources.raw_step
 refine ⟨states,P,coef,M,hcoef,?_,?_,?_⟩
 · intro q
   simpa only [PellMeshAddressRecurrence.modularAdd,Nat.zero_add,le_refl,ite_true,Nat.sub_self] using hM q q 0
 · simpa [PellMeshAddressRecurrence.modularAdd] using hM 5 3 0
 · simpa [PellMeshAddressRecurrence.modularAdd] using hM 5 3 4

example : ∃ (states : ℕ) (P : PellModularAddBounds.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ k a : ℕ,
 a<PellGateParameters.denominator k →
 Runs M (natBits (PellGateParameters.denominator k)++
  (natBits (PellMeshAddressRecurrence.coefficient k)++natBits a))
  (natBits (PellGateParameters.denominator k)++
   (natBits (PellMeshAddressRecurrence.coefficient k)++
    natBits ((a+PellMeshAddressRecurrence.coefficient k)%PellGateParameters.denominator k)))
  (coef*PellModularAddBounds.sizeBudget P (natBits (PellGateParameters.denominator k)++
   (natBits (PellMeshAddressRecurrence.coefficient k)++natBits a)).length)
  (coef*PellModularAddBounds.sizeBudget P (natBits (PellGateParameters.denominator k)++
   (natBits (PellMeshAddressRecurrence.coefficient k)++natBits a)).length) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PellModularAddResources.raw_modulo_step
 exact ⟨states,P,coef,M,hcoef,fun k a ha => hM _ _ _
  (PellGateParameters.positive_and_range k).1
  (PellMeshAddressRecurrence.coefficient_le_denominator k) ha⟩

example (P : PellModularAddBounds.Constants) {m n : ℕ} (h:m ≤ n) :
 PellModularAddBounds.sizeBudget P m ≤ PellModularAddBounds.sizeBudget P n :=
 PellModularAddBounds.sizeBudget_mono P h
