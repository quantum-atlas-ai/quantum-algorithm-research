import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellModularAddIteration
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (q c a r : ℕ) :
 (PaidPellModularAddIteration.step^[r]) (PaidPellModularAddIteration.item q c a)=
 PaidPellModularAddIteration.item q c (((PellMeshAddressRecurrence.modularAdd q c)^[r]) a) :=
 PaidPellModularAddIteration.iterate_item q c a r

-- This uniform trajectory cap applies to positive q, c≤q and the literal
-- zero seed. It is not asserted for unrestricted modular-add triples.
example (q c r : ℕ) (hq : 0<q) (hc : c ≤q) :
 (PaidPellModularAddIteration.encode
  ((PaidPellModularAddIteration.step^[r]) (PaidPellModularAddIteration.item q c 0))).length ≤
 3*(natBits q++(natBits c++natBits 0)).length :=
 PaidPellModularAddIteration.width_bound q c r hq hc

-- The actual loop chooses its body machine internally, before every input.
example :
 ∃ (states : ℕ) (P : PellModularAddBounds.Constants) (C coef : ℕ)
  (L : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ q c a r : ℕ,
  Runs L (natBits r++framed (natBits q++(natBits c++natBits a)))
   (natBits q++(natBits c++natBits (((PellMeshAddressRecurrence.modularAdd q c)^[r]) a)))
   (coef*(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase PaidPellModularAddIteration.encode
    PaidPellModularAddIteration.step (PaidPellModularAddIteration.work P C) r
    (PaidPellModularAddIteration.item q c a))^2)
   (coef*(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase PaidPellModularAddIteration.encode
    PaidPellModularAddIteration.step (PaidPellModularAddIteration.work P C) r
    (PaidPellModularAddIteration.item q c a))^2) :=
 PaidPellModularAddIteration.raw_loop

-- Original meshIndex, with the q/c/zero seed and outer framing still supplied.
-- This contract does not claim a machine from the sole original k/r fields.
example :
 ∃ (states : ℕ) (P : PellModularAddBounds.Constants) (C coef : ℕ)
  (L : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ k r : ℕ,
  Runs L (natBits r++framed (natBits (PellGateParameters.denominator k)++
   (natBits (PellMeshAddressRecurrence.coefficient k)++natBits 0)))
   (natBits (PellGateParameters.denominator k)++
    (natBits (PellMeshAddressRecurrence.coefficient k)++natBits (PellGateParameters.meshIndex k r)))
   (coef*PaidPellModularAddIteration.sizeBudget P C
    (natBits (PellGateParameters.denominator k)++(natBits (PellMeshAddressRecurrence.coefficient k)++natBits 0)).length r)
   (coef*PaidPellModularAddIteration.sizeBudget P C
    (natBits (PellGateParameters.denominator k)++(natBits (PellMeshAddressRecurrence.coefficient k)++natBits 0)).length r) :=
 PaidPellModularAddIteration.raw_prepared_mesh

example (r : ℕ) : ((PellMeshAddressRecurrence.modularAdd 1 1)^[r]) 0=0 := by
 rw [PellMeshAddressRecurrence.iterate_modularAdd 1 1 r (by decide) (by decide)]
 omega
example (q c : ℕ) :
 (PaidPellModularAddIteration.step^[0]) (PaidPellModularAddIteration.item q c 0)=
 PaidPellModularAddIteration.item q c 0 := rfl
example (P : PellModularAddBounds.Constants) (C n r : ℕ) :
 PaidPellModularAddIteration.budgetBase P C n r=
 10*(1+n+r+3*n)+r*(C*PellModularAddBounds.sizeBudget P (3*n))+r*(3*n) := rfl
