module

import QuantumAlgorithmResearch.Concepts.QuantumCircuit.Bennett
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

open QuantumAlgorithmResearch.Concepts.QuantumCircuit.Bennett

private theorem bit_add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

private theorem restores_nonzero_work_value :
    bennett bit_add_self (Equiv.refl (Unit × ZMod 2)) ((), 1, 0) = ((), 1, 1) := by
  exact bennett_apply_of bit_add_self (Equiv.refl _) () 1 (fun _ => 1) rfl

private theorem cleans_work_after_flip :
    let flip := Equiv.prodCongr (Equiv.refl Unit) (Equiv.addRight (1 : ZMod 2))
    bennett bit_add_self flip ((), 0, 0) = ((), 0, 1) := by
  intro flip
  apply bennett_apply_of bit_add_self flip () 0 (fun _ => 1)
  change ((), (0 : ZMod 2) + 1) = ((), 1)
  rw [zero_add]

#print axioms bennett_apply
#print axioms bennett_garbage_free
#print axioms bennett_gate_count
#print axioms restores_nonzero_work_value
#print axioms cleans_work_after_flip
