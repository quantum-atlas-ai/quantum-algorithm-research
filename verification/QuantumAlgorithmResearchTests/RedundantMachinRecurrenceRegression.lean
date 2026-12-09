import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantMachinRecurrence
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

example (v L : ℕ) (hv : 0 < v) :
    RedundantMachinRecurrence.term v L hv =
      div (mul (pow (neg (ofNat 1)) L)
        (pow (div (ofNat 1) (ofNat v)) (2 * L + 1))) (ofNat (2 * L + 1)) :=
  RedundantMachinRecurrence.term_eq v L hv

example (v L : ℕ) (hv : 0 < v) :
    (RedundantMachinRecurrence.run v hv L).acc =
      RedundantCayley.atan (div (ofNat 1) (ofNat v)) L :=
  RedundantMachinRecurrence.run_acc v L hv

example (v L : ℕ) (hv : 0 < v) :
    (RedundantMachinRecurrence.run v hv L).power = v ^ (2 * L + 1) ∧
    (RedundantMachinRecurrence.run v hv L).odd = 2 * L + 1 ∧
    (RedundantMachinRecurrence.run v hv L).negative = RedundantMachinRecurrence.parity L :=
  ⟨RedundantMachinRecurrence.run_power v L hv,
    RedundantMachinRecurrence.run_odd v L hv, RedundantMachinRecurrence.run_negative v L hv⟩

example : (RedundantMachinRecurrence.originalTerm 5 0).num = (1, 0) ∧
    (RedundantMachinRecurrence.originalTerm 5 0).den = (5, 0) := ⟨rfl, rfl⟩
example : (RedundantMachinRecurrence.originalTerm 5 1).num = (0, 1) ∧
    (RedundantMachinRecurrence.originalTerm 5 1).den = (375, 0) := ⟨rfl, rfl⟩
example : (RedundantMachinRecurrence.originalTerm 5 2).num = (1, 0) ∧
    (RedundantMachinRecurrence.originalTerm 5 2).den = (15625, 0) := ⟨rfl, rfl⟩

-- The exact original accumulation stores redundant cancellation, not 74/375.
example : (RedundantCayley.atan (div (ofNat 1) (ofNat 5)) 2).num = (375, 5) ∧
    (RedundantCayley.atan (div (ofNat 1) (ofNat 5)) 2).den = (1875, 0) := ⟨rfl, rfl⟩

-- A ratio recurrence preserves value but changes the original term fields.
example :
    (mul (mul (neg (RedundantMachinRecurrence.originalTerm 5 1))
      (div (ofNat 1) (ofNat 25))) (div (ofNat 3) (ofNat 5))).num = (3, 0) ∧
    (mul (mul (neg (RedundantMachinRecurrence.originalTerm 5 1))
      (div (ofNat 1) (ofNat 25))) (div (ofNat 3) (ofNat 5))).den = (46875, 0) := ⟨rfl, rfl⟩

-- Positive v is essential: inversion of zero takes the original zero branch.
example : (RedundantMachinRecurrence.originalTerm 0 0).den = (1, 0) := rfl
