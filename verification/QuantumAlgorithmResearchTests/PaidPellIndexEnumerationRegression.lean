import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellIndexEnumeration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example :
    ∃ (states : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))) (C : ℕ), 0 < C ∧
      ∀ q : ℕ, Runs M (emitterInput PaidPellIndexEnumeration.plan [q.bits] 0)
        (PaidPellIndexEnumeration.naturalOutput q)
        (C * ((planBits PaidPellIndexEnumeration.plan).length + 4 * q + 7 + q ^ 2 +
          q ^ 3 * (24 * q + 35)) ^ 12)
        (C * ((planBits PaidPellIndexEnumeration.plan).length + 4 * q + 7 + q ^ 2 +
          q ^ 3 * (24 * q + 35)) ^ 12) := by
  simpa only [PaidPellIndexEnumeration.input, PaidPellIndexEnumeration.budgetBase] using
    PaidPellIndexEnumeration.raw_enumeration

example :
    ∃ (states : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))) (C : ℕ), 0 < C ∧
      ∀ k : ℕ, Runs M
        (emitterInput PaidPellIndexEnumeration.plan [(PellGateParameters.denominator k).bits] 0)
        ((PellRationalSelection.indices k).flatMap PaidPellIndexEnumeration.encodeIndex)
        (C * (PaidPellIndexEnumeration.budgetBase (PellGateParameters.denominator k)) ^ 12)
        (C * (PaidPellIndexEnumeration.budgetBase (PellGateParameters.denominator k)) ^ 12) := by
  simpa only [PaidPellIndexEnumeration.input] using PaidPellIndexEnumeration.pell_enumeration

example : emit [Nat.bits 0] 0 [] PaidPellIndexEnumeration.plan = [] := rfl
example : work [Nat.bits 0] 0 [] PaidPellIndexEnumeration.plan = 1 := rfl

example : emit [Nat.bits 1] 0 [] PaidPellIndexEnumeration.plan =
    PaidPellIndexEnumeration.encodeNatural 0 0 0 false ++
      PaidPellIndexEnumeration.encodeNatural 0 0 0 true := rfl
example : work [Nat.bits 1] 0 [] PaidPellIndexEnumeration.plan = 28 := rfl

example : emit [Nat.bits 2] 0 [] PaidPellIndexEnumeration.plan =
    [PaidPellIndexEnumeration.encodeNatural 0 0 0 false,
      PaidPellIndexEnumeration.encodeNatural 0 0 0 true,
      PaidPellIndexEnumeration.encodeNatural 0 0 1 false,
      PaidPellIndexEnumeration.encodeNatural 0 0 1 true,
      PaidPellIndexEnumeration.encodeNatural 0 1 0 false,
      PaidPellIndexEnumeration.encodeNatural 0 1 0 true,
      PaidPellIndexEnumeration.encodeNatural 0 1 1 false,
      PaidPellIndexEnumeration.encodeNatural 0 1 1 true,
      PaidPellIndexEnumeration.encodeNatural 1 0 0 false,
      PaidPellIndexEnumeration.encodeNatural 1 0 0 true,
      PaidPellIndexEnumeration.encodeNatural 1 0 1 false,
      PaidPellIndexEnumeration.encodeNatural 1 0 1 true,
      PaidPellIndexEnumeration.encodeNatural 1 1 0 false,
      PaidPellIndexEnumeration.encodeNatural 1 1 0 true,
      PaidPellIndexEnumeration.encodeNatural 1 1 1 false,
      PaidPellIndexEnumeration.encodeNatural 1 1 1 true].flatten := rfl
example : work [Nat.bits 2] 0 [] PaidPellIndexEnumeration.plan = 255 := rfl
example : (emit [Nat.bits 2] 0 [] PaidPellIndexEnumeration.plan).length = 128 := rfl

example (q : ℕ) : work [q.bits] 0 [] PaidPellIndexEnumeration.plan ≤
    1 + q + q ^ 2 + q ^ 3 * (12 * q + 25) := PaidPellIndexEnumeration.work_bound q
