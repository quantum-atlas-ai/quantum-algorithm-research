import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinPiResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The complete consumer has no branch-machine Runs hypothesis and supplies
-- neither d+3 nor either scaled atan codec as input.
example : ∃ (q D C : ℕ) (M : TM0.Machine TM.Symbol (Fin (q + 1))), 0 < D ∧ 0 < C ∧
    ∀ d : ℕ, Runs M (natBits d) (RedundantGridTable.encode (RedundantCayley.pi d))
      (C * PaidMachinPiResources.sizeBudget D d) (C * PaidMachinPiResources.sizeBudget D d) :=
  PaidMachinPiResources.raw_pi

example (D d : ℕ) : PaidMachinPiSource.budget D d ≤ PaidMachinPiResources.sourceSize D d :=
  PaidMachinPiResources.source_budget_bound D d

example (d : ℕ) :
    (RedundantGridTable.encode (RedundantCayley.pi d)).length ≤ 8 * RedundantCayley.piBudget d + 12 :=
  PaidMachinPiResources.output_length_bound d

-- These bounds concern the actual unreduced fields of both Machin branches.
example (d : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound
    (4 + MachinStateSize.accBound 3 (d + 3) + 1) (PaidMachinPiSource.left d) :=
  PaidMachinPiResources.left_bound d
example (d : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound
    (2 + MachinStateSize.accBound 8 (d + 3) + 1) (PaidMachinPiSource.right d) :=
  PaidMachinPiResources.right_bound d

example : PaidMachinPiResources.countWidth 0 = 7 := rfl
example : PaidMachinPiResources.leftBound 0 = 77 := rfl
example : PaidMachinPiResources.rightBound 0 = 120 := rfl
example : PaidMachinPiResources.outWidth 0 = 1964 := rfl
