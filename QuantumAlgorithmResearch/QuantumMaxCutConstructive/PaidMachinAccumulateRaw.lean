import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAccumulateFrontend
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! A clean raw TM0 for a complete original atan accumulator update.

The residual compiler actually erases the finite arithmetic workspace. The
input still supplies the current counter/sign state and accumulator; updating
and serializing the entire next state is a separate remaining composition.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAccumulateRaw

def coreBudget (n : ℕ) : ℕ := PaidMachinAccumulateFrontend.budgetCoefficient * (1 + n) ^ 3
def widthBudget (n : ℕ) : ℕ := n + coreBudget n
def sizeBudget (n : ℕ) : ℕ :=
  (1 + n) ^ 2 +
    (coreBudget n + 40 * (1 + widthBudget n) ^ 2 +
      Fintype.card PaidMachinAccumulateFrontend.Slot * (widthBudget n ^ 2 + 3 * widthBudget n + 3) + 2) +
    (1 + widthBudget n) ^ 2

/-- One fixed machine, with a literal input-length polynomial of degree six.
No body-execution or workspace-clearance premise is delegated to the caller. -/
theorem raw_accumulate :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ (power odd : ℕ) (negative : Bool) (hp : 0 < power) (ho : 0 < odd)
        (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
        Runs M (PaidMachinAccumulateFrontend.input power odd negative acc)
          (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add acc
            (RedundantMachinRecurrence.termData negative power odd hp ho)))
          (coef * sizeBudget (PaidMachinAccumulateFrontend.input power odd negative acc).length)
          (coef * sizeBudget (PaidMachinAccumulateFrontend.input power odd negative acc).length) := by
  obtain ⟨q, M, C, hC, hM⟩ := PaidResidualCompiler.raw_residual_compiler
    PaidMachinAccumulateFrontend.program PaidMachinAccumulateFrontend.Slot.raw PaidMachinAccumulateFrontend.outputSlot
  refine ⟨q, C, M, hC, ?_⟩
  intro power odd negative hp ho acc
  let item := RedundantMachinRecurrence.termData negative power odd hp ho
  let raw := PaidMachinAccumulateFrontend.input power odd negative acc
  let out := RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add acc item)
  let B := PaidMachinAccumulateFrontend.budget power odd negative hp ho acc
  have e := PaidMachinAccumulateFrontend.source_exec power odd negative hp ho acc
  have hrun := hM raw out B default (PaidMachinAccumulateFrontend.finalState acc item) e (PaidMachinAccumulateFrontend.output acc item)
  have hb : B ≤ coreBudget raw.length := PaidMachinAccumulateFrontend.budget_bound power odd negative hp ho acc
  have hl := PaidStackCleanup.execution_length_le e PaidMachinAccumulateFrontend.outputSlot
  have hout : out.length ≤ B := by
    change (PaidMachinAccumulateFrontend.finalState acc item PaidMachinAccumulateFrontend.outputSlot).length ≤ _ at hl
    rw [PaidMachinAccumulateFrontend.output acc item] at hl
    simpa [PaidMachinAccumulateFrontend.outputSlot, TM2.init, out, B, item] using hl
  have hw : raw.length + B ≤ widthBudget raw.length := Nat.add_le_add_left hb _
  have ho' : out.length ≤ widthBudget raw.length := by
    omega
  have hfee : PaidResidualCompiler.rawBudget (K := PaidMachinAccumulateFrontend.Slot) raw out B ≤ sizeBudget raw.length := by
    unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget sizeBudget
    gcongr
  have hcost := Nat.mul_le_mul_left C hfee
  exact runs_mono hrun hcost hcost

def originalInput (v L : ℕ) : Bits :=
  PaidMachinAccumulateFrontend.input (v ^ (2 * L + 1)) (2 * L + 1) (RedundantMachinRecurrence.parity L)
    (RedundantCayley.atan (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat v)) L)

/-- A real clean accumulator step at the exact original recurrence. It still
starts from the supplied current atan value and supplied counter fields. -/
theorem raw_original_step :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ (v L : ℕ) (_hv : 0 < v),
        Runs M (originalInput v L)
          (RedundantGridTable.encode (RedundantCayley.atan
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat v)) (L + 1)))
          (coef * sizeBudget (originalInput v L).length)
          (coef * sizeBudget (originalInput v L).length) := by
  obtain ⟨q, C, M, hC, hM⟩ := raw_accumulate
  refine ⟨q, C, M, hC, ?_⟩
  intro v L hv
  have h := hM (v ^ (2 * L + 1)) (2 * L + 1) (RedundantMachinRecurrence.parity L)
    (pow_pos hv _) (by omega)
    (RedundantCayley.atan (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat v)) L)
  change Runs M (originalInput v L)
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add _ (RedundantMachinRecurrence.term v L hv))) _ _ at h
  rw [RedundantMachinRecurrence.term_eq] at h
  exact h

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAccumulateRaw
