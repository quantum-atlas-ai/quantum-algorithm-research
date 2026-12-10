import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateIteration
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Exact original atan computation from the sole binary iteration count.

The fixed initial State is actually loaded, every complete State update is
executed in the runtime loop, and an actual paid frontend extracts the final
accumulator. Neither powers, parity, intermediate atan values nor framing
headers are supplied by the runtime caller.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAtan

def projectionBody (n : ℕ) : ℕ := 10000 * (1 + n) ^ 3
def projectionWidth (n : ℕ) : ℕ := n + projectionBody n
def projectionSize (n : ℕ) : ℕ :=
  (1 + n) ^ 2 +
    (projectionBody n + 40 * (1 + n) ^ 2 +
      Fintype.card PaidMachinStateFrontend.Slot *
        (projectionWidth n ^ 2 + 3 * projectionWidth n + 3) + 2) +
    (1 + n) ^ 2

theorem projectionSize_mono {n m : ℕ} (h : n ≤ m) : projectionSize n ≤ projectionSize m := by
  unfold projectionSize projectionWidth projectionBody
  gcongr

/-- The original accumulator is extracted on tape and all other State and
frontend workspace data are actually cleared. -/
theorem raw_accumulator :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ s : RedundantMachinRecurrence.State, Runs M (PaidMachinStateStep.encode s) (RedundantGridTable.encode s.acc)
        (coef * projectionSize (PaidMachinStateStep.encode s).length)
        (coef * projectionSize (PaidMachinStateStep.encode s).length) := by
  obtain ⟨q, M, C, hC, hM⟩ := PaidResidualCompiler.raw_residual_compiler
    PaidMachinStateFrontend.program PaidMachinStateFrontend.Slot.raw PaidMachinStateFrontend.accumulatorSlot
  refine ⟨q, C, M, hC, ?_⟩
  intro s
  let raw := PaidMachinStateStep.encode s
  let out := RedundantGridTable.encode s.acc
  let B := PaidMachinStateFrontend.budget s.power s.odd s.negative s.acc
  have e := PaidMachinStateFrontend.source_exec s.power s.odd s.negative s.acc
  have hrun := hM raw out B default (PaidMachinStateFrontend.finalState s.power s.odd s.negative s.acc) e rfl
  have hb : B ≤ projectionBody raw.length := PaidMachinStateFrontend.budget_bound s.power s.odd s.negative s.acc
  have ho : out.length ≤ raw.length := by
    dsimp [raw, out, PaidMachinStateStep.encode, PaidMachinStateFrontend.input]
    simp only [List.length_append]
    omega
  have hw : raw.length + B ≤ projectionWidth raw.length := Nat.add_le_add_left hb _
  have hfee : PaidResidualCompiler.rawBudget (K := PaidMachinStateFrontend.Slot) raw out B ≤ projectionSize raw.length := by
    unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget projectionSize
    gcongr
  have hh := Nat.mul_le_mul_left C hfee
  exact runs_mono hrun hh hh

def runBudget (base : ℕ) (hb : 0 < base) (coef n : ℕ) : ℕ :=
  (PaidMachinStateIteration.initialBudget base hb coef n) ^ 2 +
    projectionSize (PaidMachinStateStep.encode (RedundantMachinRecurrence.expected base n hb)).length + 1

/-- One machine for each fixed positive branch constant, before every runtime
count, computes the original unreduced atan codec from natBits n alone. -/
theorem raw_atan (base : ℕ) (hb : 0 < base) :
    ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
      ∀ n : ℕ, Runs N (natBits n)
        (RedundantGridTable.encode (RedundantCayley.atan
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat base)) n))
        (C * runBudget base hb coef n) (C * runBudget base hb coef n) := by
  obtain ⟨rS, coef, CS, M, hc, hCS, hS⟩ := PaidMachinStateIteration.raw_counted_states base hb
  obtain ⟨rP, CP, P, hCP, hP⟩ := raw_accumulator
  let C := CS + CP + 1
  refine ⟨(rS + 1) + rP, coef, C, @composeMachine rS rP M P, hc, by dsimp [C]; omega, ?_⟩
  intro n
  let B := PaidMachinStateIteration.initialBudget base hb coef n
  let D := projectionSize (PaidMachinStateStep.encode (RedundantMachinRecurrence.expected base n hb)).length
  have hM := hS n
  have hP' := hP (RedundantMachinRecurrence.expected base n hb)
  have hs : CS * B ^ 2 ≤ C * B ^ 2 :=
    Nat.mul_le_mul_right _ (by dsimp [C]; omega)
  have hp : CP * D ≤ C * D := Nat.mul_le_mul_right _ (by dsimp [C]; omega)
  have hclock : CS * B ^ 2 + CP * D + 1 ≤ C * (B ^ 2 + D + 1) := by
    simp only [Nat.mul_add, Nat.mul_one]
    have hC : 1 ≤ C := by dsimp [C]; omega
    omega
  exact compose_runs M P (natBits n) (PaidMachinStateStep.encode (RedundantMachinRecurrence.expected base n hb))
    (RedundantGridTable.encode (RedundantCayley.atan
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat base)) n))
    _ _ _ _ _ _ hM hP' hclock
    (by change CS * B ^ 2 ≤ C * (B ^ 2 + D + 1); omega)
    (by change CP * D ≤ C * (B ^ 2 + D + 1); omega)

def polynomialBudget (base coef b n : ℕ) : ℕ :=
  (PaidMachinStateIteration.polynomialBudget base coef b n) ^ 2 +
    projectionSize (MachinStateSize.lengthBound b n) + 1

theorem runBudget_bound (base : ℕ) (hb : 0 < base) {b : ℕ} (hv : base ≤ 2 ^ b) (coef n : ℕ) :
    runBudget base hb coef n ≤ polynomialBudget base coef b n := by
  have hi := Nat.pow_le_pow_left (PaidMachinStateIteration.initial_budget_bound base hb hv coef n) 2
  have ho := projectionSize_mono (MachinStateSize.length_bound hb hv n)
  change projectionSize (PaidMachinStateStep.encode (RedundantMachinRecurrence.expected base n hb)).length ≤
    projectionSize (MachinStateSize.lengthBound b n) at ho
  unfold runBudget polynomialBudget
  omega

theorem bounded_atan (base : ℕ) (hb : 0 < base) :
    ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
      ∀ b n : ℕ, base ≤ 2 ^ b →
        Runs N (natBits n)
          (RedundantGridTable.encode (RedundantCayley.atan
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat base)) n))
          (C * polynomialBudget base coef b n) (C * polynomialBudget base coef b n) := by
  obtain ⟨r, coef, C, N, hc, hC, hN⟩ := raw_atan base hb
  refine ⟨r, coef, C, N, hc, hC, ?_⟩
  intro b n hv
  have hh := Nat.mul_le_mul_left C (runBudget_bound base hb hv coef n)
  exact runs_mono (hN n) hh hh

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAtan
