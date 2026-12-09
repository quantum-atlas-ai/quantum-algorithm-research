import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateStep
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAccumulateFrontend
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Input-only polynomial resources for the complete physical Machin State body.
All constants depend only on the fixed branch. The coarse degree-eighteen raw
bound includes actual residual erasure and physical State re-serialization.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateResources

def frontCost (n : ℕ) := 10000 * (1 + n) ^ 3
def accumulateCost (n : ℕ) := PaidMachinAccumulateFrontend.budgetCoefficient * (1 + n) ^ 3
def prefixCost (n : ℕ) := frontCost n + accumulateCost n
def counterSize (base n : ℕ) := 9 + n + (natBits (base * base)).length
def counterCost (base n : ℕ) := 100000 * counterSize base n ^ 3
def counterWidth (base n : ℕ) := 3 * counterSize base n
def accumulatorWidth (n : ℕ) := n + prefixCost n
def packDataWidth (base n : ℕ) := counterWidth base n + 1 + accumulatorWidth n
def packCost (base n : ℕ) := PaidMachinStatePack.budgetCoefficient * (1 + packDataWidth base n) ^ 3
def sourceSize (base n : ℕ) := frontCost n + accumulateCost n + counterCost base n + packCost base n + 1
def widthBudget (base n : ℕ) := n + sourceSize base n
def sizeBudget (base n : ℕ) :=
  (1 + n) ^ 2 +
    (sourceSize base n + 40 * (1 + widthBudget base n) ^ 2 +
      Fintype.card PaidMachinStateStep.Slot *
        (widthBudget base n ^ 2 + 3 * widthBudget base n + 3) + 2) +
    (1 + widthBudget base n) ^ 2

theorem sizeBudget_mono (base : ℕ) {n m : ℕ} (h : n ≤ m) :
    sizeBudget base n ≤ sizeBudget base m := by
  unfold sizeBudget widthBudget sourceSize packCost packDataWidth accumulatorWidth
    prefixCost frontCost accumulateCost counterCost counterWidth counterSize
  gcongr

theorem front_budget_bound (s : RedundantMachinRecurrence.State) :
    PaidMachinStateFrontend.budget s.power s.odd s.negative s.acc ≤ frontCost (PaidMachinStateStep.encode s).length :=
  PaidMachinStateFrontend.budget_bound s.power s.odd s.negative s.acc

theorem accumulate_budget_bound (s : RedundantMachinRecurrence.State) :
    PaidMachinAccumulate.budget s.power s.odd s.negative s.power_pos s.odd_pos s.acc ≤
      accumulateCost (PaidMachinStateStep.encode s).length := by
  have hsmall : PaidMachinAccumulate.budget s.power s.odd s.negative s.power_pos s.odd_pos s.acc ≤
      PaidMachinAccumulateFrontend.budget s.power s.odd s.negative s.power_pos s.odd_pos s.acc := by
    unfold PaidMachinAccumulateFrontend.budget
    omega
  exact hsmall.trans (PaidMachinAccumulateFrontend.budget_bound s.power s.odd s.negative s.power_pos s.odd_pos s.acc)

theorem counter_input_length (s : RedundantMachinRecurrence.State) :
    (PaidMachinCounters.input s.power s.odd).length ≤ (PaidMachinStateStep.encode s).length := by
  simp only [PaidMachinCounters.input, PaidMachinStateStep.encode, PaidMachinStateFrontend.input,
    framed, PaidMachinTerm.input, List.length_append, List.length_singleton]
  omega

theorem counter_size_bound (base : ℕ) (s : RedundantMachinRecurrence.State) :
    PaidMachinCounters.sizeBudget base s.power s.odd ≤ counterSize base (PaidMachinStateStep.encode s).length := by
  have h := counter_input_length s
  unfold PaidMachinCounters.sizeBudget counterSize
  omega

theorem counter_budget_bound (base : ℕ) (s : RedundantMachinRecurrence.State) :
    PaidMachinCounters.budget base s.power s.odd ≤ counterCost base (PaidMachinStateStep.encode s).length := by
  exact (PaidMachinCounters.budget_bound base s.power s.odd).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (counter_size_bound base s) 3))

theorem accumulator_length (base : ℕ) (s : RedundantMachinRecurrence.State) :
    (RedundantGridTable.encode (PaidMachinStateStep.nextAcc s)).length ≤ accumulatorWidth (PaidMachinStateStep.encode s).length := by
  have h := PaidStackCleanup.execution_length_le (PaidMachinStateStep.source_prefix base s)
    (.accumulate PaidMachinAccumulate.outputSlot)
  have he : PaidMachinStateStep.accumulateCode PaidMachinAccumulate.outputSlot = .accumulate PaidMachinAccumulate.outputSlot := by decide
  change (PaidMachinStateStep.afterAccumulate s (.accumulate PaidMachinAccumulate.outputSlot)).length ≤ _ at h
  rw [← he, PaidMachinStateStep.afterAccumulate_at, PaidMachinAccumulate.output] at h
  have hl : (RedundantGridTable.encode (PaidMachinStateStep.nextAcc s)).length ≤
      PaidMachinStateFrontend.budget s.power s.odd s.negative s.acc +
        PaidMachinAccumulate.budget s.power s.odd s.negative s.power_pos s.odd_pos s.acc := by
    simpa [TM2.init, he, PaidMachinStateStep.nextAcc] using h
  have hf := front_budget_bound s
  have ha := accumulate_budget_bound s
  unfold accumulatorWidth prefixCost
  omega

theorem pack_data_length (base : ℕ) (s : RedundantMachinRecurrence.State) :
    PaidMachinStatePack.dataLength (s.power * (base * base)) (s.odd + 2) (PaidMachinStateStep.nextAcc s) ≤
      packDataWidth base (PaidMachinStateStep.encode s).length := by
  have hc := (PaidMachinCounters.output_length_bound base s.power s.odd).trans
    (Nat.mul_le_mul_left 3 (counter_size_bound base s))
  have ha := accumulator_length base s
  change (PaidMachinCounters.output base s.power s.odd).length + 1 +
    (RedundantGridTable.encode (PaidMachinStateStep.nextAcc s)).length ≤ _
  unfold packDataWidth counterWidth
  omega

theorem pack_budget_bound (base : ℕ) (s : RedundantMachinRecurrence.State) :
    PaidMachinStatePack.budget (s.power * (base * base)) (s.odd + 2) (!s.negative) (PaidMachinStateStep.nextAcc s) ≤
      packCost base (PaidMachinStateStep.encode s).length := by
  exact (PaidMachinStatePack.budget_bound _ _ _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (pack_data_length base s) 1) 3))

theorem source_budget_bound (base : ℕ) (s : RedundantMachinRecurrence.State) :
    PaidMachinStateStep.budget base s ≤ sourceSize base (PaidMachinStateStep.encode s).length := by
  have hf := front_budget_bound s
  have ha := accumulate_budget_bound s
  have hc := counter_budget_bound base s
  have hp := pack_budget_bound base s
  unfold PaidMachinStateStep.budget sourceSize
  omega

/-- One fixed clean machine executes the whole original State update. -/
theorem raw_step (base : ℕ) (hb : 0 < base) :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ s : RedundantMachinRecurrence.State,
        Runs M (PaidMachinStateStep.encode s) (PaidMachinStateStep.encode (RedundantMachinRecurrence.advance base hb s))
          (coef * sizeBudget base (PaidMachinStateStep.encode s).length)
          (coef * sizeBudget base (PaidMachinStateStep.encode s).length) := by
  obtain ⟨q, M, C, hC, hM⟩ := PaidResidualCompiler.raw_residual_compiler
    (PaidMachinStateStep.program base) (.front .raw) PaidMachinStateStep.outputSlot
  refine ⟨q, C, M, hC, ?_⟩
  intro s
  let raw := PaidMachinStateStep.encode s
  let out := PaidMachinStateStep.encode (RedundantMachinRecurrence.advance base hb s)
  let B := PaidMachinStateStep.budget base s
  have e := PaidMachinStateStep.source_exec base s
  have hrun := hM raw out B default (PaidMachinStateStep.finalState base s) e (PaidMachinStateStep.output base hb s)
  have hc : B ≤ sourceSize base raw.length := source_budget_bound base s
  have hl := PaidStackCleanup.execution_length_le e PaidMachinStateStep.outputSlot
  have hout : out.length ≤ B := by
    change (PaidMachinStateStep.finalState base s PaidMachinStateStep.outputSlot).length ≤ _ at hl
    rw [PaidMachinStateStep.output base hb s] at hl
    simpa [TM2.init, PaidMachinStateStep.outputSlot, out, B] using hl
  have hw : raw.length + B ≤ widthBudget base raw.length := Nat.add_le_add_left hc _
  have ho : out.length ≤ widthBudget base raw.length := by omega
  have hf : PaidResidualCompiler.rawBudget (K := PaidMachinStateStep.Slot) raw out B ≤ sizeBudget base raw.length := by
    unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget sizeBudget
    gcongr
  have hh := Nat.mul_le_mul_left C hf
  exact runs_mono hrun hh hh

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateResources
