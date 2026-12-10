module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintComparison
import Mathlib.Tactic.Ring

/-! # Directional oracle charges of the measured comparison -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm

open Matrix
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

/-- Lifting a physical word to its actual quantum events keeps its projected charge. -/
private theorem quantumEvents_charge {q : ℕ} (c : QuantumCounter) (w : Word q) :
    eventTotal (quantumEventCharge c) (w.map RunEvent.quantum) = quantumCharge c w := by
  simp only [eventTotal, quantumCharge, List.map_map, Function.comp_def, quantumEventCharge]

/-- Even a continued rejection's measured H/T reset makes no oracle call. -/
private theorem recovery_queryCharge_zero {q : ℕ} (c : QuantumCounter)
    (hc : c = .forward ∨ c = .adjoint) (ws : List (Fin q)) (z : Reg q) :
    quantumCharge c (recoveryWord ws z) = 0 := by
  induction ws generalizing z with
  | nil => rfl
  | cons w ws ih =>
    cases hz : z w <;>
      simp only [recoveryWord, hz, Bool.false_eq_true, ite_true, ite_false,
        quantumCharge_append, ih, Nat.add_zero] <;>
      rcases hc with rfl | rfl <;> rfl

/-- Fine measurement, reset, and retry control do not use either oracle direction. -/
private theorem rejection_queryCharge_zero {q : ℕ} (c : QuantumCounter)
    (hc : c = .forward ∨ c = .adjoint) (cap : ℕ) (z : Reg q) :
    eventTotal (quantumEventCharge c) (rejectionEvents cap z) = 0 := by
  by_cases h : cap = 0
  · simp [rejectionEvents, rejectionRecovery, h, eventTotal, quantumEventCharge]
  · simp only [rejectionEvents, rejectionRecovery, h, ite_false, eventTotal_append,
      quantumEvents_charge, recovery_queryCharge_zero c hc]
    rfl

/-- Cache load, compare, scan and flag read do not change the queried word's directional bill. -/
private theorem dispatch_queryCharge {q : ℕ} (c : QuantumCounter) (bits : ℕ) (d : Dispatch q) :
    eventTotal (quantumEventCharge c) (dispatchEvents bits d) = quantumCharge c d.word := by
  simp only [dispatchEvents, eventTotal_append, quantumEvents_charge]
  have hFirst : eventTotal (quantumEventCharge c)
      ([.coin bits, .lookup, .install d.install, .compare d.check, .scan d.scan] :
        List (RunEvent q)) = 0 := rfl
  have hLast : eventTotal (quantumEventCharge c) [(.readFlag : RunEvent q)] = 0 := rfl
  simp only [hFirst, hLast, Nat.zero_add, Nat.add_zero]

/-- The actual directional query bill is the fair average of the expanded per-shot bills
times the total probability of reaching the capped visits. Warm and cold cache branches give
the same directional charges, and rejected branches pay no additional oracle call. -/
theorem expectedLCU_queryCharge {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]
    {q bits : ℕ} (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (hw : ∀ j, ∀ op ∈ words j, opcodeLegal op)
    (c : QuantumCounter) (hc : c = .forward ∨ c = .adjoint) (cap : ℕ)
    (resident : Residents bits) (hr : ConsistentResidents (fun j => amplifiedFrameBits (words j)) resident) :
    expectedTraceCharge layout flag U (decodeAmplifiedFrame q) (fun j => amplifiedFrameBits (words j))
        (quantumEventCharge c) cap resident =
      (∑ j, coinWeight bits * (quantumCharge c (words j) : ℝ)) *
        ∑ k ∈ Finset.range cap, (shotRejectMass layout flag U words) ^ k := by
  let avg := ∑ j, coinWeight bits * (quantumCharge c (words j) : ℝ)
  let f := shotRejectMass layout flag U words
  let frame := fun j => amplifiedFrameBits (words j)
  have hdecode (j : CoinRecord bits) :
      decodeAmplifiedFrame q (frame j) = some (words j) :=
    decodeAmplifiedFrame_roundtrip _ (hw j)
  change expectedTraceCharge layout flag U (decodeAmplifiedFrame q) frame
    (quantumEventCharge c) cap resident = avg * ∑ k ∈ Finset.range cap, f ^ k
  induction cap generalizing resident with
  | zero => simp [expectedTraceCharge_zero]
  | succ cap ih =>
    let reach := ∑ k ∈ Finset.range cap, f ^ k
    have hReach : (∑ k ∈ Finset.range (cap + 1), f ^ k) = 1 + f * reach := by
      unfold reach
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
      rw [Finset.sum_congr rfl (fun k _ => (pow_succ' f k).symm), add_comm]
    rw [hReach, expectedTraceCharge]
    calc
      _ = ∑ j, coinWeight bits *
          ((quantumCharge c (words j) : ℝ) +
            (∑ z, rejectedWeight flag (shotState layout U words j) z) * (avg * reach)) := by
        apply Finset.sum_congr rfl
        intro j _
        obtain ⟨d, hd, hword, hnext⟩ :=
          dispatch_consistent (decodeAmplifiedFrame q) frame words hdecode resident hr j
        rw [hd]
        dsimp only
        rw [dispatch_queryCharge, hword, ih _ hnext]
        simp only [rejection_queryCharge_zero c hc, Nat.cast_zero, zero_add,
          Finset.sum_mul, shotState, reach]
      _ = avg * (1 + f * reach) := by
        simp only [mul_add, Finset.sum_add_distrib, mul_one]
        change avg + _ = avg + avg * (f * reach)
        congr 1
        calc
          _ = (∑ j, coinWeight bits * ∑ z, rejectedWeight flag (shotState layout U words j) z) *
                (avg * reach) := by
            simp_rw [← mul_assoc]
            simp only [Finset.sum_mul]
          _ = avg * (f * reach) := by
            change f * (avg * reach) = _
            ring

/-- Once the actual finite-word success floor is certified, either directional expected bill
is at most sixteen times its fair one-shot bill, for every cap and consistent cache. -/
theorem expectedLCU_queryCharge_le {A I : Type*} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {q bits : ℕ}
    (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (hw : ∀ j, ∀ op ∈ words j, opcodeLegal op)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hp : (1 / 16 : ℝ) ≤ shotSuccessMass layout flag U words)
    (c : QuantumCounter) (hc : c = .forward ∨ c = .adjoint) (cap : ℕ)
    (resident : Residents bits) (hr : ConsistentResidents (fun j => amplifiedFrameBits (words j)) resident) :
    expectedTraceCharge layout flag U (decodeAmplifiedFrame q) (fun j => amplifiedFrameBits (words j))
        (quantumEventCharge c) cap resident ≤
      (∑ j, coinWeight bits * (quantumCharge c (words j) : ℝ)) * 16 := by
  rw [expectedLCU_queryCharge layout flag U words hw c hc cap resident hr]
  apply mul_le_mul_of_nonneg_left
  · simpa only [cappedRun_failure] using cappedRun_expected_visits_le layout flag U words hU hw hp cap
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (coinWeight_nonneg bits) (Nat.cast_nonneg _)

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm
