module

public import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetTwirl
public import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.NormalizedTargetTwirlRegression

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped BigOperators ComplexOrder ENNReal

/-- A complete two-dimensional Kraus instrument is twirled by one
shared two-bit phase label. The reference formula and Choi mask
both describe the same coarse success flag. -/
public theorem kraus_instrument_paid_phase_reduction
    {L : Type*} [Fintype L] (K : L → Operator 2) (keep : L → Bool)
    (hK : (∑ label, (K label)ᴴ * K label) = 1)
    (r : ℕ) (X : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ) :
    let I := (Instrument.ofKraus K hK).coarsen keep
    let S := (quarterPhaseInstrument I).branch true
    CompletelyPositive S ∧ TraceNonIncreasing S ∧
      (∀ j : Fin 4, ∀ k : ℕ,
        fairBitsCosted 2 ((bitVecEquiv 2).symm j, k) =
          if k = 2 then (1 / 4 : ℝ≥0∞) else 0) ∧
      (ChannelAmplification S r X =
        (1 / 4 : ℂ) • ∑ j : Fin 4,
          let V := TensorGate (1 : Operator r) (quarterPhase j)
          Vᴴ * ChannelAmplification (I.branch true) r (V * X * Vᴴ) * V) ∧
      (∀ u v a b : Fin 2,
        ChoiMatrix S (u, a) (v, b) =
          if u.val + b.val = v.val + a.val then ChoiMatrix (I.branch true) (u, a) (v, b) else 0) ∧
      (∀ Z : Operator 2, Matrix.trace (S Z) =
        Z 0 0 * Matrix.trace (I.branch true (matrixUnit 0 0)) +
          Z 1 1 * Matrix.trace (I.branch true (matrixUnit 1 1))) ∧
      (Matrix.trace (I.branch true (matrixUnit 0 0))).re ≤ 1 ∧
      (Matrix.trace (I.branch true (matrixUnit 1 1))).re ≤ 1 := by
  intro I S
  refine ⟨(quarterPhaseInstrument I).cp true, (quarterPhaseInstrument I).tni true,
    quarterPhase_coin_law, ?_, ?_, ?_, ?_⟩
  · change ChannelAmplification ((quarterPhaseInstrument I).branch true) r X = _
    simp only [quarterPhaseInstrument_reference, quarterPhaseBranch_reference]
  · intro u v a b
    change ChoiMatrix ((quarterPhaseInstrument I).branch true) (u, a) (v, b) = _
    rw [quarterPhaseInstrument_branch]
    exact quarterPhaseTwirl_choi_mask (I.branch true) u v a b
  · intro Z
    change Matrix.trace (((quarterPhaseInstrument I).branch true) Z) = _
    rw [quarterPhaseInstrument_branch]
    exact quarterPhaseTwirl_trace (I.branch true) Z
  · have hS := (quarterPhaseInstrument I).tni true
    rw [quarterPhaseInstrument_branch] at hS
    exact (quarterPhaseTwirl_tni_iff (I.branch true)).mp hS

/-- The actual coarse success branch retains the supplied raw mass window
and conditioned accuracy on the joint input. No conditioning is performed
at zero success mass. -/
public theorem physical_phase_twirl_uses_success_weights
    (I : Instrument Bool 2 2) (r : ℕ)
    (X ρ : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ) (hX : X.PosSemidef)
    (lo hi ε : ℝ)
    (hbudget : ∀ j : Fin 4,
      let V := TensorGate (1 : Operator r) (quarterPhase j)
      let C := Vᴴ * ChannelAmplification (I.branch true) r (V * X * Vᴴ) * V
      let p := (Matrix.trace C).re
      lo ≤ p ∧ p ≤ hi ∧ Matrix.traceNorm (C - (p : ℂ) • ρ) ≤ 2 * ε * p) :
    let B := ChannelAmplification ((quarterPhaseInstrument I).branch true) r X
    let p := (Matrix.trace B).re
    lo ≤ p ∧ p ≤ hi ∧
      (p = 0 → B = 0) ∧
      (0 < p → Matrix.traceNorm (normalizedPositiveBranch B - ρ) / 2 ≤ ε) := by
  have h : ∀ j : Fin 4,
      let C := ChannelAmplification (quarterPhaseBranch (I.branch true) j) r X
      let p := (Matrix.trace C).re
      lo ≤ p ∧ p ≤ hi ∧ Matrix.traceNorm (C - (p : ℂ) • ρ) ≤ 2 * ε * p := by
    intro j
    rw [quarterPhaseBranch_reference]
    exact hbudget j
  obtain ⟨_, hlo, hhi, _, hzero, heps⟩ :=
    quarterPhaseInstrument_joint_accuracy I true r X ρ hX lo hi ε h
  exact ⟨hlo, hhi, hzero, heps⟩

/-- Every constituent branch has the same zero ideal output on the
reference-extended input when the diagonal target has zero selected mass. -/
public theorem paid_phase_labels_preserve_zero_ideal_target
    (z : Fin 2 → ℂ) (r : ℕ) (X : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ)
    (hX : X.PosSemidef)
    (hzero : (Matrix.trace (ChannelAmplification (conjBranch (Matrix.diagonal z)) r X)).re = 0) :
    ∀ j : Fin 4, ChannelAmplification (quarterPhaseBranch (conjBranch (Matrix.diagonal z)) j) r X = 0 := by
  have hB := completelyPositive_conjBranch (Matrix.diagonal z) r X hX
  have him : (Matrix.trace (ChannelAmplification (conjBranch (Matrix.diagonal z)) r X)).im = 0 :=
    (RCLike.nonneg_iff.mp hB.trace_nonneg).2
  have hz := hB.trace_eq_zero_iff.mp (Complex.ext hzero him)
  intro j
  rw [quarterPhaseBranch_diagonal_target]
  exact hz

run_cmd
  for decl in [``kraus_instrument_paid_phase_reduction, ``physical_phase_twirl_uses_success_weights,
      ``paid_phase_labels_preserve_zero_ideal_target] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

end Qatlib.Tests.NormalizedTargetTwirlRegression
