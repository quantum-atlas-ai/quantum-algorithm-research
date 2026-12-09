module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.GuardedRichardson
public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.PaidScan
public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.PhaseWindow
public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.QueryProgress
import Mathlib.Tactic.NormNum

/-!
oq_verifies: explicit-qls-query-to-gate-gap

Strict consumers of the comparator and scan word, actual phase readout,
guarded numerical solver, and the counted quantum progress argument.
-/

@[expose] public section

open ExplicitQLS
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.ExplicitQLSExecution

/-- One late table record is moved ahead of both requests. Both original
targets are read back after undoing the comparator. -/
theorem routedDuplicateConsumer :
    let records : Fin 3 → PaidScan.Record := fun i => ⟨17, i.val == 2, i.val == 2⟩
    let cmp : List (Fin 3 × Fin 3) := [(0, 2)]
    PaidScan.routedRead records cmp (fun _ => false) 0 = true ∧
      PaidScan.routedRead records cmp (fun _ => false) 1 = true ∧
      PaidScan.routedRead records cmp (fun _ => false) 2 = false := by
  decide

/-- The actual QPE state supplies a probability for the very event whose
saturated folded count gives a one-sided decoding error. -/
theorem phaseExecutionConsumer {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : ℕ) (hM : 2 ≤ M) (U : Matrix I I ℂ) (v : J → QState I) (c : J → ℂ)
    (φ : J → ℝ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi / 2)
    (hφ : ∀ j, φ j = θ / Real.pi ∨ φ j = -(θ / Real.pi))
    (hc : ∑ j, ‖c j‖ ^ 2 = 1)
    (hv : ∀ j k, Inner (v j) (v k) = if j = k then 1 else 0)
    (heig : ∀ j, ApplyGate U (v j) = Complex.exp (2 * Real.pi * Complex.I * φ j) • v j) :
    let good : Fin M → Prop := fun y => |foldedAngle y - θ| ≤ Real.pi / M
    (8 / Real.pi ^ 2 ≤
      ∑ y ∈ Finset.univ.filter good, MarginalProbLeft (qpeOutput M U (∑ j, c j • v j)) {y}) ∧
    (∀ y, good y → 0 ≤ Real.sin θ ^ 2 - Real.sin (lowerAngle y) ^ 2 ∧
      Real.sin θ ^ 2 - Real.sin (lowerAngle y) ^ 2 ≤ 4 * Real.pi *
        Real.sqrt (Real.sin θ ^ 2) / M) :=
  ⟨PhaseWindow.decoder_actual_mass M hM U v c φ θ hθ0 hθπ hφ hc hv heig,
    fun y hy => good_phase_probability y hθ0 hθπ hy⟩

/-- The two-multiplication solver actually returns a value on the good history
and that returned value meets the relative output contract. -/
theorem guardedSolverConsumer {E : Type*} [NormedAddCommGroup E]
    (act adj : E →+ E) (rhs rhsApprox target : E) (hsolution : act target = rhs)
    (hact : ∀ v, ‖act v‖ ≤ ‖v‖) (hadj : ∀ v, ‖adj v‖ ≤ ‖v‖)
    (applyA applyAdj : ℕ → E → E) (rounds : ℕ) {c ε η R : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hη0 : 0 ≤ η)
    (hη : η ≤ ε * c ^ 2 / 16) (hrhs : ‖rhs‖ = 1) (hround : ‖rhsApprox - rhs‖ ≤ η)
    (hR : 1 + 2 * ‖target‖ + 3 * η / c ^ 2 + 2 * η ≤ R)
    (hcontract : ∀ v, ‖v - adj (act v)‖ ≤ (1 - c ^ 2) * ‖v‖)
    (htarget : ‖target‖ ≤ 1 / c) (hrounds : (1 - c ^ 2) ^ rounds / c ≤ ε / 4)
    (hA : ∀ k < rounds,
      let x := richardsonIterate rhsApprox applyA applyAdj k
      ‖applyA k x - act x‖ ≤ η)
    (hAdj : ∀ k < rounds,
      let r := rhsApprox - applyA k (richardsonIterate rhsApprox applyA applyAdj k)
      ‖applyAdj k r - adj r‖ ≤ η) :
    ∃ output, GuardedRichardson.guardedRun R rhsApprox applyA applyAdj rounds = some output ∧
      ‖output - target‖ ≤ ε * ‖target‖ := by
  have hc2 : c ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hc.le hc1 2
  exact ⟨_, GuardedRichardson.guardedRun_on_good_history act adj rhs rhsApprox target hsolution
    hact hadj applyA applyAdj rounds (pow_pos hc 2) hc2 hη0 hrhs hround hR hcontract hA hAdj,
    richardson_relative_error act adj rhs rhsApprox target hsolution hact hadj applyA applyAdj rounds
      hc hc1 hη0 hη hrhs hround hcontract htarget hrounds hA hAdj⟩

open Qatlib.Foundations.QueryWordCore.Circuit

/-- The actual final quantum output is measured using edge-specific opposite
labels, and its error bound charges the circuit's explicit phase queries. -/
theorem measuredQueryConsumer {X H : Type} [Fintype X] [Nonempty X] [Fintype H] [DecidableEq H]
    (edge : X → X → Bool) (input : X → H → Bool) (he : ∀ x y, edge x y = edge y x)
    (rows high gap : ℕ) (hg : 0 < gap) (hhigh : gap ≤ high)
    (hreg : ∀ x, (Finset.univ.filter (fun y => edge x y)).card = rows * Nat.choose high gap)
    (hD : ∀ i x, (Finset.univ.filter (QueryProgress.mask edge input i x)).card ≤
      Nat.choose (high - 1) (gap - 1))
    (C : Circuit H) (hC : IsUnitaryCircuit C) (start : QState H) (hs : Normalized start)
    (test : X × X → H → Prop) (hp : 0 < (QueryProgress.directedEdges edge).card)
    (e : ℝ) (he' : e ≤ 3 / 8)
    (hx : (∑ q ∈ QueryProgress.directedEdges edge,
      QueryProgress.outcomeMass (Run (QueryProgress.oracle input q.1) C start) (test q)) /
        (QueryProgress.directedEdges edge).card = e)
    (hy : (∑ q ∈ QueryProgress.directedEdges edge,
      QueryProgress.outcomeMass (Run (QueryProgress.oracle input q.2) C start) (fun i => ¬test q i)) /
        (QueryProgress.directedEdges edge).card = e) :
    rows * high ≤ 64 * QueryCount C * gap := by
  have hnorm (x : X) : Normalized (Run (QueryProgress.oracle input x) C start) :=
    hC.normalized_run (QueryProgress.oracle_unitary input x) hs
  have hW : QueryProgress.progress edge (fun _ => start) = (QueryProgress.directedEdges edge).card := by
    rw [QueryProgress.progress_eq_edgeSum]
    simp [(normalized_iff_inner_self start).mp hs]
  apply QueryProgress.fixedWeight_circuit_budget edge input he rows high gap hg hhigh hreg hD C hC start hs
  rw [hW]
  exact QueryProgress.final_progress_of_measured_errors edge test _ hnorm hp e he' hx hy

#print axioms PaidScan.Record
#print axioms PaidScan.State
#print axioms PaidScan.Op
#print axioms PaidScan.carryValue
#print axioms PaidScan.step
#print axioms PaidScan.carryValue_update
#print axioms PaidScan.step_involutive
#print axioms PaidScan.run
#print axioms PaidScan.run_append
#print axioms PaidScan.run_reverse
#print axioms PaidScan.run_scratch
#print axioms PaidScan.run_reads_scratch
#print axioms PaidScan.word
#print axioms PaidScan.word_cleans_scratch
#print axioms PaidScan.word_length
#print axioms PaidScan.prefixBit
#print axioms PaidScan.run_carries_prefix
#print axioms PaidScan.run_carries_target
#print axioms PaidScan.run_reads_target
#print axioms PaidScan.word_reads_and_cleans
#print axioms PaidScan.keyOrder
#print axioms PaidScan.replayCmp
#print axioms PaidScan.sortRecord
#print axioms PaidScan.sortRecord_log
#print axioms PaidScan.replayCmp_twice
#print axioms PaidScan.replayCmp_reverse
#print axioms PaidScan.routedRead
#print axioms PaidScan.routedRead_eq
#print axioms PaidScan.routedRead_instruction_count
#print axioms PhaseWindow.good
#print axioms PhaseWindow.fold_good_unit
#print axioms PhaseWindow.foldedAngle_eq_fold
#print axioms PhaseWindow.phaseDistance_imp_good
#print axioms PhaseWindow.decoder_kernel_mass
#print axioms PhaseWindow.decoder_actual_mass
#print axioms GuardedRichardson.guardedStep
#print axioms GuardedRichardson.guardedRun
#print axioms GuardedRichardson.guardedRun_on_good_history
#print axioms QueryProgress.oracle
#print axioms QueryProgress.oracle_unitary
#print axioms QueryProgress.oracle_apply
#print axioms QueryProgress.progress
#print axioms QueryProgress.mask
#print axioms QueryProgress.phase_term_bound
#print axioms QueryProgress.progress_query
#print axioms QueryProgress.progress_run
#print axioms QueryProgress.outcomeMass
#print axioms QueryProgress.outcomeMass_not
#print axioms QueryProgress.readout_overlap
#print axioms QueryProgress.progress_initial
#print axioms QueryProgress.fixedWeight_circuit_budget
#print axioms QueryProgress.directedEdges
#print axioms QueryProgress.progress_eq_edgeSum
#print axioms QueryProgress.outcomeMass_mem
#print axioms QueryProgress.final_progress_of_measured_errors

#print axioms richardsonPath_error
#print axioms routedDuplicateConsumer
#print axioms phaseExecutionConsumer
#print axioms guardedSolverConsumer
#print axioms measuredQueryConsumer

end QuantumAlgorithmResearchTests.ExplicitQLSExecution
