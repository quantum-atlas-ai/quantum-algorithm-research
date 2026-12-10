module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerProtocol
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Actual finite-step prefixes of a possibly unbounded prepare-query machine -/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

open Matrix Filter
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open Qatlib.Foundations.PureStateMath

/-- One classical instruction of a countable-control machine with finite quantum workspace.
A query is either ordinary forward or ordinary adjoint, chosen by the current control node. -/
inductive PrepMachineStep (D R : ℕ) : Type where
  | halt (accept : Bool)
  | query (adjoint : Bool) (next : ℕ)
  | measure {s : ℕ} (I : Instrument (Fin s) D D) (next : Fin s → ℕ)
  | support (angle : ℝ) (next : Fin R → ℕ)

/-- A finite experiment and its terminal Boolean statistic on the actual paths. -/
abbrev MachineObservation (D R : ℕ) := (P : Program D R) × (Path P → Bool)

/-- Prepend one physical instruction to the admissible finite continuations. -/
def observeStep {D R : ℕ} (continuation : ℕ → MachineObservation D R) :
    PrepMachineStep D R → MachineObservation D R
  | .halt b => ⟨.halt, fun _ => b⟩
  | .query adjoint next =>
    let rest := continuation next
    ⟨.query adjoint rest.1, rest.2⟩
  | .measure I next =>
    let rest := fun b => continuation (next b)
    ⟨.measure I (fun b => (rest b).1), fun p => (rest p.1).2 p.2⟩
  | .support angle next =>
    let rest := fun b => continuation (next b)
    ⟨.support angle (fun b => (rest b).1), fun p => (rest p.1).2 p.2⟩

/-- Unfold the same controller for the given number of finite machine steps. An unfinished
branch is stopped with a negative result, while actual halt results are preserved. -/
def machinePrefix {D R : ℕ} (code : ℕ → PrepMachineStep D R) :
    ℕ → ℕ → MachineObservation D R
  | 0, _ => ⟨.halt, fun _ => false⟩
  | t + 1, pc => observeStep (machinePrefix code t) (code pc)

/-- The actual unconditional accepting mass of a finite machine observation. -/
noncomputable def observationScore {D R : ℕ} (O : Bool → QuantumChannel D D)
    (S : ℝ → Fin R) (seen : MachineObservation D R) (ρ : Operator D) : ℝ :=
  prepProtocolScore O S seen.1 ρ (fun p => if seen.2 p then 1 else 0)

/-- The accepted mass at a physical finite-step cutoff, using the same oracle at each step. -/
noncomputable def machinePrefixScore {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc t : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) : ℝ :=
  observationScore O S (machinePrefix code t pc) ρ

/-- All queries before stopping contribute to the expectation, including on unfinished
branches. The finite-step bound is independent of the separate query cap. -/
noncomputable def machinePrefixQueries {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc t : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) : ℝ :=
  prepProtocolQueries O S (machinePrefix code t pc).1 ρ

/-- Every finite-step acceptance is nonnegative and bounded by the unconditioned input mass. -/
theorem machinePrefixScore_bounds {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc t : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) (hρ : ρ.PosSemidef) :
    0 ≤ machinePrefixScore code pc t O S ρ ∧
      machinePrefixScore code pc t O S ρ ≤ (Matrix.trace ρ).re := by
  classical
  let seen := machinePrefix code t pc
  have hp (p : Path seen.1) : 0 ≤ (Matrix.trace (pathMap O S seen.1 p ρ)).re :=
    (RCLike.nonneg_iff.mp (((pathMap_cp O S seen.1 p).positive hρ).trace_nonneg)).1
  constructor
  · exact Finset.sum_nonneg (fun p _ => mul_nonneg (hp p)
      (show (0 : ℝ) ≤ (if seen.2 p then 1 else 0) by split <;> simp))
  · calc
      _ ≤ ∑ p : Path seen.1, (Matrix.trace (pathMap O S seen.1 p ρ)).re :=
        Finset.sum_le_sum (fun p _ => by
          change (Matrix.trace (pathMap O S seen.1 p ρ)).re *
            (if seen.2 p then 1 else 0) ≤ _
          split <;> simp [hp p])
      _ = _ := path_mass_total O S seen.1 ρ

/-- Extending the horizon can add newly accepted histories and preserves all earlier ones. -/
theorem machinePrefixScore_step {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc t : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) (hρ : ρ.PosSemidef) :
    machinePrefixScore code pc t O S ρ ≤ machinePrefixScore code pc (t + 1) O S ρ := by
  classical
  induction t generalizing pc ρ with
  | zero =>
    have hzero : machinePrefixScore code pc 0 O S ρ = 0 := by
      simp [machinePrefixScore, observationScore, machinePrefix, prepProtocolScore]
    rw [hzero]
    exact (machinePrefixScore_bounds code pc 1 O S ρ hρ).1
  | succ t ih =>
    change observationScore O S (observeStep (machinePrefix code t) (code pc)) ρ ≤
      observationScore O S (observeStep (machinePrefix code (t + 1)) (code pc)) ρ
    cases code pc with
    | halt accept => exact le_rfl
    | query dir next =>
      exact ih next ((O dir).map ρ) ((O dir).completelyPositive.positive hρ)
    | @measure s I next =>
      change
        (∑ p : (i : Fin s) × Path (machinePrefix code t (next i)).1,
          (Matrix.trace (pathMap O S _ p.2 (I.branch p.1 ρ))).re *
            (if (machinePrefix code t (next p.1)).2 p.2 then 1 else 0)) ≤
        ∑ p : (i : Fin s) × Path (machinePrefix code (t + 1) (next i)).1,
          (Matrix.trace (pathMap O S _ p.2 (I.branch p.1 ρ))).re *
            (if (machinePrefix code (t + 1) (next p.1)).2 p.2 then 1 else 0)
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      exact Finset.sum_le_sum (fun i _ => ih (next i) (I.branch i ρ) ((I.cp i).positive hρ))
    | support angle next =>
      let I := selector (D := D) (S angle)
      change
        (∑ p : (i : Fin R) × Path (machinePrefix code t (next i)).1,
          (Matrix.trace (pathMap O S _ p.2 (I.branch p.1 ρ))).re *
            (if (machinePrefix code t (next p.1)).2 p.2 then 1 else 0)) ≤
        ∑ p : (i : Fin R) × Path (machinePrefix code (t + 1) (next i)).1,
          (Matrix.trace (pathMap O S _ p.2 (I.branch p.1 ρ))).re *
            (if (machinePrefix code (t + 1) (next p.1)).2 p.2 then 1 else 0)
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      exact Finset.sum_le_sum (fun i _ => ih (next i) (I.branch i ρ) ((I.cp i).positive hρ))

/-- The machine's terminal acceptance is the mass of all finite accepting histories. -/
noncomputable def machineAccepted {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) : ℝ :=
  ⨆ t, machinePrefixScore code pc t O S ρ

/-- Bounded monotone convergence constructs the acceptance limit from the actual machine,
including controllers with no uniform bound on the number of non-query steps. -/
theorem machineAccepted_tendsto {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) (hρ : ρ.PosSemidef) :
    Tendsto (fun t => machinePrefixScore code pc t O S ρ) atTop
      (nhds (machineAccepted code pc O S ρ)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun t => machinePrefixScore_step code pc t O S ρ hρ))
    ⟨(Matrix.trace ρ).re, fun _ ⟨t, ht⟩ =>
      ht ▸ (machinePrefixScore_bounds code pc t O S ρ hρ).2⟩

/-- The genuine query-cutoff inequality passes through limits of actual finite-step
prefixes. No query cap or hybrid inequality is assumed for the unbounded controller. -/
theorem prepMachinePrefixLimit {D R : ℕ} (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (code : ℕ → PrepMachineStep D R) (pc : ℕ) (S : ℝ → Fin R) (ρ : Operator D)
    (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1) {trueU trueV QU QV : ℝ}
    (hu : Tendsto (fun t => machinePrefixScore code pc t (prepQueryChannel U hU) S ρ)
      atTop (nhds trueU))
    (hv : Tendsto (fun t => machinePrefixScore code pc t (prepQueryChannel V hV) S ρ)
      atTop (nhds trueV))
    (hqu : ∀ t, machinePrefixQueries code pc t (prepQueryChannel U hU) S ρ ≤ QU)
    (hqv : ∀ t, machinePrefixQueries code pc t (prepQueryChannel V hV) S ρ ≤ QV)
    (cap : ℕ) :
    trueU - trueV ≤ ‖U - V‖ * (cap : ℝ) + (QU + QV) / ((cap : ℝ) + 1) := by
  apply le_of_tendsto (hu.sub hv) (Eventually.of_forall ?_)
  intro t
  let P := (machinePrefix code t pc).1
  let g : Path P → ℝ := fun p => if (machinePrefix code t pc).2 p then 1 else 0
  have hg (p : Path P) : 0 ≤ g p ∧ g p ≤ 1 := by
    dsimp only [g]
    split <;> simp
  let slots := Finset.univ.sup (fun p : Path P => (pathCharge P p).2)
  have hs (p : Path P) : (pathCharge P p).2 ≤ slots :=
    Finset.le_sup (f := fun a : Path P => (pathCharge P a).2) (Finset.mem_univ p)
  have hcut := prepProtocolPrefix U V hU hV S P ρ hρ htrace g hg cap slots hs
  dsimp only at hcut
  have hsum :
      prepProtocolQueries (prepQueryChannel U hU) S P ρ +
        prepProtocolQueries (prepQueryChannel V hV) S P ρ ≤ QU + QV :=
    add_le_add (hqu t) (hqv t)
  exact hcut.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right hsum (show (0 : ℝ) ≤ (cap : ℝ) + 1 by positivity)))

/-- Limiting terminal results with a positive gap force a condition-number expected-query
bound whenever the original machine's finite-prefix expectations are bounded by Q. -/
theorem prepMachineExpectedLower {D R : ℕ} (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (code : ℕ → PrepMachineStep D R) (pc : ℕ) (S : ℝ → Fin R) (ρ : Operator D)
    (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1) {χ gap trueU trueV Q : ℝ}
    (hχ : 0 < χ) (hgap : 0 < gap) (hd : ‖U - V‖ ≤ 2 / χ) (hg : gap ≤ trueU - trueV)
    (hu : Tendsto (fun t => machinePrefixScore code pc t (prepQueryChannel U hU) S ρ)
      atTop (nhds trueU))
    (hv : Tendsto (fun t => machinePrefixScore code pc t (prepQueryChannel V hV) S ρ)
      atTop (nhds trueV))
    (hqu : ∀ t, machinePrefixQueries code pc t (prepQueryChannel U hU) S ρ ≤ Q)
    (hqv : ∀ t, machinePrefixQueries code pc t (prepQueryChannel V hV) S ρ ≤ Q) :
    gap ^ 2 * χ / 16 ≤ Q := by
  apply g14OracleLower hχ hgap
  intro cap
  have hcut := prepMachinePrefixLimit U V hU hV code pc S ρ hρ htrace hu hv hqu hqv cap
  rw [← two_mul Q] at hcut
  exact hg.trans (hcut.trans
    (add_le_add (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg cap)) le_rfl))

/-- A gap in the actual terminal accepting-history masses forces the same expected-query
lower bound for the countable-control machine, with no supplied convergence certificate. -/
theorem prepMachineAcceptedExpectedLower {D R : ℕ} (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (code : ℕ → PrepMachineStep D R) (pc : ℕ) (S : ℝ → Fin R) (ρ : Operator D)
    (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1) {χ gap Q : ℝ}
    (hχ : 0 < χ) (hgap : 0 < gap) (hd : ‖U - V‖ ≤ 2 / χ)
    (hg : gap ≤ machineAccepted code pc (prepQueryChannel U hU) S ρ -
      machineAccepted code pc (prepQueryChannel V hV) S ρ)
    (hqu : ∀ t, machinePrefixQueries code pc t (prepQueryChannel U hU) S ρ ≤ Q)
    (hqv : ∀ t, machinePrefixQueries code pc t (prepQueryChannel V hV) S ρ ≤ Q) :
    gap ^ 2 * χ / 16 ≤ Q :=
  prepMachineExpectedLower U V hU hV code pc S ρ hρ htrace hχ hgap hd hg
    (machineAccepted_tendsto code pc _ S ρ hρ) (machineAccepted_tendsto code pc _ S ρ hρ) hqu hqv

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower
