module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerControlled
public import Mathlib.Basic.ENNReal.Real

/-! # The actual worst-case expected charge of a preparation controller -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

open Matrix Filter
open scoped Classical ComplexOrder Matrix.Norms.L2Operator ENNReal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol

/-- A finite prefix pays a nonnegative unconditional cost. -/
private theorem g14PrefixQuery_nonneg {D R : ℕ} (O : Bool → QuantumChannel D D)
    (S : ℝ → Fin R) (P : Program D R) (ρ : Operator D) (hρ : ρ.PosSemidef) :
    0 ≤ prepProtocolQueries O S P ρ := by
  apply Finset.sum_nonneg
  intro p _
  exact mul_nonneg
    (RCLike.nonneg_iff.mp (((pathMap_cp O S P p).positive hρ).trace_nonneg)).1
    (Nat.cast_nonneg _)

/-- The head query charges all incoming mass, then runs its actual continuation. -/
private theorem g14PrefixQuery_query {D R : ℕ} (O : Bool → QuantumChannel D D)
    (S : ℝ → Fin R) (mode : Bool) (P : Program D R) (ρ : Operator D) :
    prepProtocolQueries O S (.query mode P) ρ =
      prepProtocolQueries O S P ((O mode).map ρ) + (Matrix.trace ρ).re := by
  unfold prepProtocolQueries prepProtocolScore
  change (∑ p : Path P, (Matrix.trace (pathMap O S P p ((O mode).map ρ))).re *
      (((pathCharge P p).1 + 1 : ℕ) : ℝ)) = _
  simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Finset.sum_add_distrib, path_mass_total]
  rw [(O mode).tracePreserving]

/-- Prefix expectation is monotone in elapsed instructions, including adaptive rejection
and branches that make no query. -/
theorem g14MachinePrefixQueries_step {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc t : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) (hρ : ρ.PosSemidef) :
    machinePrefixQueries code pc t O S ρ ≤ machinePrefixQueries code pc (t+1) O S ρ := by
  induction t generalizing pc ρ with
  | zero =>
    have hz : machinePrefixQueries code pc 0 O S ρ = 0 := by
      simp [machinePrefixQueries, machinePrefix, prepProtocolQueries, prepProtocolScore, pathCharge]
    rw [hz]
    exact g14PrefixQuery_nonneg O S _ ρ hρ
  | succ t ih =>
    unfold machinePrefixQueries
    simp only [machinePrefix]
    cases code pc with
    | halt b => rfl
    | query mode next =>
      change prepProtocolQueries O S (.query mode (machinePrefix code t next).1) ρ ≤
        prepProtocolQueries O S (.query mode (machinePrefix code (t+1) next).1) ρ
      rw [g14PrefixQuery_query, g14PrefixQuery_query]
      exact add_le_add (ih next ((O mode).map ρ) ((O mode).completelyPositive.positive hρ)) le_rfl
    | @measure s I next =>
      change (∑ p : (o : Fin s) × Path (machinePrefix code t (next o)).1,
        (Matrix.trace (pathMap O S _ p.2 (I.branch p.1 ρ))).re *
          (pathCharge _ p.2).1) ≤
        (∑ p : (o : Fin s) × Path (machinePrefix code (t+1) (next o)).1,
          (Matrix.trace (pathMap O S _ p.2 (I.branch p.1 ρ))).re *
            (pathCharge _ p.2).1)
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      exact Finset.sum_le_sum (fun i _ => ih (next i) (I.branch i ρ) ((I.cp i).positive hρ))
    | support angle next =>
      let I := selector (D := D) (S angle)
      change (∑ p : (o : Fin R) × Path (machinePrefix code t (next o)).1,
        (Matrix.trace (pathMap O S _ p.2 (I.branch p.1 ρ))).re *
          (pathCharge _ p.2).1) ≤
        (∑ p : (o : Fin R) × Path (machinePrefix code (t+1) (next o)).1,
          (Matrix.trace (pathMap O S _ p.2 (I.branch p.1 ρ))).re *
            (pathCharge _ p.2).1)
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      exact Finset.sum_le_sum (fun i _ => ih (next i) (I.branch i ρ) ((I.cp i).positive hρ))

/-- The total expected count is the monotone limit of the charges actually made before
each finite stopping horizon. Infinite expected cost is allowed. -/
noncomputable def g14MachineExpectedQueries {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) : ℝ≥0∞ :=
  ⨆ t, ENNReal.ofReal (machinePrefixQueries code pc t O S ρ)

/-- Prefix limits evaluate to the full unconditional expected charge. -/
theorem g14MachineExpectedQueries_tendsto {D R : ℕ}
    (code : ℕ → PrepMachineStep D R) (pc : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) (hρ : ρ.PosSemidef) :
    Tendsto (fun t => ENNReal.ofReal (machinePrefixQueries code pc t O S ρ)) atTop
      (nhds (g14MachineExpectedQueries code pc O S ρ)) :=
  tendsto_atTop_iSup (ENNReal.ofReal_mono.comp (monotone_nat_of_le_succ fun t =>
    g14MachinePrefixQueries_step code pc t O S ρ hρ))

/-- The worst-case query cost ranges over all full legal oracle completions. -/
noncomputable def g14MachineWorstQueries {n d R : ℕ}
    (lift : Operator n → Operator d)
    (hLift : ∀ U : Operator n, U ∈ Matrix.unitaryGroup (Fin n) ℂ →
      lift U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (S : ℝ → Fin R) (code : ℕ → PrepMachineStep d R) (pc : ℕ) (ρ : Operator d) : ℝ≥0∞ :=
  ⨆ U : Matrix.unitaryGroup (Fin n) ℂ,
    g14MachineExpectedQueries code pc (prepQueryChannel (lift U.1) (hLift U.1 U.2)) S ρ

/-- The physical operator condition number directly lower-bounds the actual worst-case
expectation. The conclusion also covers machines with infinite expectation. -/
theorem g14MachineWorstQueries_lower {n a d R : ℕ} [Nontrivial (Fin n)]
    (K : Operator n) (hK : IsUnit K) (source : Fin n)
    (layout : Fin n × Fin a ≃ Fin d) (lift : Operator n → Operator d)
    (hLift : ∀ U : Operator n, U ∈ Matrix.unitaryGroup (Fin n) ℂ →
      lift U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hdist : ∀ U V : Operator n, ‖lift U - lift V‖ ≤ ‖U - V‖)
    (S : ℝ → Fin R) (code : ℕ → PrepMachineStep d R) (pc : ℕ) (ρ : Operator d)
    (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    {p0 ε : ℝ} (hp0 : 0 < p0) (hε : ε < 1)
    (hcorrect : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ),
      G14AcceptedCorrect
        (g14MachineAcceptedData layout code pc (prepQueryChannel (lift U) (hLift U hU)) S ρ)
        (g14TargetDensity K U source) p0 ε) :
    ENNReal.ofReal ((p0 * (1-ε)) ^ 2 * g14Condition K / 8) ≤
      g14MachineWorstQueries lift hLift S code pc ρ := by
  let cost := g14MachineWorstQueries lift hLift S code pc ρ
  change _ ≤ cost
  by_cases hcost : cost = ⊤
  · exact hcost ▸ le_top
  apply (ENNReal.ofReal_le_iff_le_toReal hcost).mpr
  apply g14PhysicalMachineExpectedLower_lift K hK source layout lift hLift hdist S code pc ρ
    hρ htrace hp0 hε hcorrect
  intro U hU t
  apply (ENNReal.ofReal_le_iff_le_toReal hcost).mp
  let W : Matrix.unitaryGroup (Fin n) ℂ := ⟨U, hU⟩
  exact (le_iSup (fun k => ENNReal.ofReal
    (machinePrefixQueries code pc k (prepQueryChannel (lift U) (hLift U hU)) S ρ)) t).trans
    (le_iSup (fun A : Matrix.unitaryGroup (Fin n) ℂ =>
      g14MachineExpectedQueries code pc (prepQueryChannel (lift A.1) (hLift A.1 A.2)) S ρ) W)

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower
