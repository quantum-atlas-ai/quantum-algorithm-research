import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryModel
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-! # Actual receipts for finite first-success retries

Every attempted trial, including a failed trial, contributes its receipt to
the retained ledger. The outer cost counts attempts. No independence between
a trial's outcome and its receipt is required.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling


open scoped ENNReal

private theorem retry_tick_receipts {O : Type}
    (trial : PMF (Option O × RationalResourceLedger))
    (C : RationalResourceLedger) (B : ℕ) (P : O → Prop)
    (htrial : ∀ x ∈ trial.support,
      x.2 0 = B ∧ (∀ i, x.2 i ≤ C i) ∧ (∀ o, x.1 = some o → P o))
    (cfg : (O × RationalResourceLedger) ⊕ RationalResourceLedger)
    (hcfg : ∀ o ledger, cfg = Sum.inl (o, ledger) → P o)
    (x : ((O × RationalResourceLedger) ⊕ RationalResourceLedger) × ℕ)
    (hx : x ∈ (tick (rationalRetryNext trial) cfg).support) :
    rationalRetryRunLedger x.1 0 = rationalRetryRunLedger cfg 0 + x.2 * B ∧
    (∀ i, rationalRetryRunLedger x.1 i ≤ rationalRetryRunLedger cfg i + x.2 * C i) ∧
    (∀ o ledger, x.1 = Sum.inl (o, ledger) → P o) := by
  cases cfg with
  | inl out =>
    have he : x = (Sum.inl out, 0) := (PMF.mem_support_pure_iff _ _).mp hx
    subst x
    refine ⟨?_, ?_, hcfg⟩
    · simp
    · intro i; simp
  | inr ledger =>
    change x ∈ ((rationalRetryNext trial ledger).map (fun c => (c, 1))).support at hx
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    change c ∈ (trial.map (fun y => match y.1 with
      | none => Sum.inr (fun i => ledger i + y.2 i)
      | some o => Sum.inl (o, fun i => ledger i + y.2 i))).support at hc
    obtain ⟨⟨out, receipt⟩, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
    obtain ⟨hbits, hbound, hgood⟩ := htrial (out, receipt) hy
    cases out with
    | none =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [rationalRetryRunLedger] using congrArg (fun n => ledger 0 + n) hbits
      · intro i
        simpa [rationalRetryRunLedger] using Nat.add_le_add_left (hbound i) (ledger i)
      · intro o ledger' he; cases he
    | some o =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [rationalRetryRunLedger] using congrArg (fun n => ledger 0 + n) hbits
      · intro i
        simpa [rationalRetryRunLedger] using Nat.add_le_add_left (hbound i) (ledger i)
      · intro o' ledger' he
        have ho : o = o' := (Prod.mk.inj (Sum.inl.inj he)).1
        subst o'
        exact hgood o rfl

private theorem retry_run_receipts {O : Type}
    (trial : PMF (Option O × RationalResourceLedger))
    (C : RationalResourceLedger) (B : ℕ) (P : O → Prop)
    (htrial : ∀ x ∈ trial.support,
      x.2 0 = B ∧ (∀ i, x.2 i ≤ C i) ∧ (∀ o, x.1 = some o → P o))
    (fuel : ℕ) (cfg : (O × RationalResourceLedger) ⊕ RationalResourceLedger)
    (hcfg : ∀ o ledger, cfg = Sum.inl (o, ledger) → P o) :
    ∀ x ∈ (runFor (rationalRetryNext trial) fuel cfg).support,
      rationalRetryRunLedger x.1 0 = rationalRetryRunLedger cfg 0 + x.2 * B ∧
      (∀ i, rationalRetryRunLedger x.1 i ≤ rationalRetryRunLedger cfg i + x.2 * C i) ∧
      (∀ o ledger, x.1 = Sum.inl (o, ledger) → P o) := by
  induction fuel generalizing cfg with
  | zero =>
    intro x hx
    have he : x = (cfg, 0) := (PMF.mem_support_pure_iff _ _).mp hx
    subst x
    refine ⟨?_, ?_, hcfg⟩
    · simp
    · intro i; simp
  | succ fuel ih =>
    intro x hx
    change x ∈ (PMF.bind (tick (rationalRetryNext trial) cfg)
      (fun y => Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge y.2 (runFor (rationalRetryNext trial) fuel y.1))).support at hx
    obtain ⟨y, hy, hcont⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hcont
    obtain ⟨hbits₁, hbound₁, hgood₁⟩ :=
      retry_tick_receipts trial C B P htrial cfg hcfg y hy
    obtain ⟨hbits₂, hbound₂, hgood₂⟩ := ih y.1 hgood₁ z hz
    refine ⟨?_, ?_, hgood₂⟩
    · dsimp only
      rw [hbits₂, hbits₁, Nat.add_mul, Nat.add_assoc]
    · intro i
      change rationalRetryRunLedger z.1 i ≤ rationalRetryRunLedger cfg i + (y.2 + z.2) * C i
      calc
        rationalRetryRunLedger z.1 i ≤ rationalRetryRunLedger y.1 i + z.2 * C i := hbound₂ i
        _ ≤ (rationalRetryRunLedger cfg i + y.2 * C i) + z.2 * C i :=
          Nat.add_le_add_right (hbound₁ i) _
        _ = rationalRetryRunLedger cfg i + (y.2 + z.2) * C i := by
          rw [Nat.add_mul, Nat.add_assoc]

/-- G35: finite retries retain all receipts and only return certified outputs.
The bit coordinate is exactly the realized attempt count times the per-trial
bit count, while the other resources obey pathwise bounds. -/
theorem rational_retry_execution_receipts (O : Type)
    (trial : PMF (Option O × RationalResourceLedger))
    (C : RationalResourceLedger) (B : ℕ) (P : O → Prop) (q : ℝ≥0∞) (fuel : ℕ)
    (hq : q ≤ 1) (hfail : Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event trial (fun x => x.1 = none) ≤ q)
    (htrial : ∀ x ∈ trial.support,
      x.2 0 = B ∧ (∀ i, x.2 i ≤ C i) ∧ (∀ o, x.1 = some o → P o)) :
    let law := rationalRetryRun trial fuel
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event law (fun x => ∃ ledger, x.1 = Sum.inr ledger) ≤ q ^ fuel ∧
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost law ≤ ∑ k ∈ Finset.range fuel, q ^ k ∧
    (∀ x ∈ law.support,
      x.2 ≤ fuel ∧ rationalRetryRunLedger x.1 0 = x.2 * B ∧
      (∀ i, rationalRetryRunLedger x.1 i ≤ x.2 * C i) ∧
      (∀ o ledger, x.1 = Sum.inl (o, ledger) → P o)) := by
  have hstep : ∀ ledger, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (rationalRetryNext trial ledger)
      (fun cfg => ∃ ledger', cfg = Sum.inr ledger') ≤ q := by
    intro ledger
    unfold rationalRetryNext
    rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map]
    convert hfail using 1
    apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_congr
    rintro ⟨out, receipt⟩
    cases out <;> simp
  obtain ⟨hsurvive, hmean⟩ :=
    finite_survival_geometric_bound (rationalRetryNext trial) (fun _ => 0) q fuel hq hstep
  refine ⟨hsurvive, hmean, ?_⟩
  intro x hx
  have hbounded := runFor_bounded (rationalRetryNext trial) fuel (Sum.inr (fun _ => 0)) x hx
  have hzero : ∀ (o : O) ledger,
      (Sum.inr (fun _ => 0) : (O × RationalResourceLedger) ⊕ RationalResourceLedger) =
        Sum.inl (o, ledger) → P o := by
    intro o ledger he; cases he
  obtain ⟨hbits, hbound, hgood⟩ :=
    retry_run_receipts trial C B P htrial fuel (Sum.inr (fun _ => 0)) hzero x hx
  refine ⟨hbounded, ?_, ?_, hgood⟩
  · simpa [rationalRetryRunLedger] using hbits
  · intro i
    simpa [rationalRetryRunLedger] using hbound i

end QuantumAlgorithmResearch.LCHSCommutatorScaling
