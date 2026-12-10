module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintExecutionCache
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! # Measured histories and their event charges -/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped BigOperators ComplexOrder

/-- Events from one run. Cache installation and scanning use their respective paid clocks. -/
inductive RunEvent (q : ℕ) where
  | coin (bits : ℕ)
  | lookup
  | install (sharedHeadTicks : ℕ)
  | compare (bitPairChecks : ℕ)
  | scan (sourceSteps : ℕ)
  | quantum (op : Opcode q)
  | readFlag
  | readRejected (wires : ℕ)
  | retry

/-- The classical parts of dispatch are kept in their native units. -/
inductive ClassicalCounter where
  | randomBits | lookup | installTicks | comparePairs | scanSteps | dispatches | readouts | retries
  deriving DecidableEq

/-- Project the selected classical charge from a single event. -/
def classicalEventCharge {q : ℕ} (c : ClassicalCounter) (event : RunEvent q) : ℕ :=
  match c, event with
  | .randomBits, .coin bits => bits
  | .lookup, .lookup => 1
  | .installTicks, .install ticks => ticks
  | .comparePairs, .compare checks => checks
  | .scanSteps, .scan steps => steps
  | .dispatches, .quantum _ => 1
  | .readouts, .readFlag => 1
  | .readouts, .readRejected wires => wires
  | .retries, .retry => 1
  | _, _ => 0

/-- Project the selected quantum charge from a single event. -/
def quantumEventCharge {q : ℕ} (c : QuantumCounter) : RunEvent q → ℕ
  | .quantum op => opcodeCharge c op
  | _ => 0

/-- Record exactly the operations that lead from choice generation to the accepted flag measurement. -/
def dispatchEvents {q : ℕ} (bits : ℕ) (d : Dispatch q) : List (RunEvent q) :=
  [.coin bits, .lookup, .install d.install, .compare d.check, .scan d.scan] ++
    d.word.map RunEvent.quantum ++ [.readFlag]

/-- When another attempt is allowed, the observed rejected record determines its actual reset word. -/
def rejectionRecovery {q : ℕ} (remaining : ℕ) (z : Reg q) : Word q :=
  if remaining = 0 then [] else recoveryWord (List.finRange q) z

/-- The final rejection consumes no recovery gates. -/
theorem rejectionRecovery_last {q : ℕ} (z : Reg q) : rejectionRecovery 0 z = [] := rfl

/-- A continued rejection enters the next trial at the clean source using its actual paid word. -/
theorem rejectionRecovery_source {q : ℕ} (cap : ℕ) (z : Reg q) (U : Matrix (Reg q) (Reg q) ℂ) :
    executeWord U (rejectionRecovery (cap + 1) z) (Ket z) = Ket (ZeroStr q) := by
  simpa only [rejectionRecovery, Nat.succ_ne_zero, ite_false] using recoveryWord_zero U z

/-- Fine rejected readout and any recovery work are emitted only on a rejected history. -/
def rejectionEvents {q : ℕ} (remaining : ℕ) (z : Reg q) : List (RunEvent q) :=
  [.readRejected q] ++ (rejectionRecovery remaining z).map RunEvent.quantum ++
    if remaining = 0 then [] else [.retry]

/-- Length in elementary H/T gates of a complete measured reset. -/
theorem recoveryWord_length {q : ℕ} (ws : List (Fin q)) (z : Reg q) :
    (recoveryWord ws z).length ≤ 6 * ws.length := by
  induction ws generalizing z with
  | nil => simp [recoveryWord]
  | cons w ws ih =>
    have h := ih (Function.update z w false)
    cases hw : z w <;> simp only [recoveryWord, hw, ite_true, Bool.false_eq_true, ite_false,
      List.length_append, List.length_cons, List.length_nil, Nat.mul_succ] <;> omega

/-- The measured path ends in an accepted data amplitude or in cutoff failure. Its real `mass`
is the product of all conditional fair-bit and Born probabilities on that path. -/
structure HistoryResult (I : Type*) (q bits : ℕ) where
  amplitude : Option (QState I)
  mass : ℝ
  events : List (RunEvent q)
  resident : Residents bits

variable {A I : Type*} [DecidableEq A] [Fintype I]
variable {q bits : ℕ}

/-- Evaluate one recorded history, running the cache word before its observed readout.
`none` in a record is the accept flag. `some z` records a rejected full basis outcome.
The quantum state passed to a continued attempt is the action of its measured recovery. -/
noncomputable def runHistory (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (decode : List Bool → Option (Word q)) (frames : CoinRecord bits → List Bool) :
    ℕ → Residents bits → QState (Reg q) → List (CoinRecord bits × Option (A × I)) →
      Option (HistoryResult I q bits)
  | 0, resident, _, [] => some ⟨none, 1, [], resident⟩
  | 0, _, _, _ :: _ => none
  | _ + 1, _, _, [] => none
  | cap + 1, resident, x, (j, result) :: tail =>
    match dispatch decode (frames j) (resident j) with
    | none => none
    | some d =>
      let loaded := Function.update resident j (some d.bytes)
      let oracle := dataOracle layout U
      let psi := relabelState layout.symm (executeWord oracle d.word x)
      let events := dispatchEvents bits d
      match result, tail with
      | none, [] =>
        let v := flagVector flag psi
        some ⟨some v, coinWeight bits * acceptedMass v, events, loaded⟩
      | none, _ :: _ => none
      | some z, _ =>
        if z.1 = flag then none else
          let recovery := rejectionRecovery cap (layout z)
          let y := executeWord oracle recovery (Ket (layout z))
          (runHistory layout flag U decode frames cap loaded y tail).map fun next =>
            ⟨next.amplitude, (coinWeight bits * BornProb psi z) * next.mass,
              events ++ rejectionEvents cap (layout z) ++ next.events,
              next.resident⟩

/-- The zero-cap path charges nothing and keeps all residents without reading or writing them. -/
theorem runHistory_zero (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (decode : List Bool → Option (Word q)) (frames : CoinRecord bits → List Bool)
    (resident : Residents bits) (x : QState (Reg q)) :
    runHistory layout flag U decode frames 0 resident x [] = some ⟨none, 1, [], resident⟩ := by
  simp only [runHistory]

/-- The first accepted branch runs exactly the replayed word supplying its charges and Born mass. -/
theorem runHistory_accept (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (decode : List Bool → Option (Word q)) (frames : CoinRecord bits → List Bool)
    (resident : Residents bits) (x : QState (Reg q)) (j : CoinRecord bits) (cap : ℕ)
    (d : Dispatch q) (hd : dispatch decode (frames j) (resident j) = some d) :
    let v := flagVector flag (relabelState layout.symm (executeWord (dataOracle layout U) d.word x))
    runHistory layout flag U decode frames (cap + 1) resident x [(j, none)] =
      some ⟨some v, coinWeight bits * acceptedMass v,
        dispatchEvents bits d, Function.update resident j (some d.bytes)⟩ := by
  simp [runHistory, hd]

/-- A rejection with cap remaining uses the current Born weight and the actual reset on
the rejected basis record, then continues at zero without dropping its installed frame. -/
theorem runHistory_reject_continue (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (decode : List Bool → Option (Word q)) (frames : CoinRecord bits → List Bool)
    (resident : Residents bits) (x : QState (Reg q)) (j : CoinRecord bits) (cap : ℕ)
    (d : Dispatch q) (hd : dispatch decode (frames j) (resident j) = some d)
    (z : A × I) (hz : z.1 ≠ flag) (tail : List (CoinRecord bits × Option (A × I))) :
    let psi := relabelState layout.symm (executeWord (dataOracle layout U) d.word x)
    runHistory layout flag U decode frames ((cap + 1) + 1) resident x ((j, some z) :: tail) =
      (runHistory layout flag U decode frames (cap + 1)
        (Function.update resident j (some d.bytes)) (Ket (ZeroStr q)) tail).map (fun next =>
        ⟨next.amplitude, (coinWeight bits * BornProb psi z) * next.mass,
          dispatchEvents bits d ++ [.readRejected q] ++
            (recoveryWord (List.finRange q) (layout z)).map .quantum ++ [.retry] ++ next.events,
          next.resident⟩) := by
  have hEvents : rejectionEvents (cap + 1) (layout z) =
      [.readRejected q] ++ (recoveryWord (List.finRange q) (layout z)).map .quantum ++ [.retry] := by
    simp only [rejectionEvents, rejectionRecovery, Nat.succ_ne_zero, ite_false]
  rw [runHistory]
  simp only [hd, ite_eq_right hz, rejectionRecovery_source, hEvents, List.append_assoc]

/-- Occupied resident bit cells on the logical frame banks of the running controller. -/
def residentBits (resident : Residents bits) : ℕ :=
  ∑ j, ((resident j).getD []).length

/-- Every reachable consistent cache fits in the sum of its advertised frame lengths. -/
theorem residentBits_le (frames : CoinRecord bits → List Bool) (resident : Residents bits)
    (h : ConsistentResidents frames resident) : residentBits resident ≤ ∑ j, (frames j).length := by
  apply Finset.sum_le_sum
  intro j _
  rcases h j with hj | hj <;> simp [hj]

/-- One selected charge along an emitted path is the sum of its measured event ledger. -/
def eventTotal (charge : RunEvent q → ℕ) (events : List (RunEvent q)) : ℕ :=
  (events.map charge).sum

/-- Costs add when continuing an already emitted history. -/
theorem eventTotal_append (charge : RunEvent q → ℕ) (left right : List (RunEvent q)) :
    eventTotal charge (left ++ right) = eventTotal charge left + eventTotal charge right := by
  simp [eventTotal, List.sum_append]

section Marginals

variable [Fintype A] [DecidableEq I]

/-- Coarsen the rejected basis records after their reset, weighting the continued execution
by their joint Born mass. The current successful record retains its coherent data operator. -/
noncomputable def measuredStep (flag : A) (psi : QState (A × I)) (next : RetryOutput I) :
    RetryOutput I :=
  let v := flagVector flag psi
  let f := ∑ z, rejectedWeight flag psi z
  ⟨Qatlib.Foundations.PureStateMath.Reflection.outerProduct v + (f : ℂ) • next.accepted,
    acceptedMass v + f * next.success, f * next.failure⟩

/-- Forget a drawn coin record by averaging each of the three physical marginals. -/
noncomputable def averageRecords (out : CoinRecord bits → RetryOutput I) : RetryOutput I :=
  ⟨∑ j, (coinWeight bits : ℂ) • (out j).accepted,
    ∑ j, coinWeight bits * (out j).success, ∑ j, coinWeight bits * (out j).failure⟩

/-- The recurrence for actual resident execution, including first-use loading and warm replay.
All continued rejections share the same incoming zero state by `rejectionRecovery_source`. -/
noncomputable def cachedRun (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (decode : List Bool → Option (Word q)) (frames : CoinRecord bits → List Bool) :
    ℕ → Residents bits → RetryOutput I
  | 0, _ => ⟨0, 0, 1⟩
  | cap + 1, resident => averageRecords fun j =>
    match dispatch decode (frames j) (resident j) with
    | none => ⟨0, 0, 1⟩
    | some d =>
      let psi := relabelState layout.symm (executeWord (dataOracle layout U) d.word (Ket (ZeroStr q)))
      measuredStep flag psi (cachedRun layout flag U decode frames cap
        (Function.update resident j (some d.bytes)))

/-- The expected cost corresponding to `runHistory`. A visited word pays on every outcome,
while full readout, recovery and continuation are weighted by the actual rejecting records.
An installation is charged only when its selected frame was absent from the resident state. -/
noncomputable def expectedTraceCharge (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (decode : List Bool → Option (Word q)) (frames : CoinRecord bits → List Bool)
    (charge : RunEvent q → ℕ) : ℕ → Residents bits → ℝ
  | 0, _ => 0
  | cap + 1, resident => ∑ j, coinWeight bits *
    match dispatch decode (frames j) (resident j) with
    | none => 0
    | some d =>
      let psi := relabelState layout.symm (executeWord (dataOracle layout U) d.word (Ket (ZeroStr q)))
      let next := expectedTraceCharge layout flag U decode frames charge cap
        (Function.update resident j (some d.bytes))
      (eventTotal charge (dispatchEvents bits d) : ℝ) + ∑ z, rejectedWeight flag psi z *
        ((eventTotal charge (rejectionEvents cap (layout z)) : ℝ) + next)

omit [DecidableEq I] in
/-- A run stopped before its first visit pays none of the dispatch or retry ledger. -/
theorem expectedTraceCharge_zero (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (decode : List Bool → Option (Word q)) (frames : CoinRecord bits → List Bool)
    (charge : RunEvent q → ℕ) (resident : Residents bits) :
    expectedTraceCharge layout flag U decode frames charge 0 resident = 0 := rfl

omit [DecidableEq I] in
/-- The cache-independent recurrence is the finite marginal of these physical shot records. -/
private theorem averageRecords_measuredStep (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (words : CoinRecord bits → Word q) (next : RetryOutput I) :
    averageRecords (fun j => measuredStep flag (shotState layout U words j) next) =
      ⟨shotOperator layout flag U words + (shotRejectMass layout flag U words : ℂ) • next.accepted,
        shotSuccessMass layout flag U words + shotRejectMass layout flag U words * next.success,
        shotRejectMass layout flag U words * next.failure⟩ := by
  unfold averageRecords measuredStep shotOperator shotSuccessMass shotRejectMass shotAccepted
  congr 1
  · simp only [smul_add, smul_smul, Finset.sum_add_distrib, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_smul]
  · simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  · simp only [Finset.sum_mul, mul_assoc]

omit [DecidableEq I] in
/-- With exact frame decoding, the physical resident run has the capped success, failure and
accepted state proved for the corresponding sampled executable words. -/
theorem cachedRun_eq_cappedRun (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (decode : List Bool → Option (Word q)) (frames : CoinRecord bits → List Bool)
    (words : CoinRecord bits → Word q) (hwords : ∀ j, decode (frames j) = some (words j))
    (cap : ℕ) (resident : Residents bits) (hresident : ConsistentResidents frames resident) :
    cachedRun layout flag U decode frames cap resident = cappedRun layout flag U words cap := by
  induction cap generalizing resident with
  | zero => rfl
  | succ cap ih =>
    rw [cachedRun, cappedRun, ← averageRecords_measuredStep]
    apply congrArg averageRecords
    funext j
    obtain ⟨d, hd, hs, hc⟩ := dispatch_shotState layout U decode frames words hwords resident hresident j
    rw [hd]
    change measuredStep flag
      (relabelState layout.symm (executeWord (dataOracle layout U) d.word (Ket (ZeroStr q))))
      (cachedRun layout flag U decode frames cap (Function.update resident j (some d.bytes))) = _
    rw [hs, ih _ hc]

/-- The rational cap guarantees success and conditional accuracy for the program that actually
loads and reads its resident bytes, under its averaged ideal-word comparison. -/
theorem cachedRun_from_ideal (layout : A × I ≃ Reg q) (flag : A) (U : Matrix I I ℂ)
    (decode : List Bool → Option (Word q)) (frames : CoinRecord bits → List Bool)
    (words : CoinRecord bits → Word q) (hdecode : ∀ j, decode (frames j) = some (words j))
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hwords : ∀ j op, op ∈ words j → opcodeLegal op)
    (ideal ρ : Matrix I I ℂ) (pIdeal ε : ℝ) (ζ : ℚ)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hρ : Matrix.traceNorm ρ = 1)
    (hp : (1 / 8 : ℝ) ≤ pIdeal) (hidealTrace : Matrix.trace ideal = (pIdeal : ℂ))
    (hideal : Matrix.traceNorm (ideal - (pIdeal : ℂ) • ρ) ≤ pIdeal * (ε / 2))
    (hword : Matrix.traceNorm (shotOperator layout flag U words - ideal) ≤ ε / 128) :
    let out := cachedRun layout flag U decode frames (16 * rationalFailurePrecision ζ) (fun _ => none)
    let density := conditionedDensity out.success out.accepted
    1 - (ζ : ℝ) ≤ out.success ∧ density.PosSemidef ∧ Matrix.trace density = 1 ∧
      Matrix.traceNorm (density - ρ) ≤ ε := by
  dsimp only
  rw [cachedRun_eq_cappedRun layout flag U decode frames words hdecode _ _ (fun _ => Or.inl rfl)]
  exact cappedRun_from_ideal layout flag U words hU hwords ideal ρ pIdeal ε ζ
    hζ₀ hζ₁ hε₀ hε₁ hρ hp hidealTrace hideal hword

end Marginals

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution
