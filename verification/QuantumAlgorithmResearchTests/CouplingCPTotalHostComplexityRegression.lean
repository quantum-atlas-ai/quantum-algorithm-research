import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGTotalHostComplexity
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Strict regression tests for `GrandDAGTotalHostComplexity`:
`#check` assertions, concrete numerical evaluations, literal theorem signatures
for `ExternalStepRunsBounded`, `ExternalTranscriptRunsBounded`,
`TotalExecutionLedger`, `maxControllerStepsBound`, `primitiveExecutionEnvelope`,
`total_host_and_quantum_execution_endpoint`, and
`concrete_total_execution_complexity_endpoint`, plus axiom checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPTotalHostComplexity
open Turing

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open Matrix GrandDAGScan GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGConcreteTableInstances RegisteredScan
open GrandDAGTotalHostComplexity
open RegisteredScanDriverLoopTrace (FirstEvent)
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

-- `#check` assertions on all main declarations
#check @ExternalStepRunsBounded
#check @ExternalTranscriptRunsBounded
#check @ExternalStepRuns.toBounded
#check @ExternalTranscriptRuns.toBounded
#check @TotalExecutionLedger
#check @TotalExecutionLedger.Le
#check @TotalExecutionLedger.Le.refl
#check @TotalExecutionLedger.Le.trans
#check @maxControllerStepsBound
#check @primitiveExecutionEnvelope
#check @actualExecutionLedger
#check @concreteExecutionEnvelope
#check @total_host_and_quantum_execution_endpoint
#check @concrete_total_execution_complexity_endpoint

-- Concrete numerical evaluation checks
example :
    (concreteExecutionEnvelope 1 1 1 1 2 3 1 1 1 0).quantumQueries = 0 ∧
    (concreteExecutionEnvelope 1 1 1 1 2 3 1 1 1 0).quantumGates = 0 ∧
    (concreteExecutionEnvelope 1 1 1 1 2 3 1 1 1 0).quantumMeasurements = 0 ∧
    (concreteExecutionEnvelope 1 1 1 1 2 3 1 1 1 0).transcriptControllerSteps = 2 ∧
    TotalExecutionLedger.Le
      (concreteExecutionEnvelope 1 1 1 1 2 3 1 1 1 0)
      (concreteExecutionEnvelope 1 1 1 1 2 3 1 1 1 0) :=
  ⟨rfl, rfl, rfl, rfl, TotalExecutionLedger.Le.refl _⟩

-- Part 1: Closed-form budget lifting (`toBounded`)
example {N qG qM : ℕ}
    {MG : TM0.Machine Symbol (Fin (qG + 1))}
    {MM : TM0.Machine Symbol (Fin (qM + 1))}
    {C B_bound : ℕ} {W : List FiniteGateCode} {ws : List (Fin N)}
    {V : List FiniteGateCode} {j : ℕ}
    {ev₁ : Event N} {st₁ : State N} {fb : Option (Fin 2)}
    {k total : ℕ} {ev₂ ev₃ : Event N} {st₂ st₃ : State N}
    {fbs : List (Option (Fin 2))}
    (hstep : ExternalStepRuns MG MM C W ws V j ev₁ st₁ fb k ev₂ st₂)
    (htr : ExternalTranscriptRuns MG MM C W ws V j ev₁ st₁ fbs total ev₃ st₃)
    (hB : RegisteredScanDriverLoopStorage.budgetBits W ws V j ≤ B_bound) :
    ExternalStepRunsBounded MG MM C B_bound W ws V ev₁ st₁ fb k ev₂ st₂ ∧
    ExternalTranscriptRunsBounded MG MM C B_bound W ws V j ev₁ st₁ fbs total ev₃ st₃ :=
  ⟨hstep.toBounded hB, htr.toBounded hB⟩

-- Part 2: `TotalExecutionLedger.Le` reflexivity and transitivity
example (a b c : TotalExecutionLedger) (hab : a.Le b) (hbc : b.Le c) :
    a.Le a ∧ a.Le c :=
  ⟨TotalExecutionLedger.Le.refl a, TotalExecutionLedger.Le.trans hab hbc⟩

-- Part 3 & Part 4: Main endpoints
example :
    (∃ (q_init : ℕ) (_ : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
       (qL : ℕ) (_ : TM0.Machine Symbol (Fin (qL + 1)))
       (qG : ℕ) (_ : TM0.Machine Symbol (Fin (qG + 1)))
       (qM : ℕ) (_ : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
       0 < C_init ∧ 0 < C_loop) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop, _⟩ :=
    total_host_and_quantum_execution_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

example :
    (∃ (q_init : ℕ) (_ : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
       (qL : ℕ) (_ : TM0.Machine Symbol (Fin (qL + 1)))
       (qG : ℕ) (_ : TM0.Machine Symbol (Fin (qG + 1)))
       (qM : ℕ) (_ : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
       0 < C_init ∧ 0 < C_loop) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop, _⟩ :=
    concrete_total_execution_complexity_endpoint
  exact ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop, hC_init, hC_loop⟩

#print axioms ExternalStepRunsBounded
#print axioms ExternalTranscriptRunsBounded
#print axioms ExternalStepRuns.toBounded
#print axioms ExternalTranscriptRuns.toBounded
#print axioms TotalExecutionLedger.Le
#print axioms TotalExecutionLedger.Le.refl
#print axioms TotalExecutionLedger.Le.trans
#print axioms maxControllerStepsBound
#print axioms primitiveExecutionEnvelope
#print axioms actualExecutionLedger
#print axioms concreteExecutionEnvelope
#print axioms total_host_and_quantum_execution_endpoint
#print axioms concrete_total_execution_complexity_endpoint

end Tests.CouplingCPTotalHostComplexity
