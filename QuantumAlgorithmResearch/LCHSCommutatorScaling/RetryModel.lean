import Qatlib.Concepts.AEMeanReadout.LocalAEBackend.FiniteStoppingTail
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution
open Qatlib.Concepts.LinearLearning.ConcisePipeline

/-! Fresh first-success retries retain the actual receipt of every attempted
trial, including failures. The outer cost counts attempts; the four receipt
coordinates separately count random bits, SELECT, input and fixed macros. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

abbrev RationalResourceLedger := Fin 4 → ℕ

def rationalRetryNext {O : Type} (trial : PMF (Option O × RationalResourceLedger))
    (ledger : RationalResourceLedger) :
    PMF ((O × RationalResourceLedger) ⊕ RationalResourceLedger) :=
  trial.map (fun x => match x.1 with
    | none => Sum.inr (fun i => ledger i + x.2 i)
    | some o => Sum.inl (o, fun i => ledger i + x.2 i))

def rationalRetryRun {O : Type} (trial : PMF (Option O × RationalResourceLedger))
    (fuel : ℕ) : CostedLaw ((O × RationalResourceLedger) ⊕ RationalResourceLedger) :=
  Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution.runFor (rationalRetryNext trial) fuel (Sum.inr (fun _ => 0))

def rationalRetryRunLedger {O : Type} :
    ((O × RationalResourceLedger) ⊕ RationalResourceLedger) → RationalResourceLedger
  | Sum.inl o => o.2
  | Sum.inr ledger => ledger

end QuantumAlgorithmResearch.LCHSCommutatorScaling
