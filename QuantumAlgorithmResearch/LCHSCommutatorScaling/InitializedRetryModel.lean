import QuantumAlgorithmResearch.LCHSCommutatorScaling.InitializedTrialModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryModel
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution
open Qatlib.Concepts.LinearLearning.ConcisePipeline

/-! Stateful first-success execution of the actual initialized instrument trial.
Every pending transition reads the current physical density. All attempted
receipts, including failures, contribute their actual resource counts. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix

structure LocalInitializedAccumulator (n : ℕ) where
  physical : LocalPhysicalDensity n
  core : RationalResourceLedger
  initializationGates : ℕ
  initializationMeasurements : ℕ
  labelMeasurements : ℕ

def localInitializedInitial {n : ℕ} (ρ : LocalPhysicalDensity n) :
    LocalInitializedAccumulator n :=
  ⟨ρ, fun _ => 0, 0, 0, 0⟩

def localInitializedAdvance {n : ℕ} (u : LocalInitializedAccumulator n)
    (z : LocalInitializedReceipt n) : LocalInitializedAccumulator n :=
  { physical := z.physical
    core := fun i => u.core i + z.core i
    initializationGates := u.initializationGates + z.initializationGates
    initializationMeasurements := u.initializationMeasurements + z.initializationMeasurements
    labelMeasurements := u.labelMeasurements + z.labelMeasurements }

abbrev LocalInitializedConfiguration (n : ℕ) :=
  (Qatlib.Foundations.PureStateMath.QState (Reg n) × LocalInitializedAccumulator n) ⊕ LocalInitializedAccumulator n

def localInitializedConfigState {n : ℕ} :
    LocalInitializedConfiguration n → LocalInitializedAccumulator n
  | .inl out => out.2
  | .inr u => u

def localInitializedErase {n : ℕ} : LocalInitializedConfiguration n →
    ((Qatlib.Foundations.PureStateMath.QState (Reg n) × RationalResourceLedger) ⊕ RationalResourceLedger)
  | .inl out => .inl (out.1, out.2.core)
  | .inr u => .inr u.core

def localInitializedAccumQuantum {n : ℕ} (u : LocalInitializedAccumulator n) : ℕ :=
  u.core 3 + u.initializationGates + u.initializationMeasurements + u.labelMeasurements

def localInitializedRetryNext (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (u : LocalInitializedAccumulator n) :
    PMF (LocalInitializedConfiguration n) :=
  (localInitializedTrial n p q B a ω t ε i₀ s hB u.physical).map (fun z =>
    let v := localInitializedAdvance u z
    match z.output with
    | none => .inr v
    | some φ => .inl (φ, v))

def localInitializedRetryRun (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hB : B ∈ Matrix.unitaryGroup (Reg n) ℂ) (fuel : ℕ) (ρ : LocalPhysicalDensity n) :
    CostedLaw (LocalInitializedConfiguration n) :=
  Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution.runFor (localInitializedRetryNext n p q B a ω t ε i₀ s hB)
    fuel (.inr (localInitializedInitial ρ))

end QuantumAlgorithmResearch.LCHSCommutatorScaling
