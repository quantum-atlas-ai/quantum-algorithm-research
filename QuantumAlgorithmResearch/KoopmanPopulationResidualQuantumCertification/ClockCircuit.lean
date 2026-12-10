module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.FourierOutcome
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.LCUWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

A full amplitude interpreter for the phase register and the actual seed
walk. The clock address selects the repeated physical double reflection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ClockCircuit

open scoped BigOperators
open FourierOutcome InverseFourier LCUWalk

noncomputable section

abbrev State (bits : ℕ) (S : Type*) := Bits bits → Joint S

/-- The public phase-register gate acts on each selector and seed coordinate. -/
def liftGate {b : ℕ} {S : Type*} (gate : InverseFourier.Gate)
    (f : State b S) : State b S :=
  fun r j s => gate.apply (fun a => f a j s) r

/-- The actual whole walk, conditional on the specified clock wire. -/
def control {b : ℕ} {V A : Type*} [Fintype A] (wire : ℕ)
    (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ)
    (f : State b (Seed V A)) : State b (Seed V A) :=
  fun r => if readBit b r wire then walk perm x y α (f r) else f r

inductive Instruction
  | clock (gate : InverseFourier.Gate)
  | reflection (wire : ℕ)
  deriving DecidableEq

/-- Preparation, all controlled powers, then the elementary inverse QFT. -/
def program (b : ℕ) : List Instruction :=
  (preparation b).map .clock ++ (controls b).map .reflection ++ (tape b).map .clock

def step {b : ℕ} {V A : Type*} [Fintype A]
    (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ)
    (f : State b (Seed V A)) : Instruction → State b (Seed V A)
  | .clock gate => liftGate gate f
  | .reflection wire => control wire perm x y α f

def start {b : ℕ} {V A : Type*} [Fintype V] (α : ℂ) : State b (Seed V A) :=
  fun r => zeroAmplitude b r • zeroSeed (embedding α (uniform : V → ℂ))

/-- The full ideal program on physical amplitude coordinates. -/
def run {b : ℕ} {V A : Type*} [Fintype V] [Fintype A]
    (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ) : State b (Seed V A) :=
  (program b).foldl (step perm x y α) (start α)

theorem project_liftGate {b : ℕ} {S : Type*} (ℓ : Joint S →ₗ[ℂ] ℂ)
    (gate : InverseFourier.Gate) (f : State b S) (r : Bits b) :
    ℓ (liftGate gate f r) = gate.apply (fun a => ℓ (f a)) r := by
  cases gate with
  | hadamard i =>
    let c : ℂ := (↑((1 : ℝ)/Real.sqrt 2) : ℂ)
    have h : liftGate (.hadamard i) f r =
        c • (f (setBit b r i false) + sign (readBit b r i) • f (setBit b r i true)) := by
      funext j s
      change (f (setBit b r i false) j s + sign (readBit b r i) * f (setBit b r i true) j s) * c =
        c * (f (setBit b r i false) j s + sign (readBit b r i) * f (setBit b r i true) j s)
      ring
    rw [h, map_smul, map_add, map_smul]
    change _ = _ * c
    exact mul_comm _ _
  | controlledPhase i j d =>
    let c := PhaseEstimation.phasor (-((bit (readBit b r i) : ℝ)*(bit (readBit b r j) : ℝ))/(2 : ℝ)^d)
    have h : liftGate (.controlledPhase i j d) f r = c • f r := rfl
    exact ℓ.map_smul c (f r)

private theorem project_clock {b : ℕ} {V A : Type*} [Fintype A]
    (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ)
    (ℓ : Joint (Seed V A) →ₗ[ℂ] ℂ) (gates : List InverseFourier.Gate)
    (f : State b (Seed V A)) (r : Bits b) :
    ℓ (((gates.map Instruction.clock).foldl (step perm x y α) f) r) =
      execute gates (fun a => ℓ (f a)) r := by
  induction gates generalizing f with
  | nil => rfl
  | cons gate rest ih =>
    change ℓ (((rest.map Instruction.clock).foldl (step perm x y α) (liftGate gate f)) r) =
      execute rest (gate.apply (fun a => ℓ (f a))) r
    rw [ih]
    have hfun : (fun a => ℓ (liftGate gate f a)) = gate.apply (fun a => ℓ (f a)) := by
      funext a
      exact project_liftGate ℓ gate f a
    rw [hfun]

private theorem project_walks {b : ℕ} {V A : Type*} [Fintype A]
    (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ)
    (ℓ : Joint (Seed V A) →ₗ[ℂ] ℂ) (θ : ℝ)
    (eigenphase : ∀ v, ℓ (walk perm x y α v) = PhaseEstimation.phasor θ * ℓ v)
    (wires : List ℕ) (f : State b (Seed V A)) (r : Bits b) :
    ℓ (((wires.map Instruction.reflection).foldl (step perm x y α) f) r) =
      ℓ (f r) * ((wires.map (controlledGain θ r)).prod) := by
  induction wires generalizing f with
  | nil => simp
  | cons wire rest ih =>
    change ℓ (((rest.map Instruction.reflection).foldl (step perm x y α)
      (control wire perm x y α f)) r) = _
    rw [ih]
    have ht : ℓ (control wire perm x y α f r) = controlledGain θ r wire * ℓ (f r) := by
      have hbool : readBit b r wire = false ∨ readBit b r wire = true := (Bool.eq_false_or_eq_true _).symm
      rcases hbool with h | h
      · simp [control, controlledGain, h, bit, phasor_zero]
      · simp [control, controlledGain, h, bit, eigenphase]
    rw [ht]
    simp only [List.map_cons, List.prod_cons]
    ring

private theorem linear_execute {b : ℕ} (gates : List InverseFourier.Gate)
    (c : ℂ) (f : Bits b → ℂ) (r : Bits b) :
    execute gates (fun a => f a*c) r = execute gates f r*c := by
  induction gates generalizing f with
  | nil => rfl
  | cons gate rest ih =>
    change execute rest (gate.apply (fun a => f a*c)) r =
      execute rest (gate.apply f) r*c
    have hf : gate.apply (fun a => f a*c) = fun a => gate.apply f a*c := by
      funext a
      cases gate <;> simp only [Gate.apply] <;> ring
    rw [hf, ih]

/-- On any true left eigenfunctional of this same seed walk, the whole
    circuit has the certified inverse Fourier amplitude and initial overlap. -/
theorem projected_run {b : ℕ} {V A : Type*} [Fintype V] [Fintype A]
    (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ)
    (ℓ : Joint (Seed V A) →ₗ[ℂ] ℂ) (θ : ℝ)
    (eigenphase : ∀ v, ℓ (walk perm x y α v) = PhaseEstimation.phasor θ * ℓ v)
    (r : Bits b) :
    ℓ (run perm x y α r) =
      execute (tape b) (phaseInput b θ) r * ℓ (zeroSeed (embedding α (uniform : V → ℂ))) := by
  rw [run, program, List.foldl_append, List.foldl_append, project_clock]
  have hf (a : Bits b) :
      ℓ ((((controls b).map Instruction.reflection).foldl (step perm x y α)
        (((preparation b).map Instruction.clock).foldl (step perm x y α) (start α))) a) =
        phaseInput b θ a * ℓ (zeroSeed (embedding α (uniform : V → ℂ))) := by
    rw [project_walks perm x y α ℓ θ eigenphase, project_clock]
    have hs : (fun a : Bits b => ℓ (start α a)) =
        fun a => zeroAmplitude b a * ℓ (zeroSeed (embedding α (uniform : V → ℂ))) := by
      funext z
      exact ℓ.map_smul (zeroAmplitude b z) _
    rw [hs, linear_execute, ← clockState_eq, clockState]
    ring
  simp_rw [hf, linear_execute]

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ClockCircuit
