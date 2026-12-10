import QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open Matrix
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP FixedGateExecution LocalMacroCompiler

-- The error is independent of the number of spectator wires.
example {V : Type*} [Fintype V] [DecidableEq V] (u : V)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖embedOneQubit u A - embedOneQubit u B‖ = ‖A - B‖ := embedOneQubit_norm_error u A B

-- Actual finite opcodes, chronological order, arbitrary intermediate state.
example {n : ℕ} (w : Fin n) (codes : List OneQubitOpcode) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) :
    Run 1 (fixedCircuit (onWire w codes)) ψ = ApplyGate (embedOneQubit w (oneWordMatrix codes)) ψ :=
  run_onWire w codes ψ

private noncomputable def sampleMacro : OneMacro 2 := ⟨0, 1, [.h, .z], Complex.I⟩
private def cnot01 : {p : Fin 2 × Fin 2 // p.1 ≠ p.2} := ⟨(0, 1), by decide⟩

example : program [.inl sampleMacro, .inr cnot01, .inl sampleMacro] =
    [.inl (.h, 0), .inl (.z, 0), .inr cnot01, .inl (.h, 0), .inl (.z, 0)] := rfl
example : oneCount [.inl sampleMacro, .inr cnot01, .inl sampleMacro] = 2 := rfl
example : (program [.inl sampleMacro, .inr cnot01, .inl sampleMacro]).length = 5 := rfl
example : program ([] : List (Macro 0)) = [] := rfl

-- Unit global phase and the complete actual zero-state amplitude error are
-- conclusions, with exact CNOT contributing no error.
example {n : ℕ} (steps : List (Macro n))
    (hlegal : ∀ m ∈ steps, Legal m) (hphase : ∀ m ∈ steps, ‖phase m‖ = 1)
    (ζ : ℝ) (hε : ∀ m : OneMacro n, Sum.inl m ∈ steps → error (.inl m) ≤ ζ) :
    ‖(steps.map phase).prod‖ = 1 ∧
      ‖toEuclidean_fromVec (executeState (program steps) - (steps.map phase).prod •
        Run 1 (targetCircuit steps) (Qatlib.Foundations.PureStateMath.Ket (fun _ => 0)))‖ ≤ (oneCount steps : ℝ) * ζ := by
  have h := program_state_error steps hlegal hphase
  rw [run_targetCircuit]
  exact ⟨h.1, h.2.trans (program_error_le_oneCount steps ζ hε)⟩

example {n : ℕ} (steps : List (Macro n))
    (hlegal : ∀ m ∈ steps, Legal m) (hphase : ∀ m ∈ steps, ‖phase m‖ = 1) :
    (executeDensity (program steps)).PosSemidef ∧ Matrix.trace (executeDensity (program steps)) = 1 ∧
      (executeDensity (program steps) -
        outerProduct (Run 1 (targetCircuit steps) (Qatlib.Foundations.PureStateMath.Ket (fun _ => 0)))).traceNorm ≤
          2 * (steps.map error).sum := by
  simpa only [run_targetCircuit] using program_traceNorm steps hlegal hphase

example {n : ℕ} (steps : List (Macro n)) :
    QueryCount (fixedCircuit (program steps)) = 0 ∧
      GateCount (fixedCircuit (program steps)) = (steps.map cost).sum := program_counts steps

-- Literal same-source graph mean, with local word-error sum as the budget.
example {n : ℕ} {E : Type*} [Fintype E]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (b : ℕ) (steps : Reg b → List (Macro n))
    (hlegal : ∀ bits m, m ∈ steps bits → Legal m)
    (hphase : ∀ bits m, m ∈ steps bits → ‖phase m‖ = 1)
    (ε : ℝ) (hbudget : ∀ bits, ((steps bits).map error).sum ≤ ε) :
    (∀ bits, (executeDensity (program (steps bits))).PosSemidef ∧
      Matrix.trace (executeDensity (program (steps bits))) = 1 ∧
      QueryCount (fixedCircuit (program (steps bits))) = 0 ∧
      GateCount (fixedCircuit (program (steps bits))) = (program (steps bits)).length) ∧
    (2 ^ b : ℝ)⁻¹ * ∑ bits : Reg b,
        (Matrix.trace (PhysicalGlobalState.globalGraphHamiltonian w src dst *
          outerProduct (Run 1 (targetCircuit (steps bits)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => 0))))).re -
      2 * ε * (∑ e, w e) ≤
    (2 ^ b : ℝ)⁻¹ * ∑ bits : Reg b,
      (Matrix.trace (PhysicalGlobalState.globalGraphHamiltonian w src dst *
        executeDensity (program (steps bits)))).re :=
  program_fair_mean_energy w hw src dst hne b steps hlegal hphase ε hbudget
