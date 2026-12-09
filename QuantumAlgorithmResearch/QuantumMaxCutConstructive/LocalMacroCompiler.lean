import QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMDensityError
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Executed local finite words and whole-program macro error accumulation

One-qubit macro words use only the original seven fixed opcodes; CNOT is
copied exactly. Embedding preserves the actual one-qubit operator error.
Sequential error accumulation retains global phases and arbitrary intermediate
entanglement. Numerical selection of the local words and the source-dependent
UPM macro list remain separate construction obligations.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open Matrix

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open MatchingAugmentedSDP FixedGateExecution UPMDensityError

noncomputable section

/-- Split off a physical wire; all other coordinates remain in their original order. -/
def splitWire {V : Type*} [DecidableEq V] (u : V) :
    (V → Fin 2) ≃ Fin 2 × ({v : V // v ≠ u} → Fin 2) where
  toFun x := (x u, fun v => x v)
  invFun p v := if h : v = u then p.1 else p.2 ⟨v, h⟩
  left_inv x := by
    funext v
    dsimp
    split_ifs with h
    · exact congrArg x h.symm
    · rfl
  right_inv p := by
    rcases p with ⟨b, rest⟩
    apply Prod.ext
    · simp
    · funext v
      simp [v.property]

theorem embedOneQubit_eq_tensor {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    embedOneQubit u A = relabelGate (splitWire u).symm (TensorGate A 1) := by
  ext x y
  have he : (fun v : {v : V // v ≠ u} => x v) = (fun v : {v : V // v ≠ u} => y v) ↔
      ∀ v : V, v ≠ u → x v = y v := by
    constructor
    · intro h v hv
      exact congrFun h ⟨v, hv⟩
    · intro h
      funext v
      exact h v v.property
  simp only [embedOneQubit, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, splitWire, Equiv.coe_fn_mk, tensorGate_apply, Matrix.one_apply, he]
  split_ifs <;> simp

theorem embedOneQubit_unitary {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    embedOneQubit u A ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  rw [embedOneQubit_eq_tensor, relabelGate_mem_unitaryGroup]
  exact tensorGate_unitary hA (Submonoid.one_mem _)

theorem embedOneQubit_norm_error {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖embedOneQubit u A - embedOneQubit u B‖ = ‖A - B‖ := by
  rw [embedOneQubit_eq_tensor, embedOneQubit_eq_tensor, l2_norm_relabelGate_sub,
    (l2_tensor_ancilla_error (J := {v : V // v ≠ u} → Fin 2) A B).1]

theorem embedOneQubit_smul {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    embedOneQubit u (c • A) = c • embedOneQubit u A := by
  ext x y
  simp only [embedOneQubit, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

def opcodeMatrix (g : OneQubitOpcode) : Matrix (Fin 2) (Fin 2) ℂ :=
  relabelGate boolEquivFin2 (oneQubitMatrix g)

def oneWordMatrix : List OneQubitOpcode → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | g :: rest => oneWordMatrix rest * opcodeMatrix g

def onWire {n : ℕ} (w : Fin n) (codes : List OneQubitOpcode) : List (LocalGate n) :=
  codes.map (fun g => .inl (g, w))

theorem oneWordMatrix_unitary (codes : List OneQubitOpcode) :
    oneWordMatrix codes ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  induction codes with
  | nil => exact Submonoid.one_mem _
  | cons g rest ih =>
    exact mul_mem ih ((relabelGate_mem_unitaryGroup _ _).mpr (oneQubitMatrix_unitary g))

theorem run_onWire {n : ℕ} (w : Fin n) (codes : List OneQubitOpcode)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) :
    Run 1 (fixedCircuit (onWire w codes)) ψ = ApplyGate (embedOneQubit w (oneWordMatrix codes)) ψ := by
  induction codes generalizing ψ with
  | nil => simp [onWire, fixedCircuit_eq_map, oneWordMatrix]
  | cons g rest ih =>
    simp only [onWire, List.map_cons, fixedCircuit_eq_map, List.map_cons, run_gate]
    simp only [onWire, fixedCircuit_eq_map] at ih
    rw [ih, ← applyGate_mul, localMatrix_oneQubit, embedOneQubit_mul_same]
    rfl

/-- A local numerical macro together with a concrete finite opcode word.
No approximation proof or computational-cost certificate is stored in the data. -/
structure OneMacro (n : ℕ) where
  wire : Fin n
  target : Matrix (Fin 2) (Fin 2) ℂ
  codes : List OneQubitOpcode
  phase : ℂ

abbrev Macro (n : ℕ) := Sum (OneMacro n) {p : Fin n × Fin n // p.1 ≠ p.2}

def compiledWord {n : ℕ} : Macro n → List (LocalGate n)
  | .inl m => onWire m.wire m.codes
  | .inr p => [.inr p]

def targetMatrix {n : ℕ} : Macro n → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
  | .inl m => embedOneQubit m.wire m.target
  | .inr p => localMatrix (.inr p)

def compiledMatrix {n : ℕ} : Macro n → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
  | .inl m => embedOneQubit m.wire (oneWordMatrix m.codes)
  | .inr p => localMatrix (.inr p)

def phase {n : ℕ} : Macro n → ℂ
  | .inl m => m.phase
  | .inr _ => 1

def error {n : ℕ} : Macro n → ℝ
  | .inl m => ‖oneWordMatrix m.codes - m.phase • m.target‖
  | .inr _ => 0

def Legal {n : ℕ} : Macro n → Prop
  | .inl m => m.target ∈ Matrix.unitaryGroup (Fin 2) ℂ
  | .inr _ => True

theorem localMatrix_mem_unitary {n : ℕ} (g : LocalGate n) :
    localMatrix g ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  have h := fixedCircuit_unitary [g]
  rw [fixedCircuit_eq_map] at h
  exact h _ (by simp)

theorem compiledMatrix_unitary {n : ℕ} (m : Macro n) :
    compiledMatrix m ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  cases m with
  | inl m => exact embedOneQubit_unitary _ _ (oneWordMatrix_unitary _)
  | inr p => exact localMatrix_mem_unitary _

theorem targetMatrix_unitary {n : ℕ} (m : Macro n) (hm : Legal m) :
    targetMatrix m ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  cases m with
  | inl m => exact embedOneQubit_unitary _ _ hm
  | inr p => exact localMatrix_mem_unitary _

theorem compiledMatrix_error {n : ℕ} (m : Macro n) :
    ‖compiledMatrix m - phase m • targetMatrix m‖ = error m := by
  cases m with
  | inl m =>
    change ‖embedOneQubit m.wire (oneWordMatrix m.codes) - m.phase • embedOneQubit m.wire m.target‖ = _
    rw [← embedOneQubit_smul, embedOneQubit_norm_error]
    rfl
  | inr p => simp [compiledMatrix, targetMatrix, phase, error]

theorem run_compiledWord {n : ℕ} (m : Macro n) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) :
    Run 1 (fixedCircuit (compiledWord m)) ψ = ApplyGate (compiledMatrix m) ψ := by
  cases m with
  | inl m => exact run_onWire _ _ _
  | inr p => simp [compiledWord, compiledMatrix, fixedCircuit_eq_map]

def operation {M I : Type*} [Fintype I] [DecidableEq I]
    (f : M → Matrix I I ℂ) : List M → Matrix I I ℂ
  | [] => 1
  | m :: rest => operation f rest * f m

theorem operation_unitary {M I : Type*} [Fintype I] [DecidableEq I]
    (f : M → Matrix I I ℂ) (steps : List M)
    (hf : ∀ m ∈ steps, f m ∈ Matrix.unitaryGroup I ℂ) :
    operation f steps ∈ Matrix.unitaryGroup I ℂ := by
  induction steps with
  | nil => exact Submonoid.one_mem _
  | cons m rest ih =>
    exact mul_mem (ih (fun s hs => hf s (List.mem_cons_of_mem _ hs))) (hf m (by simp))

theorem operation_eq_prod {M I : Type*} [Fintype I] [DecidableEq I]
    (f : M → Matrix I I ℂ) (steps : List M) : operation f steps = (steps.reverse.map f).prod := by
  induction steps with
  | nil => rfl
  | cons m rest ih => simp [operation, List.reverse_cons, ih]

theorem operation_phase {M I : Type*} [Fintype I] [DecidableEq I]
    (f : M → Matrix I I ℂ) (c : M → ℂ) (steps : List M) :
    operation (fun m => c m • f m) steps = (steps.map c).prod • operation f steps := by
  induction steps with
  | nil => simp [operation]
  | cons m rest ih =>
    simp only [operation, ih, List.map_cons, List.prod_cons,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]

def program {n : ℕ} (steps : List (Macro n)) : List (LocalGate n) := steps.flatMap compiledWord

def targetCircuit {n : ℕ} (steps : List (Macro n)) : Circuit (Fin n → Fin 2) :=
  steps.map (fun m => .gate (targetMatrix m))

theorem run_targetCircuit {n : ℕ} (steps : List (Macro n)) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) :
    Run 1 (targetCircuit steps) ψ = ApplyGate (operation targetMatrix steps) ψ := by
  induction steps generalizing ψ with
  | nil => simp [targetCircuit, operation]
  | cons m rest ih =>
    simp only [targetCircuit, List.map_cons, run_gate]
    change Run 1 (targetCircuit rest) (ApplyGate (targetMatrix m) ψ) = _
    rw [ih, ← applyGate_mul]
    rfl

theorem run_program {n : ℕ} (steps : List (Macro n)) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) :
    Run 1 (fixedCircuit (program steps)) ψ = ApplyGate (operation compiledMatrix steps) ψ := by
  induction steps generalizing ψ with
  | nil => simp [program, fixedCircuit_eq_map, operation]
  | cons m rest ih =>
    change Run 1 (fixedCircuit (compiledWord m ++ program rest)) ψ = _
    rw [fixedCircuit_run_append, ih, run_compiledWord, ← applyGate_mul]
    rfl


theorem program_operator_error {n : ℕ} (steps : List (Macro n))
    (hlegal : ∀ m ∈ steps, Legal m) (hphase : ∀ m ∈ steps, ‖phase m‖ = 1) :
    ‖operation compiledMatrix steps - (steps.map phase).prod • operation targetMatrix steps‖ ≤
      (steps.map error).sum := by
  rw [← operation_phase, operation_eq_prod, operation_eq_prod]
  have h := l2_norm_list_prod_sub_prod_le
    (steps.reverse.map (fun m => (compiledMatrix m, phase m • targetMatrix m))) (by
      intro p hp
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
      have hm' := List.mem_reverse.mp hm
      exact ⟨l2_norm_unitary_le_one (compiledMatrix_unitary m),
        l2_norm_unitary_le_one (smul_mem_unitaryGroup (hphase m hm')
          (targetMatrix_unitary m (hlegal m hm')))⟩)
  simp only [List.map_map, Function.comp_def, compiledMatrix_error] at h
  simpa only [List.map_reverse, List.sum_reverse] using h

theorem program_state_error {n : ℕ} (steps : List (Macro n))
    (hlegal : ∀ m ∈ steps, Legal m) (hphase : ∀ m ∈ steps, ‖phase m‖ = 1) :
    ‖(steps.map phase).prod‖ = 1 ∧
      ‖toEuclidean_fromVec (executeState (program steps) -
        (steps.map phase).prod • ApplyGate (operation targetMatrix steps) (Qatlib.Foundations.PureStateMath.Ket (fun _ => 0)))‖ ≤
          (steps.map error).sum := by
  constructor
  · induction steps with
    | nil => simp
    | cons m rest ih =>
      simp only [List.map_cons, List.prod_cons, norm_mul,
        hphase m (by simp), one_mul]
      exact ih (fun s hs => hlegal s (List.mem_cons_of_mem _ hs))
        (fun s hs => hphase s (List.mem_cons_of_mem _ hs))
  · rw [executeState, run_program]
    have he : ApplyGate (operation compiledMatrix steps) (Qatlib.Foundations.PureStateMath.Ket (fun _ => (0 : Fin 2))) -
        (steps.map phase).prod • ApplyGate (operation targetMatrix steps) (Qatlib.Foundations.PureStateMath.Ket (fun _ => 0)) =
        (operation compiledMatrix steps - (steps.map phase).prod • operation targetMatrix steps) *ᵥ
          Qatlib.Foundations.PureStateMath.Ket (fun _ => 0) := by
      simp only [ApplyGate, Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [he]
    have h := l2_norm_mulVec_fromVec_le
      (operation compiledMatrix steps - (steps.map phase).prod • operation targetMatrix steps)
      (Qatlib.Foundations.PureStateMath.Ket (fun _ => 0))
    rw [(normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket _), mul_one] at h
    exact h.trans (program_operator_error steps hlegal hphase)

def cost {n : ℕ} : Macro n → ℕ
  | .inl m => m.codes.length
  | .inr _ => 1

theorem program_counts {n : ℕ} (steps : List (Macro n)) :
    QueryCount (fixedCircuit (program steps)) = 0 ∧
      GateCount (fixedCircuit (program steps)) = (steps.map cost).sum := by
  have hl : (program steps).length = (steps.map cost).sum := by
    induction steps with
    | nil => rfl
    | cons m rest ih =>
      change (compiledWord m ++ program rest).length = _
      rw [List.length_append, ih]
      cases m <;> simp [compiledWord, cost, onWire]
  exact ⟨(fixedCircuit_counts _).1, (fixedCircuit_counts _).2.1.trans hl⟩

def oneCount {n : ℕ} : List (Macro n) → ℕ
  | [] => 0
  | .inl _ :: rest => oneCount rest + 1
  | .inr _ :: rest => oneCount rest

theorem program_error_le_oneCount {n : ℕ} (steps : List (Macro n)) (ζ : ℝ)
    (hε : ∀ m : OneMacro n, Sum.inl m ∈ steps → error (.inl m) ≤ ζ) :
    (steps.map error).sum ≤ (oneCount steps : ℝ) * ζ := by
  induction steps with
  | nil => simp [oneCount]
  | cons m rest ih =>
    have ht := ih (fun s hs => hε s (List.mem_cons_of_mem _ hs))
    cases m with
    | inl m =>
      have hh := hε m (by simp)
      simp only [List.map_cons, List.sum_cons, oneCount, Nat.cast_add, Nat.cast_one]
      linarith
    | inr p => simpa only [List.map_cons, List.sum_cons, error, zero_add, oneCount] using ht

/-- Whole-program density error for the exact compiled fixed word, from
local opcode-matrix errors alone. No per-output fidelity premise is supplied. -/
theorem program_traceNorm {n : ℕ} (steps : List (Macro n))
    (hlegal : ∀ m ∈ steps, Legal m) (hphase : ∀ m ∈ steps, ‖phase m‖ = 1) :
    (executeDensity (program steps)).PosSemidef ∧ Matrix.trace (executeDensity (program steps)) = 1 ∧
      (executeDensity (program steps) -
        outerProduct (ApplyGate (operation targetMatrix steps) (Qatlib.Foundations.PureStateMath.Ket (fun _ => 0)))).traceNorm ≤
          2 * (steps.map error).sum := by
  have hs := program_state_error steps hlegal hphase
  have hn := normalized_applyGate
    (operation_unitary targetMatrix steps (fun m hm => targetMatrix_unitary m (hlegal m hm)))
    (normalized_ket (fun _ => (0 : Fin 2)))
  have h := fixed_word_traceNorm (program steps) _ hn _ hs.1
  exact ⟨(executeDensity_physical _).1, (executeDensity_physical _).2,
    h.trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num))⟩

/-- A literal fair-bit mean of the actual flattened words. The only error
budget is a sum of the concrete single-qubit word errors; the global
amplitude bound is derived by execution and operator accumulation above. -/
theorem program_fair_mean_energy {n : ℕ} {E : Type*} [Fintype E]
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
        executeDensity (program (steps bits)))).re := by
  have h := fixed_words_fair_mean_energy w hw src dst hne b
    (fun bits => program (steps bits))
    (fun bits => ApplyGate (operation targetMatrix (steps bits)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => 0)))
    (fun bits => normalized_applyGate
      (operation_unitary targetMatrix (steps bits)
        (fun m hm => targetMatrix_unitary m (hlegal bits m hm))) (normalized_ket _))
    (fun bits => ((steps bits).map phase).prod)
    (fun bits => (program_state_error (steps bits) (hlegal bits) (hphase bits)).1) ε
    (fun bits => ((program_state_error (steps bits) (hlegal bits) (hphase bits)).2).trans (hbudget bits))
  simpa only [run_targetCircuit] using h

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
