import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.MultiKnownQubitControl
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-!
# Elementary external control of a complete Ritz gate word

Every original single-qubit gate is replaced by six elementary gates and every
original CNOT by fifteen. The physical placement retains arbitrary spectator
contents, including all material work and history flags. Euler extraction uses
the exact single-qubit primitive model; no finite-precision classical compiler
cost is asserted here.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ControlledGateList
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false

noncomputable def gateSteps {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L) :
    ReflectionGate a → List (ReflectionGate L)
  | .inl (t,U) => multiKnownPairSteps c (e t) (knownQubitAnglesOfUnitary U)
  | .inr (b,t) => toffoliLocalSteps c (e b) (e t)

noncomputable def steps {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (gs : List (ReflectionGate a)) : List (ReflectionGate L) :=
  gs.flatMap (gateSteps e c)

def singleCount {a : ℕ} : List (ReflectionGate a) → ℕ
  | [] => 0
  | .inl _ :: gs => 1+singleCount gs
  | .inr _ :: gs => singleCount gs

def cnotCount {a : ℕ} : List (ReflectionGate a) → ℕ
  | [] => 0
  | .inl _ :: gs => cnotCount gs
  | .inr _ :: gs => 1+cnotCount gs

theorem count_partition {a : ℕ} (gs : List (ReflectionGate a)) :
    singleCount gs+cnotCount gs=gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp only [singleCount,cnotCount,List.length_cons] <;> omega

theorem length_exact {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (gs : List (ReflectionGate a)) :
    (steps e c gs).length=6*singleCount gs+15*cnotCount gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨t,U⟩ | ⟨b,t⟩
    · simp only [steps,List.flatMap_cons,List.length_append,gateSteps,
        multiKnownPairSteps,List.length_cons,List.length_nil,singleCount,cnotCount] at *
      omega
    · simp only [steps,List.flatMap_cons,List.length_append,gateSteps,
        toffoliLocalSteps_length,singleCount,cnotCount] at *
      omega

theorem length_le {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (gs : List (ReflectionGate a)) : (steps e c gs).length ≤ 15*gs.length := by
  rw [length_exact]
  have h := count_partition gs
  omega

private theorem control_ne {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (i : Fin a) : c ≠ e i := by
  intro h; exact hc ⟨i,h.symm⟩

theorem gate_legal {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (g : ReflectionGate a) (hg : reflectionGateLegal g) :
    reflectionLegal (gateSteps e c g) := by
  rcases g with ⟨t,U⟩ | ⟨b,t⟩
  · exact multiKnownPairSteps_legal c (e t) (control_ne e c hc t) _
  · exact toffoliLocalSteps_legal c (e b) (e t)
      (control_ne e c hc b) (control_ne e c hc t) (fun h => hg (e.injective h))

theorem legal {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (gs : List (ReflectionGate a)) (hgs : reflectionLegal gs) :
    reflectionLegal (steps e c gs) := by
  intro g hg
  obtain ⟨f,hf,hg⟩ := List.mem_flatMap.mp hg
  exact gate_legal e c hc f (hgs f hf) g hg

private theorem gate_basis {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (s : Reg L) (g : ReflectionGate a)
    (hg : reflectionGateLegal g) (x : Reg a) :
    Run 1 (reflectionCompile (gateSteps e c g)) (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s x))=
      if s c then ApplyGate (reflectionGateMatrix (knownWireGateMap e g))
        (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s x)) else Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s x) := by
  have hout := (wire_context_extend a L e s).2.1 x c hc
  rcases g with ⟨t,U⟩ | ⟨b,t⟩
  · have h := multiKnownPairSteps_action c (e t) (control_ne e c hc t)
      (knownQubitAnglesOfUnitary U) (wireContextExtend e s x)
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s x (e t)))
    rw [multiWireState_ket,hout,
      (knownQubitEuler_explicit_angles_cover_unitaries U hg).1] at h
    change Run 1 (reflectionCompile (multiKnownPairSteps c (e t)
      (knownQubitAnglesOfUnitary U))) _ = _
    cases hs : s c
    · simpa only [hs,Bool.false_eq_true,if_false,applyGate_one,multiWireState_ket] using h
    · simp only [hs,if_true] at h
      rw [←multiWireState_single,multiWireState_ket] at h
      simpa only [hs,if_true,knownWireGateMap,reflectionGateMatrix] using h
  · have h := (local_toffoli_fifteen_exact L c (e b) (e t)
      (control_ne e c hc b) (control_ne e c hc t)
      (fun h => hg (e.injective h))).2.2 (wireContextExtend e s x)
    rw [hout] at h
    change Run 1 (reflectionCompile (toffoliLocalSteps c (e b) (e t))) _ = _
    cases hs : s c
    · simpa only [hs,Bool.false_eq_true,if_false,Bool.false_and,Bool.xor_false,
        Function.update_eq_self] using h
    · simp only [if_true,knownWireGateMap,reflectionGateMatrix]
      rw [applyGate_cnotGate_ket L (e b) (e t) (fun he => hg (e.injective he))]
      simpa only [hs,Bool.true_and] using h

/-- One compiled controlled gate, with every spectator bit arbitrary. -/
theorem gate_action {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (s : Reg L) (g : ReflectionGate a)
    (hg : reflectionGateLegal g) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    Run 1 (reflectionCompile (gateSteps e c g)) (wireContextEmbed e s ψ)=
      wireContextEmbed e s (if s c then ApplyGate (reflectionGateMatrix g) ψ else ψ) := by
  have hm : ApplyGate (reflectionGateMatrix (knownWireGateMap e g)) (wireContextEmbed e s ψ)=
      wireContextEmbed e s (ApplyGate (reflectionGateMatrix g) ψ) := by
    have hh : reflectionLegal [g] := by
      intro f hf
      have he : f=g := List.mem_singleton.mp hf
      subst f
      exact hg
    simpa only [List.map_cons,List.map_nil,reflectionCompile,run_gate,run_nil] using
      wire_context_program a L e s [g] hh ψ
  cases hs : s c
  · simp only [wireContextEmbed,run_reflectionCompile_sum,run_reflectionCompile_smul,
      gate_basis e c hc s g hg,hs,Bool.false_eq_true,if_false]
  · simp only [if_true]
    rw [←hm]
    simp only [wireContextEmbed,run_reflectionCompile_sum,run_reflectionCompile_smul,
      gate_basis e c hc s g hg,hs,if_true,ApplyGate,Matrix.mulVec_sum,Matrix.mulVec_smul]

/-- The complete elementary list controls the original complete list. No data
or material work wire is assumed clean. -/
theorem action {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (s : Reg L) (gs : List (ReflectionGate a))
    (hgs : reflectionLegal gs) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    Run 1 (reflectionCompile (steps e c gs)) (wireContextEmbed e s ψ)=
      wireContextEmbed e s (if s c then Run 1 (reflectionCompile gs) ψ else ψ) := by
  induction gs generalizing ψ with
  | nil => simp [steps,reflectionCompile]
  | cons g gs ih =>
    have htail : reflectionLegal gs := fun f hf => hgs f (List.mem_cons_of_mem _ hf)
    rw [show steps e c (g::gs)=gateSteps e c g++steps e c gs by rfl,
      reflectionCompile_append,run_append,gate_action e c hc s g (hgs g List.mem_cons_self),
      ih htail]
    cases s c <;> simp only [Bool.false_eq_true,if_false,if_true,
      reflectionCompile,List.map_cons,run_gate]

/-- Finite coherent sums include controls entangled with data or spectators. -/
theorem action_family {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (gs : List (ReflectionGate a)) (hgs : reflectionLegal gs)
    (S : Type*) [Fintype S] (s : S → Reg L) (ψ : S → Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    Run 1 (reflectionCompile (steps e c gs)) (∑ t, wireContextEmbed e (s t) (ψ t))=
      ∑ t, wireContextEmbed e (s t)
        (if s t c then Run 1 (reflectionCompile gs) (ψ t) else ψ t) := by
  rw [run_reflectionCompile_sum]
  apply Finset.sum_congr rfl
  intro t _
  exact action e c hc (s t) gs hgs (ψ t)

/-- Literal action on every raw physical basis input, including dirty external
work. The true branch executes the old word on the bits actually read at `e`. -/
theorem raw_basis {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (gs : List (ReflectionGate a)) (hgs : reflectionLegal gs)
    (x : Reg L) :
    Run 1 (reflectionCompile (steps e c gs)) (Qatlib.Foundations.PureStateMath.Ket x)=
      if x c then wireContextEmbed e x
        (Run 1 (reflectionCompile gs) (Qatlib.Foundations.PureStateMath.Ket (fun i => x (e i)))) else Qatlib.Foundations.PureStateMath.Ket x := by
  have he : wireContextExtend e x (fun i => x (e i))=x := by
    funext j
    by_cases hj : ∃ i, e i=j
    · obtain ⟨i,rfl⟩ := hj
      exact (wire_context_extend a L e x).1 _ i
    · exact (wire_context_extend a L e x).2.1 _ j hj
  have h := action e c hc x gs hgs (Qatlib.Foundations.PureStateMath.Ket (fun i => x (e i)))
  rw [wire_context_ket,he] at h
  cases hx : x c <;> simpa only [hx,Bool.false_eq_true,if_false,if_true,
    wire_context_ket,he] using h

/-- Resources of that same physical word; the width is `L`, with no additional
ancilla beyond the supplied distinct external control. -/
theorem resources {a L : ℕ} (e : Fin a ↪ Fin L) (c : Fin L)
    (hc : ¬ ∃ i, e i=c) (gs : List (ReflectionGate a)) (hgs : reflectionLegal gs) :
    reflectionLegal (steps e c gs) ∧
      (steps e c gs).length=6*singleCount gs+15*cnotCount gs ∧
      (steps e c gs).length ≤ 15*gs.length ∧
      QueryCount (reflectionCompile (steps e c gs))=0 ∧
      GateCount (reflectionCompile (steps e c gs))=(steps e c gs).length ∧
      reflectionProgramMatrix (steps e c gs) ∈ Matrix.unitaryGroup (Reg L) ℂ := by
  exact ⟨legal e c hc gs hgs,length_exact e c gs,length_le e c gs,
    queryCount_reflectionCompile _,gateCount_reflectionCompile _,
    reflectionProgramMatrix_unitary _ (legal e c hc gs hgs)⟩

end QuantumAlgorithmResearch.RitzQuantumAccess.ControlledGateList
