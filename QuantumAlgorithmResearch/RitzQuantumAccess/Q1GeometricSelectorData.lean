import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ControlledHistorySelection
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GeometricCoinPrefix
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-!
# Actual physical word for the geometric paid-power selector

There are `d+1` independent coin blocks and `d` retained history flags.
History step `j` is controlled by prefix `q_(j+1)`; `q_0` is not a control.
The all-success prefix `q_(d+1)` flips a fresh retained rejection flag.
Both directions of coin preparation and prefix production are paid.
The success-corner identification is proved separately for this same word.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.GeometricSelector
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

abbrev B {W : ℕ} (p : BooleanDAGWord W 1) (d : ℕ) := PaidFilterHistoryStep.width p d
abbrev P (d b : ℕ) := GeometricCoinPrefix.program (d+1) b
abbrev K (d b : ℕ) := (d+1)*b+(P d b).nodes+(d+1+1)
abbrev width {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) := B p d+K d b+1

def dataWires {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    Fin (B p d) ↪ Fin (width p d b) :=
  ⟨fun i => ⟨i.val,by have := i.isLt; dsimp only [width]; omega⟩,
    by intro i j h; exact Fin.ext (congrArg (fun z : Fin (width p d b) => z.val) h)⟩

def prefixWires {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    Fin (K d b) ↪ Fin (width p d b) :=
  ⟨fun i => ⟨B p d+i.val,by have := i.isLt; dsimp only [width]; omega⟩,
    by intro i j h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv; omega⟩

def coinWire {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) (j : Fin ((d+1)*b)) :
    Fin (width p d b) :=
  prefixWires p d b ⟨j.val,by have := j.isLt; dsimp only [K]; omega⟩

def outputWire {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) (j : Fin (d+1+1)) :
    Fin (width p d b) :=
  prefixWires p d b ⟨(d+1)*b+(P d b).nodes+j.val,by
    have := j.isLt; dsimp only [K]; omega⟩

def controlWire {W d : ℕ} (p : BooleanDAGWord W 1) (b : ℕ) (j : Fin d) :
    Fin (width p d b) :=
  outputWire p d b ⟨j.val+1,by have := j.isLt; omega⟩

def omittedWire {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) : Fin (width p d b) :=
  outputWire p d b (Fin.last (d+1))

def rejectWire {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) : Fin (width p d b) :=
  Fin.last (B p d+K d b)

theorem controls_outside {W d : ℕ} (p : BooleanDAGWord W 1) (b : ℕ) (j : Fin d) :
    ¬ ∃ i, dataWires p d b i=controlWire p b j := by
  rintro ⟨i,he⟩
  have hv := congrArg Fin.val he
  have hi := i.isLt
  dsimp only [dataWires,controlWire,outputWire,prefixWires,Function.Embedding.coeFn_mk] at hv
  omega

theorem omitted_ne_reject {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    omittedWire p d b≠rejectWire p d b := by
  intro he
  have hv := congrArg Fin.val he
  dsimp only [omittedWire,outputWire,prefixWires,rejectWire,K,
    Function.Embedding.coeFn_mk,Fin.val_last] at hv
  omega

noncomputable def coinSteps {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    List (ReflectionGate (width p d b)) :=
  (List.finRange ((d+1)*b)).map (fun j => .inl (coinWire p d b j,Hadamard))

noncomputable def prefixSteps {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    List (ReflectionGate (width p d b)) :=
  (GeometricCoinPrefix.steps (d+1) b).map (knownWireGateMap (prefixWires p d b))

noncomputable def historySteps {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (d b : ℕ) : List (ReflectionGate (width p d b)) :=
  ControlledHistorySelection.steps p gs (dataWires p d b) (controlWire p b) (List.finRange d)

noncomputable def killSteps {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    List (ReflectionGate (width p d b)) :=
  [.inr (omittedWire p d b,rejectWire p d b)]

noncomputable def whole {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (d b : ℕ) : List (ReflectionGate (width p d b)) :=
  coinSteps p d b ++ prefixSteps p d b ++ historySteps p gs d b ++ killSteps p d b ++
    reflectionAdjoint (prefixSteps p d b) ++ reflectionAdjoint (coinSteps p d b)

theorem coin_resources {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    reflectionLegal (coinSteps p d b) ∧ (coinSteps p d b).length=(d+1)*b := by
  constructor
  · intro g hg
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
    exact hadamard_unitary
  · simp only [coinSteps,List.length_map,List.length_finRange]

theorem prefix_resources {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    reflectionLegal (prefixSteps p d b) ∧
      (prefixSteps p d b).length=(GeometricCoinPrefix.steps (d+1) b).length ∧
      (prefixSteps p d b).length≤30*(2+(d+1)*(3*b+2))+(d+1+1) := by
  have h := GeometricCoinPrefix.resources (d+1) b
  exact ⟨knownWireMapList_legal _ _ h.1,by simp only [prefixSteps,List.length_map],
    by simpa only [prefixSteps,List.length_map] using h.2.1⟩

theorem history_resources {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) (d b : ℕ) :
    reflectionLegal (historySteps p gs d b) ∧
      (historySteps p gs d b).length≤d*(15*(gs.length+(PaidFilterSquare.checkSteps p).length)) := by
  have h := ControlledHistorySelection.resources p gs hgs (dataWires p d b)
    (controlWire p b) (controls_outside p b) (List.finRange d)
  exact ⟨h.1,by simpa only [historySteps,List.length_finRange] using h.2.1⟩

theorem kill_legal {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    reflectionLegal (killSteps p d b) := by
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact omitted_ne_reject p d b

theorem whole_length {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (d b : ℕ) :
    (whole p gs d b).length=
      2*((d+1)*b)+2*(GeometricCoinPrefix.steps (d+1) b).length+
        (historySteps p gs d b).length+1 := by
  simp only [whole,List.length_append,reflectionAdjoint_length,killSteps,List.length_singleton,
    (coin_resources p d b).2,(prefix_resources p d b).2.1]
  omega

/-- Every physically present controlled round and both full predicate words
are charged. The omitted branch has its own one-gate rejection instruction. -/
theorem resources {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) (d b : ℕ) :
    reflectionLegal (whole p gs d b) ∧
      (whole p gs d b).length≤
        2*((d+1)*b)+2*(30*(2+(d+1)*(3*b+2))+(d+1+1))+
          d*(15*(gs.length+(PaidFilterSquare.checkSteps p).length))+1 ∧
      QueryCount (reflectionCompile (whole p gs d b))=0 ∧
      GateCount (reflectionCompile (whole p gs d b))=(whole p gs d b).length ∧
      reflectionProgramMatrix (whole p gs d b) ∈ Matrix.unitaryGroup (Reg (width p d b)) ℂ := by
  have hc := coin_resources p d b
  have hp := prefix_resources p d b
  have hh := history_resources p gs hgs d b
  have hl : reflectionLegal (whole p gs d b) := by
    simp only [whole,reflectionLegal_append]
    exact ⟨⟨⟨⟨⟨hc.1,hp.1⟩,hh.1⟩,kill_legal p d b⟩,
      reflectionAdjoint_legal _ hp.1⟩,reflectionAdjoint_legal _ hc.1⟩
  refine ⟨hl,?_,queryCount_reflectionCompile _,gateCount_reflectionCompile _,
    reflectionProgramMatrix_unitary _ hl⟩
  rw [whole_length]
  have hplen := (GeometricCoinPrefix.resources (d+1) b).2.1
  omega

theorem width_eq {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    width p d b=B p d+((d+1)*b+(2+(d+1)*(3*b+2))+(d+1+1))+1 := by
  dsimp only [width,K,P]
  rw [GeometricCoinPrefix.nodes]

end QuantumAlgorithmResearch.RitzQuantumAccess.GeometricSelector
