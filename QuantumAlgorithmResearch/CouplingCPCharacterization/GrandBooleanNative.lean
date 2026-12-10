import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedReflection
import Qatlib.Concepts.GateVocabulary.GateVocab.GateVocabulary
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
/-! # Native Boolean emitter used by the grand source frontend

Typed graphs preserve sharing and the actual X/CX/CCX emission order.
Literal source reification and classical graph-value contracts remain separate
from the full-register finite-code matrix bridges below.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 200000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators
private theorem emitted_x_basis {L : ℕ} (t : Fin L) (x : Reg L) :
    ApplyGate (wireGate L t PauliX) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!(x t))) := by
  rw [applyGate_wireGate_ket]
  cases ht : x t <;> simp [PauliX,permMatrix]

/-- Python emits X;CX, whereas Frozen emits CX;X. -/
private theorem actual_not_order {L : ℕ} (c t : Fin L) (hct : c ≠ t) :
    reflectionProgramMatrix [.inl (t,PauliX),.inr (c,t)] =
      reflectionProgramMatrix [.inr (c,t),.inl (t,PauliX)] := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro x
  change ApplyGate _ _ = ApplyGate _ _
  rw [← run_reflectionCompile, ← run_reflectionCompile]
  simp only [reflectionCompile,List.map_cons,List.map_nil,run_gate,run_nil,reflectionGateMatrix]
  rw [emitted_x_basis,applyGate_cnotGate_ket L c t hct,
    applyGate_cnotGate_ket L c t hct,emitted_x_basis]
  simp only [Function.update_self,Function.update_idem,Function.update_of_ne hct]
  congr 2
  cases hx : x t <;> cases hc : x c <;> rfl

/-- Native Boolean instructions in the actual emitter order, before lowering.
Repeated-control AND is a safe CNOT extension; raw Python ASTs must reject
that node or normalize it away before claiming literal correspondence. -/
def grandBooleanNodeNative {n A L : ℕ} (node : BooleanNode n) (h : n < A)
    (e : Fin A ↪ Fin L) : List (NativeGate L) :=
  let src := fun a : Fin n => e (Fin.castLE h.le a)
  let t := e ⟨n,h⟩
  match node with
  | .constant false => []
  | .constant true => [.x t]
  | .neg a => [.x t,.cx (src a) t]
  | .xor a b => [.cx (src a) t,.cx (src b) t]
  | .conj a b => if a=b then [.cx (src a) t] else [.ccx (src a) (src b) t]

private theorem fresh_ne {n A : ℕ} (h : n < A) (a : Fin n) :
    Fin.castLE h.le a ≠ (⟨n,h⟩ : Fin A) := by
  intro he
  have hv := congrArg Fin.val he
  have ha := a.isLt
  simp only [Fin.val_castLE] at hv
  omega

private theorem singleton_x {L : ℕ} (t : Fin L) :
    finiteCodeWordMatrix L [.x t.val] = wireGate L t PauliX := by
  simp [finite_phase_word_cons, finiteCodeMatrix, t.isLt,
    show finiteCodeWordMatrix L [] = 1 from rfl]

private theorem singleton_cx {L : ℕ} (c t : Fin L) (hct : c ≠ t) :
    finiteCodeWordMatrix L [.cx c.val t.val] = cnotGate L c t := by
  have hv : c.val ≠ t.val := fun h => hct (Fin.ext h)
  simp [finite_phase_word_cons, finiteCodeMatrix, c.isLt, t.isLt, hv,
    show finiteCodeWordMatrix L [] = 1 from rfl]

private theorem finite_pair (L : ℕ) (g h : FiniteGateCode) :
    finiteCodeWordMatrix L [g,h] = finiteCodeWordMatrix L [h]*finiteCodeWordMatrix L [g] :=
  finiteWordMatrix_append L [g] [h]

private theorem finite_toffoli {L : ℕ} (a b t : Fin L)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    finiteCodeWordMatrix L (toffoliCode a.val b.val t.val) =
      reflectionProgramMatrix (toffoliLocalSteps a b t) := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro x
  change ApplyGate _ _ = ApplyGate _ _
  rw [← finite_phase_word_run, toffoliCode_circuit L a b t hab hat hbt,
    run_reflectionCompile]

/-- Actual positive lowerings, including Python's NOT order, have the same
full-register matrix as the mapped Frozen node word. No clean input premise. -/
theorem grandBooleanNode_matrix {n A L : ℕ} (node : BooleanNode n) (h : n < A)
    (e : Fin A ↪ Fin L) :
    finiteCodeWordMatrix L (nativeLower (grandBooleanNodeNative node h e)) =
      reflectionProgramMatrix ((booleanNodeSteps node h).map (knownWireGateMap e)) := by
  classical
  have ht (a : Fin n) : e (Fin.castLE h.le a) ≠ e ⟨n,h⟩ :=
    fun he => fresh_ne h a (e.injective he)
  cases node with
  | constant b =>
    cases b <;> simp [grandBooleanNodeNative, nativeLower, nativeGateCode,
      booleanNodeSteps, knownWireGateMap, reflectionProgramMatrix, reflectionGateMatrix,
      singleton_x, show finiteCodeWordMatrix L [] = 1 from rfl]
  | neg a =>
    simpa [grandBooleanNodeNative, nativeLower, nativeGateCode, booleanNodeSteps,
      knownWireGateMap, reflectionProgramMatrix, reflectionGateMatrix, finite_pair,
      singleton_x, singleton_cx _ _ (ht a)] using
        actual_not_order (e (Fin.castLE h.le a)) (e ⟨n,h⟩) (ht a)
  | xor a b =>
    simp [grandBooleanNodeNative, nativeLower, nativeGateCode, booleanNodeSteps,
      knownWireGateMap, reflectionProgramMatrix, reflectionGateMatrix, finite_pair,
      singleton_cx _ _ (ht a), singleton_cx _ _ (ht b)]
  | conj a b =>
    by_cases hab : a=b
    · subst b
      simp [grandBooleanNodeNative, nativeLower, nativeGateCode, booleanNodeSteps,
        knownWireGateMap, reflectionProgramMatrix, reflectionGateMatrix, singleton_cx _ _ (ht a)]
    · have heab : e (Fin.castLE h.le a) ≠ e (Fin.castLE h.le b) := by
        intro he
        apply hab
        exact Fin.ext (by simpa using congrArg Fin.val (e.injective he))
      simpa [grandBooleanNodeNative, nativeLower, nativeGateCode, booleanNodeSteps, hab,
        toffoliLocalSteps, knownWireGateMap] using
          finite_toffoli (e (Fin.castLE h.le a)) (e (Fin.castLE h.le b)) (e ⟨n,h⟩) heab (ht a) (ht b)

theorem grandBooleanNode_legal {n A L : ℕ} (node : BooleanNode n) (h : n < A)
    (e : Fin A ↪ Fin L) :
    ∀ g ∈ grandBooleanNodeNative node h e, (nativeWires g).Nodup := by
  classical
  have ht (a : Fin n) : e (Fin.castLE h.le a) ≠ e ⟨n,h⟩ :=
    fun he => fresh_ne h a (e.injective he)
  cases node with
  | constant b => cases b <;> simp [grandBooleanNodeNative, nativeWires]
  | neg a => simp [grandBooleanNodeNative, nativeWires, ht a]
  | xor a b => simp [grandBooleanNodeNative, nativeWires, ht a, ht b]
  | conj a b =>
    by_cases hab : a=b
    · subst b; simp [grandBooleanNodeNative, nativeWires, ht a]
    · have heab : e (Fin.castLE h.le a) ≠ e (Fin.castLE h.le b) := by
        intro he
        apply hab
        exact Fin.ext (by simpa using congrArg Fin.val (e.injective he))
      simp [grandBooleanNodeNative, nativeWires, hab, heab, ht a, ht b]

/-- Append-based specification of the original literal topological word. -/
def grandBooleanComputeNativeLegacy {m A L : ℕ} (e : Fin A ↪ Fin L) :
    {n : ℕ} → BooleanDAG m n → (m+n ≤ A) → List (NativeGate L)
  | _, .nil, _ => []
  | _, .snoc g node, h =>
    grandBooleanComputeNativeLegacy e g (by omega) ++ grandBooleanNodeNative node (by omega) e

/-- Tail-position traversal, prepending only the current bounded node chunk.
The suffix invariant below fixes the complete original word, not just its
matrix or action on clean inputs. -/
def grandBooleanComputeNativeAcc {m A L : ℕ} (e : Fin A ↪ Fin L) :
    {n : ℕ} → BooleanDAG m n → (m+n ≤ A) → List (NativeGate L) → List (NativeGate L)
  | _, .nil, _, suffix => suffix
  | _, .snoc g node, h, suffix =>
    grandBooleanComputeNativeAcc e g (by omega)
      (grandBooleanNodeNative node (by omega) e ++ suffix)

theorem grandBooleanComputeNativeAcc_eq {m n A L : ℕ} (e : Fin A ↪ Fin L)
    (g : BooleanDAG m n) : ∀ (h : m+n ≤ A) (suffix : List (NativeGate L)),
    grandBooleanComputeNativeAcc e g h suffix =
      grandBooleanComputeNativeLegacy e g h ++ suffix := by
  induction g with
  | nil => intro h suffix; rfl
  | snoc g node ih =>
    intro h suffix
    simp only [grandBooleanComputeNativeAcc, grandBooleanComputeNativeLegacy]
    rw [ih]
    simp only [List.append_assoc]

/-- The actual emitter's topological compute order in a concrete wire injection.
The DAG includes its two constant nodes; no truth table is constructed.
The original recursive definition preserves its public equation declarations;
the proved compiler simplification below selects the accumulator at runtime. -/
def grandBooleanComputeNative {m A L : ℕ} (e : Fin A ↪ Fin L) :
    {n : ℕ} → BooleanDAG m n → (m+n ≤ A) → List (NativeGate L)
  | _, .nil, _ => []
  | _, .snoc g node, h =>
    grandBooleanComputeNative e g (by omega) ++ grandBooleanNodeNative node (by omega) e

def grandBooleanComputeNativeFast {m A L : ℕ} (e : Fin A ↪ Fin L)
    {n : ℕ} (g : BooleanDAG m n) (h : m+n ≤ A) : List (NativeGate L) :=
  grandBooleanComputeNativeAcc e g h []

theorem grandBooleanComputeNative_eq_legacy {m n A L : ℕ} (e : Fin A ↪ Fin L)
    (g : BooleanDAG m n) (h : m+n ≤ A) :
    grandBooleanComputeNative e g h = grandBooleanComputeNativeLegacy e g h := by
  induction g with
  | nil => rfl
  | snoc g node ih =>
    simp only [grandBooleanComputeNative, grandBooleanComputeNativeLegacy]
    rw [ih]

theorem grandBooleanComputeNativeFast_eq_legacy {m n A L : ℕ} (e : Fin A ↪ Fin L)
    (g : BooleanDAG m n) (h : m+n ≤ A) :
    grandBooleanComputeNativeFast e g h = grandBooleanComputeNativeLegacy e g h := by
  change grandBooleanComputeNativeAcc e g h [] = grandBooleanComputeNativeLegacy e g h
  simpa only [List.append_nil] using grandBooleanComputeNativeAcc_eq e g h []

theorem grandBooleanComputeNative_eq_fast {m n A L : ℕ} (e : Fin A ↪ Fin L)
    (g : BooleanDAG m n) (h : m+n ≤ A) :
    grandBooleanComputeNative e g h = grandBooleanComputeNativeFast e g h :=
  (grandBooleanComputeNative_eq_legacy e g h).trans
    (grandBooleanComputeNativeFast_eq_legacy e g h).symm

/-- Official compiler simplification justified by full function equality.
The original definition and its generated equation declarations remain intact. -/
@[csimp] theorem grandBooleanComputeNative_csimp :
    @grandBooleanComputeNative = @grandBooleanComputeNativeFast := by
  funext m A L e n g h
  exact grandBooleanComputeNative_eq_fast e g h

theorem grandBooleanComputeNative_nil {m A L : ℕ} (e : Fin A ↪ Fin L) (h : m+0 ≤ A) :
    grandBooleanComputeNative e (.nil : BooleanDAG m 0) h = [] := rfl

theorem grandBooleanComputeNative_snoc {m n A L : ℕ} (e : Fin A ↪ Fin L)
    (g : BooleanDAG m n) (node : BooleanNode (m+n)) (h : m+(n+1) ≤ A) :
    grandBooleanComputeNative e (.snoc g node) h =
      grandBooleanComputeNative e g (by omega) ++ grandBooleanNodeNative node (by omega) e := by
  simp only [grandBooleanComputeNative_eq_legacy, grandBooleanComputeNativeLegacy]

theorem grandBooleanNodeNative_length_le_two {n A L : ℕ} (node : BooleanNode n)
    (h : n < A) (e : Fin A ↪ Fin L) : (grandBooleanNodeNative node h e).length ≤ 2 := by
  cases node with
  | constant b => cases b <;> simp [grandBooleanNodeNative]
  | neg a => simp [grandBooleanNodeNative]
  | xor a b => simp [grandBooleanNodeNative]
  | conj a b => by_cases hab : a = b <;> simp [grandBooleanNodeNative, hab]

/-- Output sources may repeat. Output targets occupy distinct canonical wires,
which may be placed anywhere by the common injection. -/
def grandBooleanCopyNative {m n o L : ℕ} (e : Fin (m+n+o) ↪ Fin L)
    (out : Fin o → Fin (m+n)) : List (NativeGate L) :=
  (List.finRange o).map fun j => .cx (e (Fin.castLE (by omega) (out j)))
    (e ⟨m+n+j.val,by omega⟩)

def grandBooleanNative {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L) : List (NativeGate L) :=
  let compute := grandBooleanComputeNative e g (by omega)
  compute ++ grandBooleanCopyNative e out ++ compute.reverse

/-- The literal positive lowering of the actual native word, including the
re-emitted positive CCX table in the reversed native suffix. -/
def grandBooleanCode {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L) : List FiniteGateCode :=
  nativeLower (grandBooleanNative g out e)

/-- Original append-based full-word specification, including positive reverse. -/
def grandBooleanNativeLegacy {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L) : List (NativeGate L) :=
  let compute := grandBooleanComputeNativeLegacy e g (by omega)
  compute ++ grandBooleanCopyNative e out ++ compute.reverse

theorem grandBooleanNative_eq_legacy {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L) :
    grandBooleanNative g out e = grandBooleanNativeLegacy g out e := by
  simp only [grandBooleanNative, grandBooleanNativeLegacy, grandBooleanComputeNative_eq_legacy]

def grandBooleanCodeLegacy {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L) : List FiniteGateCode :=
  nativeLower (grandBooleanNativeLegacy g out e)

theorem grandBooleanCode_eq_legacy {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L) :
    grandBooleanCode g out e = grandBooleanCodeLegacy g out e := by
  simp only [grandBooleanCode, grandBooleanCodeLegacy, grandBooleanNative_eq_legacy]

theorem grandBooleanCompute_matrix {m n A L : ℕ} (g : BooleanDAG m n)
    (h : m+n ≤ A) (e : Fin A ↪ Fin L) :
    finiteCodeWordMatrix L (nativeLower (grandBooleanComputeNative e g h)) =
      reflectionProgramMatrix ((booleanDAGComputeInto g h).map (knownWireGateMap e)) := by
  induction g with
  | nil => rfl
  | snoc g node ih =>
    simp only [grandBooleanComputeNative_snoc, nativeLower_append, finiteWordMatrix_append,
      booleanDAGComputeInto, List.map_append, reflectionProgramMatrix_append]
    rw [ih, grandBooleanNode_matrix]

theorem grandBooleanCompute_legal {m n A L : ℕ} (g : BooleanDAG m n)
    (h : m+n ≤ A) (e : Fin A ↪ Fin L) :
    ∀ gate ∈ grandBooleanComputeNative e g h, (nativeWires gate).Nodup := by
  induction g with
  | nil =>
    intro gate hgate
    simp only [grandBooleanComputeNative_nil, List.not_mem_nil] at hgate
  | snoc g node ih =>
    simp only [grandBooleanComputeNative_snoc, List.mem_append, or_imp, forall_and]
    exact ⟨ih _, grandBooleanNode_legal node _ e⟩

private theorem copy_ne {m n o L : ℕ} (e : Fin (m+n+o) ↪ Fin L)
    (out : Fin o → Fin (m+n)) (j : Fin o) :
    e (Fin.castLE (by omega) (out j)) ≠ e ⟨m+n+j.val,by omega⟩ := by
  intro he
  have hv := congrArg Fin.val (e.injective he)
  have hj := (out j).isLt
  simp only [Fin.val_castLE] at hv
  omega

theorem grandBooleanCopy_legal {m n o L : ℕ} (e : Fin (m+n+o) ↪ Fin L)
    (out : Fin o → Fin (m+n)) :
    ∀ gate ∈ grandBooleanCopyNative e out, (nativeWires gate).Nodup := by
  intro gate hg
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
  simpa [nativeWires] using copy_ne e out j

theorem grandBooleanCopy_matrix {m n o L : ℕ} (e : Fin (m+n+o) ↪ Fin L)
    (out : Fin o → Fin (m+n)) :
    finiteCodeWordMatrix L (nativeLower (grandBooleanCopyNative e out)) =
      reflectionProgramMatrix ((booleanDAGCopy m n o out).map (knownWireGateMap e)) := by
  simp only [grandBooleanCopyNative, booleanDAGCopy, List.map_map]
  generalize List.finRange o = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons, nativeLower_cons, nativeGateCode, finiteWordMatrix_append,
      reflectionProgramMatrix, Function.comp_apply, knownWireGateMap, reflectionGateMatrix]
    rw [singleton_cx _ _ (copy_ne e out j), ih]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
