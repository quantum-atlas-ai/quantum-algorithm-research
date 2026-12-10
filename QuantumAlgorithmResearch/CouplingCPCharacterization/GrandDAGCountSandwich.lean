import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountWord
import Qatlib.Concepts.CircuitImpl.MultiControl.CountGateMergers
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
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Continuous compute/copy/middle/unload on the actual count banks. Local
commutation is derived from emitted syntax, without a clean-node assumption.
The middle is data describing actual gates, not a desired output certificate. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

open scoped Classical BigOperators
namespace GrandDAGCounts

private theorem cnot_disjoint {L : ℕ} (a b c d : Fin L) (hab : a ≠ b) (hcd : c ≠ d)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    cnotGate L a b * cnotGate L c d = cnotGate L c d * cnotGate L a b := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro x
  change ApplyGate _ _ = ApplyGate _ _
  simp only [applyGate_mul,applyGate_cnotGate_ket L a b hab,applyGate_cnotGate_ket L c d hcd,
    Function.update_of_ne had,Function.update_of_ne hbd,
    Function.update_of_ne (Ne.symm hbc),Function.update_of_ne (Ne.symm hbd)]
  rw [Function.update_comm hbd]

private theorem reflection_disjoint {L : ℕ} (g h : ReflectionGate L)
    (hg : reflectionGateLegal g) (hh : reflectionGateLegal h)
    (hd : Disjoint (reflectionGateWires g) (reflectionGateWires h)) :
    reflectionGateMatrix g * reflectionGateMatrix h = reflectionGateMatrix h * reflectionGateMatrix g := by
  rcases g with ⟨a,U⟩ | ⟨a,b⟩
  · rcases h with ⟨c,V⟩ | ⟨c,d⟩
    · exact source_wireGate_commute a c (by simpa [reflectionGateWires] using hd) U V
    · have hav : a ≠ c ∧ a ≠ d := by simpa [reflectionGateWires] using hd
      exact (source_cnot_wireGate_commute c d a hh hav.1 hav.2 U).symm
  · rcases h with ⟨c,V⟩ | ⟨c,d⟩
    · have hav : c ≠ a ∧ c ≠ b := by
        simpa [reflectionGateWires] using hd.symm
      exact source_cnot_wireGate_commute a b c hg hav.1 hav.2 V
    · have he : (a ≠ c ∧ a ≠ d) ∧ b ≠ c ∧ b ≠ d := by
        simpa [reflectionGateWires,Finset.disjoint_left] using hd
      exact cnot_disjoint a b c d hg hh he.1.2 he.2.1 he.2.2

private theorem gate_table_disjoint {L : ℕ} (g : ReflectionGate L) (hs : List (ReflectionGate L))
    (hgl : reflectionGateLegal g) (hh : reflectionLegal hs)
    (hgd : ∀ h ∈ hs, Disjoint (reflectionGateWires g) (reflectionGateWires h)) :
    Commute (reflectionGateMatrix g) (reflectionProgramMatrix hs) := by
  induction hs with
  | nil => simp [reflectionProgramMatrix]
  | cons h hs ih =>
    apply Commute.mul_right
    · exact ih (fun q hq => hh q (by simp [hq])) (fun q hq => hgd q (by simp [hq]))
    · exact reflection_disjoint g h hgl (hh h (by simp)) (hgd h (by simp))

private theorem reflection_table_disjoint {L : ℕ} (gs hs : List (ReflectionGate L))
    (hg : reflectionLegal gs) (hh : reflectionLegal hs)
    (hd : ∀ g ∈ gs, ∀ h ∈ hs, Disjoint (reflectionGateWires g) (reflectionGateWires h)) :
    reflectionProgramMatrix gs * reflectionProgramMatrix hs =
      reflectionProgramMatrix hs * reflectionProgramMatrix gs := by
  induction gs with
  | nil => simp [reflectionProgramMatrix]
  | cons g gs ih =>
    exact (Commute.mul_left
      (ih (fun q hq => hg q (by simp [hq])) (fun q hq => hd q (by simp [hq])))
      (gate_table_disjoint g hs (hg g (by simp)) hh (hd g (by simp)))).eq

private theorem node_bound {t A : ℕ} (node : BooleanNode t) (ht : t < A) :
    ∀ q ∈ booleanNodeSteps node ht, ∀ w ∈ reflectionGateWires q, w.val ≤ t := by
  cases node with
  | constant v => cases v <;> simp [booleanNodeSteps,reflectionGateWires]
  | neg a => simp [booleanNodeSteps,reflectionGateWires,Nat.le_of_lt a.isLt]
  | xor a b => simp [booleanNodeSteps,reflectionGateWires,Nat.le_of_lt a.isLt,Nat.le_of_lt b.isLt]
  | conj a b =>
    by_cases hab : a=b
    · simp [booleanNodeSteps,hab,reflectionGateWires]
    · simp [booleanNodeSteps,hab,toffoliLocalSteps,reflectionGateWires,
        Nat.le_of_lt a.isLt,Nat.le_of_lt b.isLt]

private theorem compute_bound {m n A : ℕ} (g : BooleanDAG m n) (ha : m+n ≤ A) :
    ∀ q ∈ booleanDAGComputeInto g ha, ∀ w ∈ reflectionGateWires q, w.val < m+n := by
  induction g with
  | nil => simp [booleanDAGComputeInto]
  | @snoc n g node ih =>
    intro q hq w hw
    rcases List.mem_append.mp hq with hp | hn
    · have h := ih (by omega) q hp w hw
      omega
    · have h := node_bound node (show m+n < A by omega) q hn w hw
      omega

private theorem map_wires {A L : ℕ} (e : Fin A ↪ Fin L) (q : ReflectionGate A) (w : Fin L) :
    w ∈ reflectionGateWires (knownWireGateMap e q) ↔ ∃ v ∈ reflectionGateWires q, e v=w := by
  rcases q with ⟨a,U⟩ | ⟨a,b⟩ <;> simp [knownWireGateMap,reflectionGateWires,eq_comm]

/-- Pure computation touches only old inputs and node work, even when its
ambient injection also includes the later count-copy targets. -/
private theorem compute_commutes {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L)
    (middle : List (ReflectionGate L)) (hm : reflectionLegal middle)
    (ha : ∀ q ∈ middle, ∀ w ∈ reflectionGateWires q,
      ∀ i : Fin (m+n), w ≠ e (Fin.castLE (by omega) i)) :
    finiteCodeWordMatrix L (nativeLower (grandBooleanComputeNative e g (by omega))) *
        reflectionProgramMatrix middle =
      reflectionProgramMatrix middle *
        finiteCodeWordMatrix L (nativeLower (grandBooleanComputeNative e g (by omega))) := by
  rw [grandBooleanCompute_matrix]
  apply reflection_table_disjoint _ _ (knownWireMapList_legal e _ (fun q hq =>
    (boolean_dag_resources g out).1 q (by simp [booleanDAGSteps,booleanDAGCompute,hq]))) hm
  intro q hq t ht
  obtain ⟨q0,hq0,rfl⟩ := List.mem_map.mp hq
  apply Finset.disjoint_left.mpr
  intro w hw hwt
  obtain ⟨v,hv,rfl⟩ := (map_wires e q0 w).mp hw
  have hb := compute_bound g (show m+n ≤ m+n+o by omega) q0 hq0 v hv
  exact ha t ht (e v) hwt ⟨v.val,hb⟩ (congrArg e (Fin.ext rfl))
private noncomputable def middleTable {L : ℕ} : NativeGate L → List (ReflectionGate L)
  | .h t => [.inl (t,Hadamard)]
  | .x t => [.inl (t,PauliX)]
  | .z t => [.inl (t,PauliZ)]
  | .cx a t => [.inr (a,t)]
  | .cz a t => [.inl (t,Hadamard),.inr (a,t),.inl (t,Hadamard)]
  | .ccx a b t => toffoliLocalSteps a b t

private theorem middleTable_matrix {L : ℕ} (g : NativeGate L) (hd : (nativeWires g).Nodup) :
    finiteCodeWordMatrix L (nativeGateCode g) = reflectionProgramMatrix (middleTable g) := by
  cases g with
  | h t => simp [middleTable,nativeGateCode,finite_phase_word_cons,finiteCodeMatrix,t.isLt,
      reflectionProgramMatrix,reflectionGateMatrix,show finiteCodeWordMatrix L [] = 1 from rfl]
  | x t => simp [middleTable,nativeGateCode,finite_phase_word_cons,finiteCodeMatrix,t.isLt,
      reflectionProgramMatrix,reflectionGateMatrix,show finiteCodeWordMatrix L [] = 1 from rfl]
  | z t => simp [middleTable,nativeGateCode,zCode_matrix,reflectionProgramMatrix,reflectionGateMatrix]
  | cx a t =>
    have hat : a.val ≠ t.val := fun he => (by simpa [nativeWires] using hd : a ≠ t) (Fin.ext he)
    simp [middleTable,nativeGateCode,finite_phase_word_cons,finiteCodeMatrix,a.isLt,t.isLt,hat,
      reflectionProgramMatrix,reflectionGateMatrix,show finiteCodeWordMatrix L [] = 1 from rfl]
  | cz a t =>
    have hat : a.val ≠ t.val := fun he => (by simpa [nativeWires] using hd : a ≠ t) (Fin.ext he)
    simp [middleTable,nativeGateCode,czCode,finite_phase_word_cons,finiteCodeMatrix,a.isLt,t.isLt,hat,
      reflectionProgramMatrix,reflectionGateMatrix,show finiteCodeWordMatrix L [] = 1 from rfl,mul_assoc]
  | ccx a b t =>
    have hs : a ≠ b ∧ a ≠ t ∧ b ≠ t := by simpa [nativeWires,and_assoc] using hd
    apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
    intro x
    change ApplyGate _ _ = ApplyGate _ _
    simp only [nativeGateCode,middleTable]
    rw [← finite_phase_word_run,toffoliCode_circuit L a b t hs.1 hs.2.1 hs.2.2,
      run_reflectionCompile]

private theorem middleTable_legal {L : ℕ} (g : NativeGate L) (hd : (nativeWires g).Nodup) :
    reflectionLegal (middleTable g) := by
  cases g with
  | h t => simp [middleTable,reflectionLegal,reflectionGateLegal,hadamard_unitary]
  | x t => simp [middleTable,reflectionLegal,reflectionGateLegal,pauliX_unitary]
  | z t => simp [middleTable,reflectionLegal,reflectionGateLegal,pauliZ_unitary]
  | cx a t => simpa [middleTable,reflectionLegal,reflectionGateLegal] using (show a ≠ t by simpa [nativeWires] using hd)
  | cz a t =>
    have hat : a ≠ t := by simpa [nativeWires] using hd
    simp [middleTable,reflectionLegal,reflectionGateLegal,hadamard_unitary,hat]
  | ccx a b t =>
    have hs : a ≠ b ∧ a ≠ t ∧ b ≠ t := by simpa [nativeWires,and_assoc] using hd
    exact toffoliLocalSteps_legal a b t hs.1 hs.2.1 hs.2.2

private theorem middleTable_wires {L : ℕ} (g : NativeGate L) :
    ∀ q ∈ middleTable g, ∀ w ∈ reflectionGateWires q, w ∈ nativeWires g := by
  cases g <;> simp [middleTable,nativeWires,reflectionGateWires,toffoliLocalSteps]

private theorem middle_word {L : ℕ} (gs : List (NativeGate L))
    (hd : ∀ g ∈ gs, (nativeWires g).Nodup) :
    finiteCodeWordMatrix L (nativeLower gs) = reflectionProgramMatrix (gs.flatMap middleTable) ∧
      reflectionLegal (gs.flatMap middleTable) := by
  induction gs with
  | nil => simp [nativeLower,reflectionProgramMatrix,reflectionLegal,
      show finiteCodeWordMatrix L [] = 1 from rfl]
  | cons g gs ih =>
    obtain ⟨he,hl⟩ := ih (fun q hq => hd q (by simp [hq]))
    constructor
    · simp only [nativeLower_cons,finiteWordMatrix_append,List.flatMap_cons,reflectionProgramMatrix_append,
        middleTable_matrix g (hd g (by simp)),he]
    · intro q hq
      rcases List.mem_append.mp hq with hg | ht
      · exact middleTable_legal g (hd g (by simp)) q hg
      · exact hl q ht

/-- Decidable classical syntax conditions: legal native blocks, and no
access to old input/node wires. Count targets are intentionally permitted. -/
def MiddleFits {m n o L : ℕ} (e : Fin (m+n+o) ↪ Fin L) (middle : List (NativeGate L)) : Prop :=
  ∀ gate ∈ middle, (nativeWires gate).Nodup ∧
    ∀ w ∈ nativeWires gate, ∀ i : Fin (m+n), w ≠ e (Fin.castLE (by omega) i)

private theorem compute_commutes_native {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L)
    (middle : List (NativeGate L)) (hm : MiddleFits e middle) :
    Commute (finiteCodeWordMatrix L (nativeLower (grandBooleanComputeNative e g (by omega))))
      (finiteCodeWordMatrix L (nativeLower middle)) := by
  obtain ⟨he,hl⟩ := middle_word middle (fun q hq => (hm q hq).1)
  rw [he]
  apply compute_commutes g out e _ hl
  intro q hq w hw i
  obtain ⟨gate,hgate,hqg⟩ := List.mem_flatMap.mp hq
  exact (hm gate hgate).2 w (middleTable_wires gate q hqg w hw) i

/-- Actual shorter continuous word. Arithmetic work remains live across the
middle; inverse native CCX blocks are emitted with their full positive cost. -/
def continuous {m n o L : ℕ} (g : BooleanDAG m n) (out : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L) (middle : List (NativeGate L)) : List FiniteGateCode :=
  let c := grandBooleanComputeNative e g (by omega)
  let d := grandBooleanCopyNative e out
  nativeLower (c ++ d ++ middle ++ d.reverse ++ c.reverse)

private theorem reverse_matrix {L : ℕ} (gs : List (NativeGate L))
    (hd : ∀ g ∈ gs, (nativeWires g).Nodup) :
    finiteCodeWordMatrix L (nativeLower gs.reverse) = (finiteCodeWordMatrix L (nativeLower gs)).conjTranspose := by
  simpa only [← List.map_reverse,sharedLower_base] using
    sharedReverse_matrix (gs.map SharedGate.base) (by
      intro gate hg
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
      exact hd q hq)

/-- Complete physical matrix identity, including arbitrary dirty arithmetic,
count targets, TREE failures and outside reference coherences. No clean-work
or middle-output premise is used in this rearrangement. -/
theorem continuous_matrix {m n o L : ℕ} (g : BooleanDAG m n) (out : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L) (middle : List (NativeGate L)) (hm : MiddleFits e middle) :
    finiteCodeWordMatrix L (continuous g out e middle) =
      (finiteCodeWordMatrix L (grandBooleanCode g out e)).conjTranspose *
        finiteCodeWordMatrix L (nativeLower middle) * finiteCodeWordMatrix L (grandBooleanCode g out e) := by
  let c := grandBooleanComputeNative e g (by omega)
  let d := grandBooleanCopyNative e out
  have hc := grandBooleanCompute_legal g (show m+n ≤ m+n+o by omega) e
  have hd := grandBooleanCopy_legal e out
  let C := finiteCodeWordMatrix L (nativeLower c)
  let D := finiteCodeWordMatrix L (nativeLower d)
  let V := finiteCodeWordMatrix L (nativeLower middle)
  have hcu : C*C.conjTranspose=1 := by
    exact Matrix.mem_unitaryGroup_iff.mp
      (finite_code_word_determinant_invariant L _ ((nativeLower_legal_iff _).mpr hc)).1
  have hcv : C*V=V*C := compute_commutes_native g out e middle hm
  have hcancel : C*V*C.conjTranspose=V := by rw [hcv,mul_assoc,hcu,mul_one]
  have halgebra : (C.conjTranspose*D*C).conjTranspose*V*(C.conjTranspose*D*C) =
      C.conjTranspose*D.conjTranspose*V*D*C := by
    calc
      _ = C.conjTranspose*D.conjTranspose*(C*V*C.conjTranspose)*D*C := by
        simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,mul_assoc]
      _ = _ := by rw [hcancel]
  simpa only [continuous,grandBooleanCode,grandBooleanNative,nativeLower_append,
    finiteWordMatrix_append,reverse_matrix _ hc,reverse_matrix _ hd,mul_assoc] using halgebra.symm
private theorem reverse_length {L : ℕ} (gs : List (NativeGate L)) :
    (nativeLower gs.reverse).length = (nativeLower gs).length := by
  simpa only [← List.map_reverse,sharedLower_base] using
    sharedReverse_length (gs.map SharedGate.base)

/-- Costs are derived from the actual shorter list, not from matrix equality.
Both copies and both arithmetic directions are paid; the middle is untouched. -/
theorem continuous_resources {m n o L : ℕ} (g : BooleanDAG m n) (out : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L) (middle : List (NativeGate L)) (hm : MiddleFits e middle) :
    finiteWordLegal L (continuous g out e middle) = true ∧
      QueryCount (finiteCodeCircuit L (continuous g out e middle)) = 0 ∧
      GateCount (finiteCodeCircuit L (continuous g out e middle)) = (continuous g out e middle).length ∧
      (continuous g out e middle).length =
        (grandBooleanCode g out e).length+o+(nativeLower middle).length ∧
      (continuous g out e middle).length ≤ 30*n+2*o+(nativeLower middle).length := by
  have hc := grandBooleanCompute_legal g (show m+n ≤ m+n+o by omega) e
  have hd := grandBooleanCopy_legal e out
  have hlen : (nativeLower (grandBooleanCopyNative e out)).length=o := by
    simp [grandBooleanCopyNative,nativeLower,List.flatMap_map,nativeGateCode]
  have heq : (continuous g out e middle).length =
      (grandBooleanCode g out e).length+o+(nativeLower middle).length := by
    rw [grandBooleanCode_exact_length]
    simp only [continuous,nativeLower_append,List.length_append,reverse_length,hlen]
    omega
  refine ⟨?_,(finiteCodeCircuit_counts L _).1,(finiteCodeCircuit_counts L _).2,heq,?_⟩
  · apply (nativeLower_legal_iff _).mpr
    intro gate hgate
    simp only [List.mem_append,List.mem_reverse] at hgate
    rcases hgate with (((hg | hg) | hg) | hg) | hg
    · exact hc gate hg
    · exact hd gate hg
    · exact (hm gate hg).1
    · exact hd gate hg
    · exact hc gate hg
  · have hb := (grandBooleanCode_resources g out e).2.2.2
    omega
end GrandDAGCounts
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
