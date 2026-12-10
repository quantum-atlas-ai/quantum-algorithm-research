import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountUnload
import QuantumAlgorithmResearchTests.CouplingCPGrandDAGScanRegression
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Full-type continuous-source consumers, a real controlled-phase middle,
and negative controls separating footprint from count preservation. The native
CCX read-only condition permits controls touched by its positive lowering. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPGrandDAGContinuous
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCounts
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators
private abbrev pre := Tests.CouplingCPGrandDAGScan.wordFixturePre
private noncomputable abbrev G := Tests.CouplingCPGrandDAGScan.wordFixtureGrand
private noncomputable abbrev P := Tests.CouplingCPGrandDAGScan.wordFixtureSlots

/-- Independently stated original-slot bit interface: the actual count graph
and literal middle word are the ONLY programs in this complete prefix. -/
example {B k L : ℕ} (hB : 0<B) (prob : GrandDAGBlock 2 (Fin (2*B)))
    (ratio : GrandDAGBlock 2 (Fin (2*B)))
    (e : Fin (1+(array (B:=B) 3 pre prob ratio k hB).nodes+OutputWidth 2 2 k) ↪ Fin L)
    (middle : List (NativeGate L)) (hm : MiddleFits (m:=1) (n:=(array (B:=B) 3 pre prob ratio k hB).nodes) (o:=OutputWidth 2 2 k) e middle)
    (hr : ReadOnlyCounts (array (B:=B) 3 pre prob ratio k hB) e middle) (bg : Reg L) (a : Fin 2) :
    ApplyGate (finiteCodeWordMatrix L
      (continuous (array (B:=B) 3 pre prob ratio k hB).graph (array (B:=B) 3 pre prob ratio k hB).out e middle))
      (Qatlib.Foundations.PureStateMath.Ket (initialState (array (B:=B) 3 pre prob ratio k hB) e bg (bits 1 a.val))) =
      ∑ z : Reg L, finiteCodeWordMatrix L (nativeLower middle) z
        (wireContextExtend e bg (booleanDAGInput 1 (array (B:=B) 3 pre prob ratio k hB).nodes
          (OutputWidth 2 2 k) (bits 1 a.val)
          (fun i => booleanWordEncode (k+1)
            (if h : (address (R:=2) (J:=2) (k:=k) i).1.1.val<3 then
              GrandNumericalFields.slotCount G P (fields (b:=1) (B:=B) 2 3 prob ratio) (2^k) a
                (⟨(address (R:=2) (J:=2) (k:=k) i).1.1.val,h⟩,(address (R:=2) (J:=2) (k:=k) i).1.2)
             else 0) (address (R:=2) (J:=2) (k:=k) i).2))) •
        Qatlib.Foundations.PureStateMath.Ket (initialState (array (B:=B) 3 pre prob ratio k hB) e z (bits 1 a.val)) := by
  have h := continuous_source (b:=1) (B:=B) (R:=2) (J:=2) G P pre prob ratio k hB
    Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_flag
    Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_raw e middle hm hr bg a
  unfold sourceLoadedState sourceOutput sourceCount at h
  simpa only [Bool.false_xor] using h

example {B k L : ℕ} (hB : 0<B) (prob : GrandDAGBlock 2 (Fin (2*B)))
    (ratio : GrandDAGBlock 2 (Fin (2*B)))
    (e : Fin (1+(array (B:=B) 3 pre prob ratio k hB).nodes+OutputWidth 2 2 k) ↪ Fin L)
    (middle : List (NativeGate L)) (hm : MiddleFits (m:=1) (n:=(array (B:=B) 3 pre prob ratio k hB).nodes) (o:=OutputWidth 2 2 k) e middle)
    (hr : ReadOnlyCounts (array (B:=B) 3 pre prob ratio k hB) e middle)
    (T : Type) [Fintype T] (bg : T → Reg L) (c : T → ℂ) (a : T → Fin 2) :
    ApplyGate (finiteCodeWordMatrix L
      (continuous (array (B:=B) 3 pre prob ratio k hB).graph (array (B:=B) 3 pre prob ratio k hB).out e middle))
      (∑ t, c t • Qatlib.Foundations.PureStateMath.Ket (initialState (array (B:=B) 3 pre prob ratio k hB) e (bg t) (bits 1 (a t).val))) =
      ∑ t, c t • (∑ z : Reg L, finiteCodeWordMatrix L (nativeLower middle) z
        (sourceLoadedState (b:=1) (B:=B) (R:=2) (J:=2) G P pre prob ratio k hB e (bg t) (a t)) •
        Qatlib.Foundations.PureStateMath.Ket (initialState (array (B:=B) 3 pre prob ratio k hB) e z (bits 1 (a t).val))) :=
  continuous_source_coherent (b:=1) (B:=B) (R:=2) (J:=2) G P pre prob ratio k hB
    Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_flag
    Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_raw e middle hm hr T bg c a

example {B k L : ℕ} (hB : 0<B) (prob : GrandDAGBlock 2 (Fin (2*B)))
    (ratio : GrandDAGBlock 2 (Fin (2*B)))
    (e : Fin (1+(array (B:=B) 3 pre prob ratio k hB).nodes+OutputWidth 2 2 k) ↪ Fin L)
    (middle : List (NativeGate L)) (hm : MiddleFits (m:=1) (n:=(array (B:=B) 3 pre prob ratio k hB).nodes) (o:=OutputWidth 2 2 k) e middle) :
    let a := array (B:=B) 3 pre prob ratio k hB
    finiteWordLegal L (continuous a.graph a.out e middle) = true ∧
      QueryCount (finiteCodeCircuit L (continuous a.graph a.out e middle)) = 0 ∧
      GateCount (finiteCodeCircuit L (continuous a.graph a.out e middle)) = (continuous a.graph a.out e middle).length ∧
      (continuous a.graph a.out e middle).length = (code 3 pre prob ratio k hB e).length+
        OutputWidth 2 2 k+(nativeLower middle).length ∧
      (continuous a.graph a.out e middle).length ≤ 30*a.nodes+2*OutputWidth 2 2 k+(nativeLower middle).length :=
  continuous_resources _ _ e middle hm

/-- No old bits; one true arithmetic node and one count target. One outside
bit plays the role of retained selector/failure information. -/
private def tiny : GrandDAGBlock 0 (Fin 1) := ⟨1,Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true),fun _ => 0⟩
private def place : Fin 2 ↪ Fin 3 := Fin.castAddEmb 1
private def phaseMiddle : List (NativeGate 3) := [.h 2,.cz 1 2]

private theorem phaseFits : MiddleFits (m:=0) (n:=1) (o:=1) place phaseMiddle := by
  simp [MiddleFits,phaseMiddle,nativeWires,place]
  decide
example : ReadOnlyCounts tiny place phaseMiddle := by
  simp [ReadOnlyCounts,phaseMiddle,middleWrites,countTarget,tiny,place]
  decide
/-- CCX controls are allowed despite transient control targets in lowering. -/
example : ReadOnlyCounts tiny place [.ccx 1 0 2] := by
  simp [ReadOnlyCounts,middleWrites,countTarget,tiny,place]
  decide
example : (nativeLower ([.ccx 1 0 2] : List (NativeGate 3))).length = 15 := by decide
/-- That CCX still accesses the arithmetic node and hence fails Fits. -/
example : ¬MiddleFits (m:=0) (n:=1) (o:=1) place [.ccx 1 0 2] := by
  simp [MiddleFits,nativeWires,place]
  decide

example : (continuous tiny.graph tiny.out place phaseMiddle).length=8 := by decide
example : finiteCodeWordMatrix 3 (continuous tiny.graph tiny.out place phaseMiddle) =
    (finiteCodeWordMatrix 3 (grandBooleanCode tiny.graph tiny.out place)).conjTranspose *
      finiteCodeWordMatrix 3 (nativeLower phaseMiddle) * finiteCodeWordMatrix 3 (grandBooleanCode tiny.graph tiny.out place) :=
  continuous_matrix tiny.graph tiny.out place phaseMiddle phaseFits

private theorem apply_sum {L : ℕ} {T : Type} [Fintype T]
    (U : Matrix (Reg L) (Reg L) ℂ) (v : T → Qatlib.Foundations.PureStateMath.QState (Reg L)) :
    ApplyGate U (∑ t, v t)=∑ t, ApplyGate U (v t) := by simp only [ApplyGate,Matrix.mulVec_sum]

/-- The continuous program keeps the conditional minus sign, while its count
and arithmetic wires clear exactly. It is not a successful-selector corner. -/
example : ApplyGate (finiteCodeWordMatrix 3 (continuous tiny.graph tiny.out place phaseMiddle))
    (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) =
      ∑ v : Bool, ((if v then (-1 : ℂ) else 1)*Hadamard v false) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update (fun _ : Fin 3 => false) 2 v) := by
  change ApplyGate (finiteCodeWordMatrix 3
    (nativeLower ([.x 0,.cx 0 1,.h 2,.cz 1 2,.cx 0 1,.x 0] : List (NativeGate 3)))) _ = _
  simp only [nativeLower_cons,nativeLower_nil,finiteWordMatrix_append,
    show finiteCodeWordMatrix 3 []=1 from rfl,applyGate_mul,applyGate_one,nativeGateCode,
    nativeX_action,nativeCX_action (0 : Fin 3) 1 (by decide),nativeH_action,
    apply_sum,reflectionApplyGate_smul,czCode_action (1 : Fin 3) 2 (by decide),
    smul_smul]
  apply Finset.sum_congr rfl
  intro v _
  cases v <;> simp [Function.update]
  all_goals congr 2; funext i; fin_cases i <;> rfl

/-- A write to count can pass the no-arithmetic-access check. It must be
rejected separately before claiming that unloading clears counts. -/
example : MiddleFits (m:=0) (n:=1) (o:=1) place [.x 1] ∧
    ¬ReadOnlyCounts tiny place [.x 1] := by
  constructor
  · simp [MiddleFits,nativeWires,place]
    decide
  · simp [ReadOnlyCounts,middleWrites,countTarget,tiny,place]
    decide
/-- Z on the arithmetic node preserves all basis bits yet violates Fits;
commuting it through compute would incorrectly erase a relative phase. -/
example : ¬MiddleFits (m:=0) (n:=1) (o:=1) place [.z 0] ∧
    ReadOnlyCounts tiny place [.z 0] := by
  constructor
  · simp [MiddleFits,nativeWires,place]
    decide
  · simp [ReadOnlyCounts,middleWrites]
/-- Concrete failing unload: the middle flips the count, and the real
continuous prefix leaves that target one, despite clearing arithmetic. -/
example : ApplyGate (finiteCodeWordMatrix 3 (continuous tiny.graph tiny.out place [.x 1]))
    (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) = Qatlib.Foundations.PureStateMath.Ket (Function.update (fun _ : Fin 3 => false) 1 true) := by
  change ApplyGate (finiteCodeWordMatrix 3
    (nativeLower ([.x 0,.cx 0 1,.x 1,.cx 0 1,.x 0] : List (NativeGate 3)))) _ = _
  simp only [nativeLower_cons,nativeLower_nil,finiteWordMatrix_append,
    show finiteCodeWordMatrix 3 []=1 from rfl,applyGate_mul,applyGate_one,nativeGateCode,
    nativeX_action,nativeCX_action (0 : Fin 3) 1 (by decide)]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Concrete failing commutation: a phase on live arithmetic changes the
complete state even though it preserves every classical bit. -/
example : ApplyGate (finiteCodeWordMatrix 3 (continuous tiny.graph tiny.out place [.z 0]))
    (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) = (-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin 3 => false) := by
  change ApplyGate (finiteCodeWordMatrix 3
    (nativeLower ([.x 0,.cx 0 1,.z 0,.cx 0 1,.x 0] : List (NativeGate 3)))) _ = _
  simp only [nativeLower_cons,nativeLower_nil,finiteWordMatrix_append,
    show finiteCodeWordMatrix 3 []=1 from rfl,applyGate_mul,applyGate_one,nativeGateCode,
    nativeX_action,nativeCX_action (0 : Fin 3) 1 (by decide),zCode_action,
    reflectionApplyGate_smul]
  simp only [Function.update_self,Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
  congr 2
  funext i
  fin_cases i <;> rfl
end Tests.CouplingCPGrandDAGContinuous
