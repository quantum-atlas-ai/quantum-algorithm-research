import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountSandwich
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Full-amplitude action of the actual continuous count prefix. Read-only
count promises are syntactic at complete native blocks: the fifteen-gate CCX
may temporarily target its controls. No selector/failure outcome is discarded. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical BigOperators
namespace GrandDAGCounts

/-- Native logical writes, rather than transient targets of positive lowering.
Z/CZ preserve every basis bit while retaining their complete complex phase. -/
def middleWrites {L : ℕ} : NativeGate L → List (Fin L)
  | .h t | .x t | .cx _ t | .ccx _ _ t => [t]
  | .z _ | .cz _ _ => []

private theorem ket_off {L : ℕ} (w : Fin L) (x y : Reg L) (h : y w ≠ x w) : Qatlib.Foundations.PureStateMath.Ket x y=0 := by
  simp [Qatlib.Foundations.PureStateMath.Ket,show y ≠ x from fun he => h (congrFun he w)]

private theorem update_off {L : ℕ} (w t : Fin L) (hwt : w ≠ t)
    (x y : Reg L) (v : Bool) (h : y w ≠ x w) : Qatlib.Foundations.PureStateMath.Ket (Function.update x t v) y=0 := by
  apply ket_off w
  simpa only [Function.update_of_ne hwt] using h

private theorem native_readonly {L : ℕ} (gate : NativeGate L) (hd : (nativeWires gate).Nodup)
    (w : Fin L) (hw : w ∉ middleWrites gate) :
    PreservesBit w (finiteCodeWordMatrix L (nativeGateCode gate)) := by
  intro x y hxy
  rw [← native_matrix_ket_entry (finiteCodeWordMatrix L (nativeGateCode gate)) x y]
  cases gate with
  | h t =>
    have hwt : w ≠ t := by simpa [middleWrites] using hw
    rw [nativeGateCode,nativeH_action]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_eq_zero (fun v _ => by rw [update_off w t hwt x y v hxy,mul_zero])
  | x t =>
    have hwt : w ≠ t := by simpa [middleWrites] using hw
    rw [nativeGateCode,nativeX_action]
    exact update_off w t hwt x y _ hxy
  | z t =>
    rw [nativeGateCode,zCode_action]
    simp [Pi.smul_apply,ket_off w x y hxy]
  | cx a t =>
    have hat : a ≠ t := by simpa [nativeWires] using hd
    have hwt : w ≠ t := by simpa [middleWrites] using hw
    rw [nativeGateCode,nativeCX_action a t hat]
    exact update_off w t hwt x y _ hxy
  | cz a t =>
    have hat : a ≠ t := by simpa [nativeWires] using hd
    rw [nativeGateCode,czCode_action a t hat]
    simp [Pi.smul_apply,ket_off w x y hxy]
  | ccx a b t =>
    have hs : a ≠ b ∧ a ≠ t ∧ b ≠ t := by simpa [nativeWires,and_assoc] using hd
    have hwt : w ≠ t := by simpa [middleWrites] using hw
    rw [nativeGateCode,nativeToffoli_action a b t hs.1 hs.2.1 hs.2.2]
    exact update_off w t hwt x y _ hxy

private theorem writes_within {L : ℕ} (gate : NativeGate L) (w : Fin L)
    (hw : w ∈ middleWrites gate) : w ∈ nativeWires gate := by
  cases gate <;> simp_all [middleWrites,nativeWires]

private theorem readonly_word {L : ℕ} (middle : List (NativeGate L)) (w : Fin L)
    (hm : ∀ gate ∈ middle, (nativeWires gate).Nodup ∧ w ∉ middleWrites gate) :
    PreservesBit w (finiteCodeWordMatrix L (nativeLower middle)) := by
  induction middle with
  | nil =>
    intro x y hxy
    change (1 : Matrix (Reg L) (Reg L) ℂ) y x=0
    simp [show y ≠ x from fun h => hxy (congrFun h w)]
  | cons gate middle ih =>
    rw [nativeLower_cons,finiteWordMatrix_append]
    exact preservesBit_mul w _ _ (ih (fun q hq => hm q (by simp [hq])))
      (native_readonly gate (hm gate (by simp)).1 w (hm gate (by simp)).2)

variable {m o L : ℕ} (g : GrandDAGBlock m (Fin o))

def countTarget (e : Fin (m+g.nodes+o) ↪ Fin L) (j : Fin o) : Fin L :=
  e ⟨m+g.nodes+j.val,by have := j.isLt; omega⟩

/-- A checked classical property of middle syntax. Complete native CCX/CZ
blocks may read count controls; their decompositions remain fully paid. -/
def ReadOnlyCounts (e : Fin (m+g.nodes+o) ↪ Fin L) (middle : List (NativeGate L)) : Prop :=
  ∀ gate ∈ middle, ∀ j : Fin o, countTarget g e j ∉ middleWrites gate

private theorem preserves_count_frame (e : Fin (m+g.nodes+o) ↪ Fin L)
    (middle : List (NativeGate L)) (hm : MiddleFits e middle) (hr : ReadOnlyCounts g e middle)
    (i : Fin (m+g.nodes+o)) :
    PreservesBit (e i) (finiteCodeWordMatrix L (nativeLower middle)) := by
  apply readonly_word
  intro gate hgate
  refine ⟨(hm gate hgate).1,?_⟩
  by_cases hi : i.val < m+g.nodes
  · intro hw
    have he := (hm gate hgate).2 (e i) (writes_within gate (e i) hw) ⟨i.val,hi⟩
    exact he (congrArg e (Fin.ext rfl))
  · have hj : i.val-(m+g.nodes) < o := by have := i.isLt; omega
    have he : e i = countTarget g e ⟨i.val-(m+g.nodes),hj⟩ := by
      apply congrArg e
      apply Fin.ext
      dsimp
      omega
    rw [he]
    exact hr gate hgate _

noncomputable def initialState (e : Fin (m+g.nodes+o) ↪ Fin L) (bg : Reg L) (x : Reg m) : Reg L :=
  wireContextExtend e bg (booleanDAGInput m g.nodes o x (fun _ => false))

noncomputable def loadedState (e : Fin (m+g.nodes+o) ↪ Fin L) (bg : Reg L) (x : Reg m) : Reg L :=
  wireContextExtend e bg (booleanDAGInput m g.nodes o x (g.value x))

private theorem load_basis (e : Fin (m+g.nodes+o) ↪ Fin L) (bg : Reg L) (x : Reg m) :
    ApplyGate (finiteCodeWordMatrix L (grandBooleanCode g.graph g.out e)) (Qatlib.Foundations.PureStateMath.Ket (initialState g e bg x)) =
      Qatlib.Foundations.PureStateMath.Ket (loadedState g e bg x) := by
  have hv : booleanDAGOutput g.graph g.out x (fun _ => false) = g.value x := by
    funext j
    exact Bool.false_xor _
  simpa only [initialState,loadedState,hv]
    using grandBooleanCode_basis g.graph g.out e bg x (fun _ => false)

private theorem unload_basis (e : Fin (m+g.nodes+o) ↪ Fin L) (bg : Reg L) (x : Reg m) :
    ApplyGate (finiteCodeWordMatrix L (grandBooleanCode g.graph g.out e)).conjTranspose
      (Qatlib.Foundations.PureStateMath.Ket (loadedState g e bg x)) = Qatlib.Foundations.PureStateMath.Ket (initialState g e bg x) := by
  have h := congrArg
    (ApplyGate (finiteCodeWordMatrix L (grandBooleanCode g.graph g.out e)).conjTranspose)
    (load_basis g e bg x)
  have hu : (finiteCodeWordMatrix L (grandBooleanCode g.graph g.out e)).conjTranspose *
      finiteCodeWordMatrix L (grandBooleanCode g.graph g.out e) = 1 := by
    exact Matrix.mem_unitaryGroup_iff'.mp
      (finite_code_word_determinant_invariant L _ (grandBooleanCode_resources g.graph g.out e).1).1
  rw [← applyGate_mul,hu,applyGate_one] at h
  exact h.symm

/-- Every middle amplitude is retained, including failures/selectors and
arbitrary outside content. Old input is retained and both count/node banks
are exactly restored to zero. Read-only is derived from native syntax. -/
theorem continuous_action (e : Fin (m+g.nodes+o) ↪ Fin L) (middle : List (NativeGate L))
    (hm : MiddleFits e middle) (hr : ReadOnlyCounts g e middle) (bg : Reg L) (x : Reg m) :
    ApplyGate (finiteCodeWordMatrix L (continuous g.graph g.out e middle))
      (Qatlib.Foundations.PureStateMath.Ket (initialState g e bg x)) =
      ∑ z : Reg L, finiteCodeWordMatrix L (nativeLower middle) z (loadedState g e bg x) •
        Qatlib.Foundations.PureStateMath.Ket (initialState g e z x) := by
  rw [continuous_matrix g.graph g.out e middle hm]
  simp only [applyGate_mul,load_basis]
  have hexp : ApplyGate (finiteCodeWordMatrix L (nativeLower middle)) (Qatlib.Foundations.PureStateMath.Ket (loadedState g e bg x)) =
      ∑ z : Reg L, finiteCodeWordMatrix L (nativeLower middle) z (loadedState g e bg x) • Qatlib.Foundations.PureStateMath.Ket z := by
    rw [state_ket_expansion (ApplyGate (finiteCodeWordMatrix L (nativeLower middle))
      (Qatlib.Foundations.PureStateMath.Ket (loadedState g e bg x)))]
    simp only [native_matrix_ket_entry]
  rw [hexp]
  simp only [ApplyGate,Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : finiteCodeWordMatrix L (nativeLower middle) z (loadedState g e bg x) = 0
  · simp [hz]
  · have hb (i : Fin (m+g.nodes+o)) : z (e i) = loadedState g e bg x (e i) := by
      by_contra hn
      exact hz (preserves_count_frame g e middle hm hr i _ _ hn)
    have he : loadedState g e z x = z := by
      funext w
      by_cases hw : ∃ i, e i=w
      · obtain ⟨i,rfl⟩ := hw
        rw [loadedState,(wire_context_extend _ _ e z).1]
        rw [hb i,loadedState,(wire_context_extend _ _ e bg).1]
      · exact (wire_context_extend _ _ e z).2.1 _ w hw
    have hu := unload_basis g e z x
    rw [he] at hu
    exact congrArg (fun v => finiteCodeWordMatrix L (nativeLower middle) z (loadedState g e bg x) • v) hu
/-- Explicit bank values in every returned summand. -/
@[simp] theorem initialState_old (e : Fin (m+g.nodes+o) ↪ Fin L) (bg : Reg L) (x : Reg m) (i : Fin m) :
    initialState g e bg x (e ⟨i.val,by have := i.isLt; omega⟩) = x i := by
  rw [initialState,(wire_context_extend _ _ e bg).1]
  simp [booleanDAGInput,i.isLt]

@[simp] theorem initialState_node (e : Fin (m+g.nodes+o) ↪ Fin L) (bg : Reg L) (x : Reg m) (i : Fin g.nodes) :
    initialState g e bg x (e ⟨m+i.val,by have := i.isLt; omega⟩) = false := by
  rw [initialState,(wire_context_extend _ _ e bg).1]
  have hn : ¬m+i.val < m := by omega
  have hw : m+i.val < m+g.nodes := by have := i.isLt; omega
  simp [booleanDAGInput,hn,hw]

@[simp] theorem initialState_count (e : Fin (m+g.nodes+o) ↪ Fin L) (bg : Reg L) (x : Reg m) (j : Fin o) :
    initialState g e bg x (countTarget g e j) = false := by
  rw [countTarget,initialState,(wire_context_extend _ _ e bg).1]
  have hn : ¬m+g.nodes+j.val < m := by omega
  have hw : ¬m+g.nodes+j.val < m+g.nodes := by omega
  simp [booleanDAGInput,hn,hw]

variable {b B R J k n κ : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
variable (pre : GrandDAGScan.Preimage b R J)
variable (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
variable (k : ℕ) (hB : 0 < B)

/-- Actual original-source counts on physical targets. This does not assert
normalization or source coverage outside the encoded seed capacity. -/
noncomputable def sourceLoadedState
    (e : Wires κ pre prob ratio k hB ↪ Fin L) (bg : Reg L) (a : Fin n) : Reg L :=
  wireContextExtend e bg (booleanDAGInput b (array κ pre prob ratio k hB).nodes
    (OutputWidth R J k) (GrandDAGScan.bits b a.val)
    (sourceOutput κ prob ratio k G P a (fun _ => false)))

variable (hflag : ∀ a r j, pre.value (GrandDAGScan.sourcePreInput (b:=b) (R:=R) (J:=J) a r j) 0 =
  (P.lookup a r j).isSome)
variable (hraw : ∀ a r j x, P.lookup a r j = some x → ∀ i,
  pre.value (GrandDAGScan.sourcePreInput (b:=b) (R:=R) (J:=J) a r j) i.succ = GrandDAGScan.bits b x.val i)
include hflag hraw

private theorem loaded_source (e : Wires κ pre prob ratio k hB ↪ Fin L) (bg : Reg L) (a : Fin n) :
    loadedState (array κ pre prob ratio k hB) e bg (GrandDAGScan.bits b a.val) =
      sourceLoadedState G P pre prob ratio k hB e bg a := by
  have hv : (array κ pre prob ratio k hB).value (GrandDAGScan.bits b a.val) =
      sourceOutput κ prob ratio k G P a (fun _ => false) := by
    funext i
    have hi := congrFun (value_array_bits κ pre prob ratio k hB G P hflag hraw a (address i).1) (address i).2
    rw [index_address] at hi
    simpa only [sourceOutput,Bool.false_xor] using hi
  unfold loadedState sourceLoadedState
  rw [hv]

/-- Source-connected complete continuous word: numerical fields come from
actual primitives, middle data is retained literally, and every failure and
outside amplitude survives while all generated counts/nodes return to zero.
The only middle premises check its actual native syntax, not its output. -/
theorem continuous_source (e : Wires κ pre prob ratio k hB ↪ Fin L)
    (middle : List (NativeGate L)) (hm : MiddleFits e middle)
    (hr : ReadOnlyCounts (array κ pre prob ratio k hB) e middle) (bg : Reg L) (a : Fin n) :
    ApplyGate (finiteCodeWordMatrix L
      (continuous (array κ pre prob ratio k hB).graph (array κ pre prob ratio k hB).out e middle))
      (Qatlib.Foundations.PureStateMath.Ket (initialState (array κ pre prob ratio k hB) e bg (GrandDAGScan.bits b a.val))) =
      ∑ z : Reg L, finiteCodeWordMatrix L (nativeLower middle) z
          (sourceLoadedState G P pre prob ratio k hB e bg a) •
        Qatlib.Foundations.PureStateMath.Ket (initialState (array κ pre prob ratio k hB) e z (GrandDAGScan.bits b a.val)) := by
  rw [← loaded_source G P pre prob ratio k hB hflag hraw e bg a]
  exact continuous_action (array κ pre prob ratio k hB) e middle hm hr bg _

/-- Arbitrary complex coherent source/outside families, on the same actual
continuous word. No successful corner, density assumption or reference-size
factor occurs; every returned term has zero node/count banks. -/
theorem continuous_source_coherent (e : Wires κ pre prob ratio k hB ↪ Fin L)
    (middle : List (NativeGate L)) (hm : MiddleFits e middle)
    (hr : ReadOnlyCounts (array κ pre prob ratio k hB) e middle)
    (T : Type) [Fintype T] (bg : T → Reg L) (amplitude : T → ℂ) (a : T → Fin n) :
    ApplyGate (finiteCodeWordMatrix L
      (continuous (array κ pre prob ratio k hB).graph (array κ pre prob ratio k hB).out e middle))
      (∑ t, amplitude t • Qatlib.Foundations.PureStateMath.Ket (initialState (array κ pre prob ratio k hB) e (bg t) (GrandDAGScan.bits b (a t).val))) =
      ∑ t, amplitude t • (∑ z : Reg L, finiteCodeWordMatrix L (nativeLower middle) z
          (sourceLoadedState G P pre prob ratio k hB e (bg t) (a t)) •
        Qatlib.Foundations.PureStateMath.Ket (initialState (array κ pre prob ratio k hB) e z (GrandDAGScan.bits b (a t).val))) := by
  simp only [ApplyGate,Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (fun v => amplitude t • v)
    (continuous_source G P pre prob ratio k hB hflag hraw e middle hm hr (bg t) (a t))
end GrandDAGCounts
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
