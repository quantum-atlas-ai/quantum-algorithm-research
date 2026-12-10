import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredCoherentError
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountProgram
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LinearCombination
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate
/-! A complete four-leaf registered tree layer. The actual sum/mux program
loads its guarded raw numerator/denominator into the actual three-call OAA,
then executes the paid source adjoint on all selector/target outputs. Bank,
prefix and reference coherence are covered by a derived joint Gram bound.
The same-bank two-depth consumer below executes a root, paid selector/target
transfers, and this child layer; it is not the general ordered MSB TREE. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredTree
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator

def frontWires (n k : ℕ) : Fin n ↪ Fin (n+k) :=
  ⟨Fin.castAdd k,Fin.castAdd_injective n k⟩

theorem code_legal {n k : ℕ} (g : FiniteGateCode) (hg : finiteCodeLegal n g=true) :
    finiteCodeLegal (n+k) g=true := by
  cases g <;> simp only [finiteCodeLegal,decide_eq_true_eq] at * <;> omega

theorem word_legal {n k : ℕ} (gs : List FiniteGateCode) (hg : finiteWordLegal n gs=true) :
    finiteWordLegal (n+k) gs=true := by
  apply List.all_eq_true.mpr
  intro g h
  exact code_legal g (List.all_eq_true.mp hg g h)

private theorem one_gate (n k : ℕ) (bg : Reg (n+k)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n))
    (j : Fin n) (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    ApplyGate (wireGate (n+k) ((frontWires n k) j) U) (wireContextEmbed (frontWires n k) bg ψ)=
      wireContextEmbed (frontWires n k) bg (ApplyGate (wireGate n j U) ψ) := by
  have h := wire_context_program n (n+k) (frontWires n k) bg [.inl (j,U)]
    (by intro g hg; simp only [List.mem_singleton] at hg; subst g; exact hU) ψ
  simpa only [reflectionCompile,List.map_cons,List.map_nil,Run,reflectionGateMatrix,knownWireGateMap] using h

private theorem cx_gate (n k : ℕ) (bg : Reg (n+k)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n))
    (c t : Fin n) (hct : c≠t) :
    ApplyGate (cnotGate (n+k) ((frontWires n k) c) ((frontWires n k) t)) (wireContextEmbed (frontWires n k) bg ψ)=
      wireContextEmbed (frontWires n k) bg (ApplyGate (cnotGate n c t) ψ) := by
  have h := wire_context_program n (n+k) (frontWires n k) bg [.inr (c,t)]
    (by intro g hg; simp only [List.mem_singleton] at hg; subst g; exact hct) ψ
  simpa only [reflectionCompile,List.map_cons,List.map_nil,Run,reflectionGateMatrix,knownWireGateMap] using h

theorem code_context (n k : ℕ) (g : FiniteGateCode) (hg : finiteCodeLegal n g=true)
    (bg : Reg (n+k)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ApplyGate (finiteCodeMatrix (n+k) g) (wireContextEmbed (frontWires n k) bg ψ)=
      wireContextEmbed (frontWires n k) bg (ApplyGate (finiteCodeMatrix n g) ψ) := by
  cases g with
  | h i =>
    have hi : i<n := by simpa [finiteCodeLegal] using hg
    have hk : i<n+k := by omega
    simpa only [finiteCodeMatrix, dif_pos hi, dif_pos hk, frontWires,
      Function.Embedding.coeFn_mk, Fin.castAdd, Fin.castLE] using
      one_gate n k bg ψ ⟨i,hi⟩ Hadamard hadamard_unitary
  | x i =>
    have hi : i<n := by simpa [finiteCodeLegal] using hg
    have hk : i<n+k := by omega
    simpa only [finiteCodeMatrix, dif_pos hi, dif_pos hk, frontWires,
      Function.Embedding.coeFn_mk, Fin.castAdd, Fin.castLE] using
      one_gate n k bg ψ ⟨i,hi⟩ PauliX pauliX_unitary
  | t i =>
    have hi : i<n := by simpa [finiteCodeLegal] using hg
    have hk : i<n+k := by omega
    simpa only [finiteCodeMatrix, dif_pos hi, dif_pos hk, frontWires,
      Function.Embedding.coeFn_mk, Fin.castAdd, Fin.castLE] using
      one_gate n k bg ψ ⟨i,hi⟩ tGate tGate_mem_unitary
  | tdg i =>
    have hi : i<n := by simpa [finiteCodeLegal] using hg
    have hk : i<n+k := by omega
    simpa only [finiteCodeMatrix, dif_pos hi, dif_pos hk, frontWires,
      Function.Embedding.coeFn_mk, Fin.castAdd, Fin.castLE] using
      one_gate n k bg ψ ⟨i,hi⟩ tGateAdj tGateAdj_mem_unitary
  | cx c t =>
    have hi : c<n ∧ t<n ∧ c≠t := by simpa [finiteCodeLegal] using hg
    have hk : c<n+k ∧ t<n+k ∧ c≠t := by omega
    have hct : (⟨c,hi.1⟩ : Fin n)≠⟨t,hi.2.1⟩ := fun h => hi.2.2 (congrArg Fin.val h)
    simpa only [finiteCodeMatrix, dif_pos hi, dif_pos hk, frontWires,
      Function.Embedding.coeFn_mk, Fin.castAdd, Fin.castLE] using
      cx_gate n k bg ψ ⟨c,hi.1⟩ ⟨t,hi.2.1⟩ hct

theorem word_context (n k : ℕ) (gs : List FiniteGateCode) (hg : finiteWordLegal n gs=true)
    (bg : Reg (n+k)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ApplyGate (finiteCodeWordMatrix (n+k) gs) (wireContextEmbed (frontWires n k) bg ψ)=
      wireContextEmbed (frontWires n k) bg (ApplyGate (finiteCodeWordMatrix n gs) ψ) := by
  simp only [← finite_phase_word_run]
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    have hh : finiteCodeLegal n g=true ∧ finiteWordLegal n gs=true := by
      simpa [finiteWordLegal] using hg
    simp only [finiteCodeCircuit,List.map_cons,run_gate]
    rw [code_context n k g hh.1 bg ψ]
    exact ih hh.2 _

-- Actual full RR word, retaining any external bank/frontWires in its background.
theorem full_context (w b k : ℕ) (hb : 0<b) (x : RegisteredFrame.LegalRaw w)
    (bg : Reg (RegisteredFrame.width w b hb+k)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg b × Bool)) :
    ApplyGate (finiteCodeWordMatrix (RegisteredFrame.width w b hb+k) (RegisteredFrame.full w b hb))
      (wireContextEmbed (frontWires (RegisteredFrame.width w b hb) k) bg
        (RegisteredFrame.columns w b hb x.val (fun _ => false) *ᵥ ψ)) =
      wireContextEmbed (frontWires (RegisteredFrame.width w b hb) k) bg
        (RegisteredFrame.columns w b hb x.val (fun _ => false) *ᵥ
          (RegisteredFrame.smallOAA b (RegisteredFrame.smallBlock b (RegisteredFrame.probability w x.val)) *ᵥ ψ)) := by
  rw [word_context _ _ _ (RegisteredFrame.full_resources w b hb).1]
  simp only [ApplyGate,Matrix.mulVec_mulVec,RegisteredFrame.full_columns w b hb x.val x.property.1 x.property.2]


open GrandDAGBlock GrandDAGCounts

def massWidth (c : ℕ) := c+2
def bankWidth (c : ℕ) := 4*c+1
inductive BankSignal (c : ℕ) where
  | raw (i : Fin (bankWidth c))
  | constant (v : Bool)
  | reg (r : Fin 6) (j : Fin (massWidth c))
  | nz
  deriving DecidableEq

def leafSlot (c : ℕ) (r : Fin 4) (j : Fin c) : Fin (bankWidth c) :=
  ⟨r.val*c+j.val,by have hr:=r.isLt; have hj:=j.isLt; have hrc : r.val*c≤3*c := Nat.mul_le_mul_right c (by omega); unfold bankWidth; omega⟩
def branchSlot (c : ℕ) : Fin (bankWidth c) := ⟨4*c,by unfold bankWidth; omega⟩
def leafBits (c : ℕ) (x : Reg (bankWidth c)) (r : Fin 4) : Reg (massWidth c) :=
  fun j => if h : j.val<c then x (leafSlot c r ⟨j.val,h⟩) else false
private def leafWire (c : ℕ) (r : Fin 4) : Fin (massWidth c) → BankSignal c :=
  fun j => if h : j.val<c then .raw (leafSlot c r ⟨j.val,h⟩) else .constant false
private def oneWire (c : ℕ) : Fin (massWidth c) → BankSignal c :=
  fun j => .constant (decide (j.val=0))
private def initialValue (c : ℕ) (x : Reg (bankWidth c)) : BankSignal c → Bool
  | .raw i => x i | .constant v => v | _ => false
private def initial (c : ℕ) : GrandDAGBlock (bankWidth c) (BankSignal c) :=
  let g := ((GrandDAGBlock.input (bankWidth c)).push (.constant false)).push (.constant true)
  g.select (fun s => match s with
    | .raw i => .inl (.inl i)
    | .constant false => .inl (.inr ())
    | .constant true => .inr ()
    | _ => .inl (.inr ()))
private theorem initial_value (c : ℕ) (x : Reg (bankWidth c)) :
    (initial c).value x=initialValue c x := by
  funext s
  cases s with
  | constant v => cases v <;> simp [initial,initialValue,Op.value]
  | _ => simp [initial,initialValue,Op.value]
private def putReg (c : ℕ) (r : Fin 6) : BankSignal c → Option (Fin (massWidth c))
  | .reg s j => if s=r then some j else none
  | _ => none
private def putNz (c : ℕ) : BankSignal c → Option Unit
  | .nz => some () | _ => none
private def addLow (c : ℕ) : GrandDAGBlock (2*massWidth c) (Fin (massWidth c)) :=
  ⟨5*massWidth c+1,booleanWordAdderDAG (massWidth c),fun j => booleanWordAdderSelect (massWidth c) j.castSucc⟩
private theorem addLow_value (c : ℕ) (a b : Reg (massWidth c)) :
    booleanWordLSBValue (massWidth c) ((addLow c).value (booleanWordAdderInput (massWidth c) a b))=
      (booleanWordLSBValue (massWidth c) a+booleanWordLSBValue (massWidth c) b)%2^(massWidth c) := by
  change booleanWordLSBValue (massWidth c)
    (booleanWordLow (massWidth c+1) (massWidth c) (by omega) (booleanWordAdderResult (massWidth c) a b))=_
  rw [boolean_word_low_value,boolean_word_adder_value]
private def steps (c : ℕ) : List (GrandDAGCounts.Step (BankSignal c)) := [
  .call (addLow c) (pair (massWidth c) (leafWire c 0) (leafWire c 1)) (putReg c 0),
  .call (addLow c) (pair (massWidth c) (leafWire c 2) (leafWire c 3)) (putReg c 1),
  .mux (.reg 1) (.reg 0) (.raw (branchSlot c)) (putReg c 2),
  .mux (leafWire c 3) (leafWire c 1) (.raw (branchSlot c)) (putReg c 3),
  .nonzero (.reg 2) (putNz c),
  .mux (.reg 3) (fun _ => .constant false) .nz (putReg c 4),
  .mux (.reg 2) (oneWire c) .nz (putReg c 5)]
def choose (c : ℕ) : GrandDAGBlock (bankWidth c) (Fin (2*massWidth c)) :=
  (run (initial c) (steps c)).select (pair (massWidth c) (.reg 4) (.reg 5))
private def parentBits (c : ℕ) (x : Reg (bankWidth c)) (r s : Fin 4) : Reg (massWidth c) :=
  (addLow c).value (booleanWordAdderInput (massWidth c) (leafBits c x r) (leafBits c x s))
def parent (c : ℕ) (x : Reg (bankWidth c)) : Reg (massWidth c) :=
  if x (branchSlot c) then parentBits c x 2 3 else parentBits c x 0 1
def right (c : ℕ) (x : Reg (bankWidth c)) : Reg (massWidth c) :=
  if x (branchSlot c) then leafBits c x 3 else leafBits c x 1
def numerator (c : ℕ) (x : Reg (bankWidth c)) : Reg (massWidth c) :=
  if booleanWordLSBValue (massWidth c) (parent c x)≠0 then right c x else fun _ => false
def denominator (c : ℕ) (x : Reg (bankWidth c)) : Reg (massWidth c) :=
  if booleanWordLSBValue (massWidth c) (parent c x)≠0 then parent c x else fun j => decide (j.val=0)
def returnedRaw (c : ℕ) (x : Reg (bankWidth c)) : Reg (2*massWidth c) :=
  booleanWordAdderInput (massWidth c) (numerator c x) (denominator c x)

private def bankState (c : ℕ) (x : Reg (bankWidth c))
    (f : Fin 6 → Reg (massWidth c)) (nz : Bool) : BankSignal c → Bool
  | .raw i => x i | .constant v => v | .reg r j => f r j | .nz => nz
private theorem initial_state (c : ℕ) (x : Reg (bankWidth c)) :
    initialValue c x=bankState c x (fun _ _ => false) false := by
  funext s; cases s <;> rfl
private theorem state_leaf (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 6 → Reg (massWidth c))
    (nz : Bool) (r : Fin 4) : bankState c x f nz ∘ leafWire c r=leafBits c x r := by
  funext j
  unfold Function.comp leafWire leafBits
  split_ifs <;> rfl
private theorem state_regs (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 6 → Reg (massWidth c))
    (nz : Bool) (r : Fin 6) : bankState c x f nz ∘ BankSignal.reg r=f r := rfl
private theorem state_zero (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 6 → Reg (massWidth c))
    (nz : Bool) : bankState c x f nz ∘ (fun _ : Fin (massWidth c) => .constant false)=(fun _ => false) := rfl
private theorem state_one (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 6 → Reg (massWidth c))
    (nz : Bool) : bankState c x f nz ∘ oneWire c=(fun j => decide (j.val=0)) := rfl
private theorem state_raw (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 6 → Reg (massWidth c))
    (nz : Bool) (i : Fin (bankWidth c)) : bankState c x f nz (.raw i)=x i := rfl
private theorem state_nz (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 6 → Reg (massWidth c))
    (nz : Bool) : bankState c x f nz .nz=nz := rfl
private theorem update_reg (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 6 → Reg (massWidth c))
    (nz : Bool) (r : Fin 6) (v : Reg (massWidth c)) :
    update (bankState c x f nz) v (putReg c r)=bankState c x (Function.update f r v) nz := by
  funext s
  cases s with
  | reg t j => by_cases ht : t=r <;> simp [update,putReg,bankState,ht,Function.update]
  | _ => rfl
private theorem update_nz (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 6 → Reg (massWidth c))
    (nz : Bool) (v : Unit → Bool) :
    update (bankState c x f nz) v (putNz c)=bankState c x f (v ()) := by
  funext s; cases s <;> rfl

theorem choose_value (c : ℕ) (x : Reg (bankWidth c)) : (choose c).value x=returnedRaw c x := by
  simp only [choose,GrandDAGBlock.value_select,value_run,initial_value,initial_state,
    steps,eval,GrandDAGCounts.Step.eval,pair_map,state_leaf,state_regs,state_raw,state_nz,
    state_zero,state_one,update_reg,update_nz]
  simp [returnedRaw,numerator,denominator,parent,right,parentBits,Function.update]

theorem choose_nodes (c : ℕ) : (choose c).nodes=32*massWidth c+8 := by
  simp [choose,nodes_run,initial,steps,GrandDAGCounts.Step.nodeCost,addLow,GrandDAGBlock.input]
  omega

theorem leaf_value (c : ℕ) (x : Reg (bankWidth c)) (r : Fin 4) :
    booleanWordLSBValue (massWidth c) (leafBits c x r)=
      booleanWordLSBValue c (fun j => x (leafSlot c r j)) := by
  rw [boolean_word_lsb_value]
  change (∑ i : Fin (c+2), (if leafBits c x r i then 1 else 0)*2^i.val)=_
  rw [Fin.sum_univ_add,boolean_word_lsb_value]
  have hn (j : Fin 2) : ¬c+j.val<c := by omega
  simp [leafBits,Fin.val_natAdd,hn]

theorem leaf_lt (c : ℕ) (x : Reg (bankWidth c)) (r : Fin 4) :
    booleanWordLSBValue (massWidth c) (leafBits c x r)<2^c := by
  rw [leaf_value]
  exact (bitVecEquiv c (fun j => x (leafSlot c r (Fin.rev j)))).isLt

theorem parent_value (c : ℕ) (x : Reg (bankWidth c)) (r s : Fin 4) :
    booleanWordLSBValue (massWidth c) (parentBits c x r s)=
      booleanWordLSBValue (massWidth c) (leafBits c x r)+
      booleanWordLSBValue (massWidth c) (leafBits c x s) := by
  rw [parentBits,addLow_value,Nat.mod_eq_of_lt]
  have hr:=leaf_lt c x r
  have hs:=leaf_lt c x s
  simp only [massWidth,pow_add,Nat.reducePow] at hr hs ⊢
  omega

theorem right_le_parent (c : ℕ) (x : Reg (bankWidth c)) :
    booleanWordLSBValue (massWidth c) (right c x)≤booleanWordLSBValue (massWidth c) (parent c x) := by
  unfold right parent
  split_ifs <;> rw [parent_value] <;> omega

theorem zero_value (c : ℕ) : booleanWordLSBValue (massWidth c) (fun _ => false)=0 := by
  simp [boolean_word_lsb_value]
theorem one_value (c : ℕ) : booleanWordLSBValue (massWidth c) (fun j => decide (j.val=0))=1 := by
  rw [boolean_word_lsb_value]
  rw [Finset.sum_eq_single (⟨0,by unfold massWidth; omega⟩ : Fin (massWidth c))]
  · simp
  · intro j _ hj
    have hn : j.val≠0 := fun he => hj (Fin.ext he)
    simp [hn]
  · simp

theorem returned_legal (c : ℕ) (x : Reg (bankWidth c)) :
    0<booleanWordLSBValue (massWidth c) (booleanWordAdderRight (massWidth c) (returnedRaw c x)) ∧
    booleanWordLSBValue (massWidth c) (booleanWordAdderLeft (massWidth c) (returnedRaw c x))≤
      booleanWordLSBValue (massWidth c) (booleanWordAdderRight (massWidth c) (returnedRaw c x)) := by
  have hl : booleanWordAdderLeft (massWidth c) (returnedRaw c x)=numerator c x := by
    funext j; simp [returnedRaw,booleanWordAdderLeft,booleanWordAdderInput,j.isLt]
  have hr : booleanWordAdderRight (massWidth c) (returnedRaw c x)=denominator c x := by
    funext j; simp [returnedRaw,booleanWordAdderRight,booleanWordAdderInput]
  rw [hl,hr]
  unfold numerator denominator
  split_ifs with h
  · exact ⟨by omega,right_le_parent c x⟩
  · simp only [zero_value,one_value]; omega



attribute [local irreducible] choose RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

def coreWidth (c b : ℕ) (hb : 0<b) := RegisteredFrame.width (massWidth c) b hb
def tailWidth (c : ℕ) := bankWidth c+(choose c).nodes
def width (c b : ℕ) (hb : 0<b) := coreWidth c b hb+tailWidth c
private theorem raw_le (c b : ℕ) (hb : 0<b) : 2*massWidth c≤coreWidth c b hb := by
  unfold coreWidth RegisteredFrame.width RegisteredFrame.sourceSize
  omega
private def join {n k : ℕ} (s : Reg n) (t : Reg k) : Reg (n+k) := (regAppendEquiv n k).symm (s,t)
private theorem join_left {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin n) :
    join s t (i.castAdd k)=s i := by
  change ((regAppendEquiv n k) ((regAppendEquiv n k).symm (s,t))).1 i=_
  rw [Equiv.apply_symm_apply]
private theorem join_right {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin k) :
    join s t (Fin.natAdd n i)=t i := by
  change ((regAppendEquiv n k) ((regAppendEquiv n k).symm (s,t))).2 i=_
  rw [Equiv.apply_symm_apply]
private def tail (c : ℕ) (x : Reg (bankWidth c)) : Reg (tailWidth c) :=
  booleanDAGInput (bankWidth c) (choose c).nodes 0 x (fun _ => false)
def frame (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) : Reg (width c b hb) :=
  join (RegisteredFrame.pack (massWidth c) b hb r (fun _ => false) y t) (tail c x)
private theorem frame_left (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) (i : Fin (coreWidth c b hb)) :
    frame c b hb x r y t (i.castAdd (tailWidth c))=RegisteredFrame.pack (massWidth c) b hb r (fun _ => false) y t i :=
  join_left _ _ i
private theorem frame_right (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) (i : Fin (tailWidth c)) :
    frame c b hb x r y t (Fin.natAdd (coreWidth c b hb) i)=tail c x i := join_right _ _ i

theorem front_extend (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) (s : Reg (coreWidth c b hb)) :
    wireContextExtend (frontWires (coreWidth c b hb) (tailWidth c)) (frame c b hb x r y t) s=
      join s (tail c x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change wireContextExtend (frontWires (coreWidth c b hb) (tailWidth c)) _ s
      ((frontWires (coreWidth c b hb) (tailWidth c)) j)=_
    rw [(wire_context_extend _ _ _ _).1,join_left]
  · have hn : ¬∃ a, (frontWires (coreWidth c b hb) (tailWidth c)) a=Fin.natAdd (coreWidth c b hb) j := by
      rintro ⟨a,ha⟩
      have he:=congrArg Fin.val ha
      have hi:=a.isLt
      change a.val=coreWidth c b hb+j.val at he
      omega
    rw [(wire_context_extend _ _ _ _).2.1 s _ hn,frame_right,join_right]

private def chooseIndex (c b : ℕ) (hb : 0<b) (i : Fin (tailWidth c+2*massWidth c)) : ℕ :=
  if i.val<tailWidth c then coreWidth c b hb+i.val else i.val-tailWidth c

def chooseEmbedding (c b : ℕ) (hb : 0<b) :
    Fin (tailWidth c+2*massWidth c) ↪ Fin (width c b hb) :=
  ⟨fun i => ⟨chooseIndex c b hb i,by
    have hi:=i.isLt
    have hr:=raw_le c b hb
    unfold chooseIndex width
    split_ifs <;> omega⟩,by
    intro i j he
    have hv:=congrArg Fin.val he
    change chooseIndex c b hb i=chooseIndex c b hb j at hv
    have hi:=i.isLt
    have hj:=j.isLt
    have hr:=raw_le c b hb
    unfold chooseIndex at hv
    split_ifs at hv
    all_goals apply Fin.ext; omega⟩


private theorem pack_outside (w b : ℕ) (hb : 0<b) (r r' : Reg (2*w))
    (y : Reg b) (t : Bool) (i : Fin (RegisteredFrame.width w b hb)) (hi : 2*w ≤ i.val) :
    RegisteredFrame.pack w b hb r (fun _ => false) y t i=
      RegisteredFrame.pack w b hb r' (fun _ => false) y t i := by
  change (if h : i.val<RegisteredFrame.sourceSize w b hb then _ else _)=
    (if h : i.val<RegisteredFrame.sourceSize w b hb then _ else _)
  split_ifs with hs
  · change booleanDAGInput (2*w) (RegisteredFrame.scratch w b hb) (RegisteredArithmetic.outputWidth b)
      r (fun _ => false) ⟨i.val,hs⟩=booleanDAGInput _ _ _ r' _ ⟨i.val,hs⟩
    have hn : ¬i.val<2*w := by omega
    simp [booleanDAGInput,hn]
  · rfl

private theorem dag_output (m n o : ℕ) (x : Reg m) (y : Reg o) (j : Fin o) :
    booleanDAGInput m n o x y (Fin.natAdd (m+n) j)=y j := by
  have hn : ¬ (m+n+j.val < m) := by omega
  simp [booleanDAGInput,hn]

private theorem dag_prefix (m n o : ℕ) (x : Reg m) (y : Reg o) (i : Fin (m+n)) :
    booleanDAGInput m n o x y (i.castAdd o)=booleanDAGInput m n 0 x (fun _ => false) i := by
  simp only [booleanDAGInput,Fin.val_castAdd]
  split_ifs with h1 h2
  · rfl
  · rfl
  · have hi:=i.isLt; omega

-- The actual choose graph output bank is exactly the RR raw prefix.
theorem choose_extend (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r r' : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) :
    wireContextExtend (chooseEmbedding c b hb) (frame c b hb x r y t)
      (booleanDAGInput (bankWidth c) (choose c).nodes (2*massWidth c) x r')=
      frame c b hb x r' y t := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · by_cases hj : j.val<2*massWidth c
    · let a : Fin (2*massWidth c) := ⟨j.val,hj⟩
      have he : (chooseEmbedding c b hb) (Fin.natAdd (tailWidth c) a)=j.castAdd (tailWidth c) := by
        apply Fin.ext
        have hn : ¬tailWidth c+a.val<tailWidth c := by omega
        simp [chooseEmbedding,chooseIndex,hn,a]
      rw [← he,(wire_context_extend _ _ _ _).1]
      change booleanDAGInput (bankWidth c) (choose c).nodes (2*massWidth c) x r'
        (Fin.natAdd (bankWidth c+(choose c).nodes) a)=_
      rw [dag_output,he,frame_left]
      have hr : RegisteredFrame.rawSlot (massWidth c) b hb a=j := by apply Fin.ext; rfl
      rw [← hr,RegisteredFrame.pack_raw]
    · have hn : ¬∃ a, (chooseEmbedding c b hb) a=j.castAdd (tailWidth c) := by
        rintro ⟨a,ha⟩
        have he:=congrArg Fin.val ha
        have hi:=a.isLt
        have hj':=j.isLt
        change chooseIndex c b hb a=j.val at he
        unfold chooseIndex at he
        split_ifs at he <;> omega
      rw [(wire_context_extend _ _ _ _).2.1 _ _ hn,frame_left,frame_left]
      exact pack_outside _ _ hb r r' y t j (by omega)
  · have he : (chooseEmbedding c b hb) (j.castAdd (2*massWidth c))=Fin.natAdd (coreWidth c b hb) j := by
      apply Fin.ext
      simp [chooseEmbedding,chooseIndex,j.isLt]
    rw [← he,(wire_context_extend _ _ _ _).1]
    change booleanDAGInput (bankWidth c) (choose c).nodes (2*massWidth c) x r'
      (j.castAdd (2*massWidth c))=_
    calc
      _=booleanDAGInput (bankWidth c) (choose c).nodes 0 x (fun _ => false) j :=
        dag_prefix (bankWidth c) (choose c).nodes (2*massWidth c) x r' j
      _=_ := by rw [he,frame_right]; rfl



def load (c b : ℕ) (hb : 0<b) : List FiniteGateCode :=
  grandBooleanCode (choose c).graph (choose c).out (chooseEmbedding c b hb)

theorem load_resources (c b : ℕ) (hb : 0<b) :
    finiteWordLegal (width c b hb) (load c b hb)=true ∧
      QueryCount (finiteCodeCircuit (width c b hb) (load c b hb))=0 ∧
      GateCount (finiteCodeCircuit (width c b hb) (load c b hb))=(load c b hb).length ∧
      (load c b hb).length≤30*(32*massWidth c+8)+2*massWidth c := by
  have h := grandBooleanCode_resources (choose c).graph (choose c).out (chooseEmbedding c b hb)
  simpa only [← choose_nodes c, load] using h

theorem choose_basis (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (load c b hb)) (Qatlib.Foundations.PureStateMath.Ket (frame c b hb x r y t))=
      Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun j => r j ^^ returnedRaw c x j) y t) := by
  have h := grandBooleanCode_basis (choose c).graph (choose c).out (chooseEmbedding c b hb)
    (frame c b hb x r y t) x r
  have ho : booleanDAGOutput (choose c).graph (choose c).out x r=(fun j => r j ^^ returnedRaw c x j) := by
    funext j
    change (r j ^^ (choose c).value x j)=_
    rw [choose_value]
  have hi := congrArg (fun z => ApplyGate (finiteCodeWordMatrix (width c b hb) (load c b hb)) (Qatlib.Foundations.PureStateMath.Ket z))
    (choose_extend c b hb x r r y t)
  have he := congrArg Qatlib.Foundations.PureStateMath.Ket (choose_extend c b hb x r (booleanDAGOutput (choose c).graph (choose c).out x r) y t)
  exact hi.symm.trans (h.trans (he.trans (congrArg (fun z => Qatlib.Foundations.PureStateMath.Ket (frame c b hb x z y t)) ho)))

theorem source_load (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (load c b hb))
      (Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _ => false) y t))=Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (returnedRaw c x) y t) := by
  simpa only [Bool.false_xor] using choose_basis c b hb x (fun _ => false) y t

theorem source_unload (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (finiteWordAdjoint (load c b hb)))
      (Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (returnedRaw c x) y t))=Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _ => false) y t) := by
  have hl:=(load_resources c b hb).1
  have hu : (finiteCodeWordMatrix (width c b hb) (load c b hb)).conjTranspose*
      finiteCodeWordMatrix (width c b hb) (load c b hb)=1 :=
    Matrix.mem_unitaryGroup_iff'.mp (finite_code_word_determinant_invariant _ _ hl).1
  have h := congrArg (ApplyGate (finiteCodeWordMatrix (width c b hb) (load c b hb)).conjTranspose)
    (source_load c b hb x y t)
  change ApplyGate (finiteCodeWordMatrix (width c b hb) (load c b hb)).conjTranspose
    (ApplyGate (finiteCodeWordMatrix (width c b hb) (load c b hb))
      (Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _ => false) y t)))=_ at h
  rw [← applyGate_mul,hu,applyGate_one] at h
  rw [finiteWordMatrix_adjoint (width c b hb) (load c b hb) hl]
  exact h.symm

noncomputable def columns (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c)) :
    Matrix (Reg (width c b hb)) (Reg b × Bool) ℂ :=
  fun s v => if s=frame c b hb x r v.1 v.2 then 1 else 0

theorem columns_ket (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c)) (v : Reg b × Bool) :
    columns c b hb x r *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket (frame c b hb x r v.1 v.2) := by
  funext s
  simp [columns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

private theorem context_sum {n k : ℕ} {I : Type} [Fintype I] (bg : Reg (n+k)) (ψ : I → Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    wireContextEmbed (frontWires n k) bg (∑ i, ψ i)=∑ i, wireContextEmbed (frontWires n k) bg (ψ i) := by
  simp only [wireContextEmbed,Finset.sum_apply,Finset.sum_smul]
  exact Finset.sum_comm
private theorem context_smul {n k : ℕ} (bg : Reg (n+k)) (a : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    wireContextEmbed (frontWires n k) bg (a • ψ)=a • wireContextEmbed (frontWires n k) bg ψ := by
  simp [wireContextEmbed,Finset.smul_sum,smul_smul]

private theorem context_column (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (v : Reg b × Bool) :
    wireContextEmbed (frontWires (coreWidth c b hb) (tailWidth c))
      (frame c b hb x (fun _ => false) (fun _ => false) false)
      (RegisteredFrame.columns (massWidth c) b hb r (fun _ => false) *ᵥ Qatlib.Foundations.PureStateMath.Ket v)=Qatlib.Foundations.PureStateMath.Ket (frame c b hb x r v.1 v.2) := by
  calc
    _=wireContextEmbed (frontWires (coreWidth c b hb) (tailWidth c))
        (frame c b hb x (fun _ => false) (fun _ => false) false)
        (Qatlib.Foundations.PureStateMath.Ket (RegisteredFrame.pack (massWidth c) b hb r (fun _ => false) v.1 v.2)) :=
      congrArg _ (RegisteredFrame.columns_ket (massWidth c) b hb r (fun _ => false) v)
    _=_ := by rw [wire_context_ket,front_extend]; rfl

theorem context_columns (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg b × Bool)) :
    wireContextEmbed (frontWires (coreWidth c b hb) (tailWidth c))
      (frame c b hb x (fun _ => false) (fun _ => false) false)
      (RegisteredFrame.columns (massWidth c) b hb r (fun _ => false) *ᵥ ψ)=columns c b hb x r *ᵥ ψ := by
  conv_lhs => rw [state_ket_expansion ψ]
  conv_rhs => rw [state_ket_expansion ψ]
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,columns_ket,context_sum,context_smul]
  apply Finset.sum_congr rfl
  intro v _
  exact congrArg (fun z => ψ v • z) (context_column c b hb x r v)

theorem load_columns (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) :
    finiteCodeWordMatrix (width c b hb) (load c b hb)*columns c b hb x (fun _ => false)=
      columns c b hb x (returnedRaw c x) := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,columns_ket,columns_ket]
  exact source_load c b hb x v.1 v.2

theorem unload_columns (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) :
    finiteCodeWordMatrix (width c b hb) (finiteWordAdjoint (load c b hb))*columns c b hb x (returnedRaw c x)=
      columns c b hb x (fun _ => false) := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,columns_ket,columns_ket]
  exact source_unload c b hb x v.1 v.2

theorem middle_action (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg b × Bool)) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (RegisteredFrame.full (massWidth c) b hb))
      (columns c b hb x (returnedRaw c x) *ᵥ ψ)=columns c b hb x (returnedRaw c x) *ᵥ
        (RegisteredFrame.smallOAA b (RegisteredFrame.smallBlock b
          (RegisteredFrame.probability (massWidth c) (returnedRaw c x))) *ᵥ ψ) := by
  let E := RegisteredFrame.columns (massWidth c) b hb (returnedRaw c x) (fun _ => false)
  let V := RegisteredFrame.smallOAA b (RegisteredFrame.smallBlock b
    (RegisteredFrame.probability (massWidth c) (returnedRaw c x)))
  let bg := frame c b hb x (fun _ => false) (fun _ => false) false
  let e := frontWires (coreWidth c b hb) (tailWidth c)
  have hc : finiteCodeWordMatrix (coreWidth c b hb) (RegisteredFrame.full (massWidth c) b hb) *ᵥ (E *ᵥ ψ)=E *ᵥ (V *ᵥ ψ) := by
    have h := congrArg (fun A => A *ᵥ ψ) (RegisteredFrame.full_columns (massWidth c) b hb (returnedRaw c x)
      (returned_legal c x).1 (returned_legal c x).2)
    simpa only [← Matrix.mulVec_mulVec, E, V, coreWidth] using h
  have hw := word_context (coreWidth c b hb) (tailWidth c)
    (RegisteredFrame.full (massWidth c) b hb) (RegisteredFrame.full_resources (massWidth c) b hb).1 bg (E *ᵥ ψ)
  change ApplyGate (finiteCodeWordMatrix (width c b hb) (RegisteredFrame.full (massWidth c) b hb))
    (wireContextEmbed e bg (E *ᵥ ψ))=wireContextEmbed e bg
      (finiteCodeWordMatrix (coreWidth c b hb) (RegisteredFrame.full (massWidth c) b hb) *ᵥ (E *ᵥ ψ)) at hw
  rw [hc] at hw
  exact (congrArg (ApplyGate (finiteCodeWordMatrix (width c b hb) (RegisteredFrame.full (massWidth c) b hb)))
    (context_columns c b hb x (returnedRaw c x) ψ).symm).trans
      (hw.trans (context_columns c b hb x (returnedRaw c x) (V *ᵥ ψ)))

def word (c b : ℕ) (hb : 0<b) : List FiniteGateCode :=
  load c b hb++RegisteredFrame.full (massWidth c) b hb++finiteWordAdjoint (load c b hb)

theorem word_columns (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) :
    finiteCodeWordMatrix (width c b hb) (word c b hb)*columns c b hb x (fun _ => false)=
      columns c b hb x (fun _ => false)*RegisteredFrame.smallOAA b
        (RegisteredFrame.smallBlock b (RegisteredFrame.probability (massWidth c) (returnedRaw c x))) := by
  have hm : finiteCodeWordMatrix (width c b hb) (RegisteredFrame.full (massWidth c) b hb)*
      columns c b hb x (returnedRaw c x)=columns c b hb x (returnedRaw c x)*RegisteredFrame.smallOAA b
        (RegisteredFrame.smallBlock b (RegisteredFrame.probability (massWidth c) (returnedRaw c x))) := by
    apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
    intro v
    simpa only [← Matrix.mulVec_mulVec, ApplyGate] using middle_action c b hb x (Qatlib.Foundations.PureStateMath.Ket v)
  rw [word,finiteWordMatrix_append,finiteWordMatrix_append,Matrix.mul_assoc,
    Matrix.mul_assoc,load_columns,hm,← Matrix.mul_assoc,unload_columns]



private theorem frame_input (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (r : Reg (2*massWidth c))
    (y : Reg b) (t : Bool) (i : Fin (bankWidth c)) :
    frame c b hb x r y t (Fin.natAdd (coreWidth c b hb) (i.castAdd (choose c).nodes))=x i := by
  rw [frame_right]
  simp [tail,booleanDAGInput,i.isLt]

private theorem frame_injective (c b : ℕ) (hb : 0<b) :
    Function.Injective (fun v : (Reg b × Bool) × Reg (bankWidth c) => frame c b hb v.2 (fun _ => false) v.1.1 v.1.2) := by
  intro v u h
  dsimp only at h
  apply Prod.ext
  · apply RegisteredFrame.pack_injective (massWidth c) b hb (fun _ => false) (fun _ => false)
    funext i
    have hi:=congrArg (fun r => r (i.castAdd (tailWidth c))) h
    exact (frame_left c b hb v.2 (fun _ => false) v.1.1 v.1.2 i).symm.trans
      (hi.trans (frame_left c b hb u.2 (fun _ => false) u.1.1 u.1.2 i))
  · funext i
    simpa only [frame_input] using congrArg (fun r => r (Fin.natAdd (coreWidth c b hb) (i.castAdd (choose c).nodes))) h

noncomputable def jointColumns (c b : ℕ) (hb : 0<b) :
    Matrix (Reg (width c b hb)) ((Reg b × Bool) × Reg (bankWidth c)) ℂ :=
  fun r v => if r=frame c b hb v.2 (fun _ => false) v.1.1 v.1.2 then 1 else 0

theorem jointColumns_gram (c b : ℕ) (hb : 0<b) :
    (jointColumns c b hb).conjTranspose*jointColumns c b hb=1 := by
  have hf:=frame_injective c b hb
  ext a d
  simp [jointColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

noncomputable def inputColumns (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) : Matrix (Reg (width c b hb)) Bool ℂ :=
  fun r t => if r=frame c b hb x (fun _ => false) (fun _ => false) t then 1 else 0

theorem inputColumns_ket (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (t : Bool) :
    inputColumns c b hb x *ᵥ Qatlib.Foundations.PureStateMath.Ket t=Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _ => false) (fun _ => false) t) := by
  funext r
  simp [inputColumns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem input_factor (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) :
    inputColumns c b hb x=columns c b hb x (fun _ => false)*RegisteredFrame.zeroColumns b := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro t
  rw [← Matrix.mulVec_mulVec,RegisteredFrame.zeroColumns_ket,columns_ket,inputColumns_ket]

noncomputable def allInputs (c b : ℕ) (hb : 0<b) : Matrix (Reg (width c b hb)) (Bool × Reg (bankWidth c)) ℂ :=
  fun r v => inputColumns c b hb v.2 r v.1
noncomputable def allIdeal (c b : ℕ) (hb : 0<b) : Matrix (Reg (width c b hb)) (Bool × Reg (bankWidth c)) ℂ :=
  fun r v => (columns c b hb v.2 (fun _ => false)*
    RegisteredFrame.targetModel b (RegisteredFrame.idealRotation (massWidth c) (returnedRaw c v.2))*RegisteredFrame.zeroColumns b) r v.1

theorem allInputs_gram (c b : ℕ) (hb : 0<b) :
    (allInputs c b hb).conjTranspose*allInputs c b hb=1 := by
  have hf : Function.Injective (fun v : Bool × Reg (bankWidth c) =>
      frame c b hb v.2 (fun _ => false) (fun _ => false) v.1) := by
    intro v u h
    have he : (((fun _ : Fin b => false),v.1),v.2)=(((fun _ : Fin b => false),u.1),u.2) :=
      frame_injective c b hb h
    exact Prod.ext (congrArg (fun z : (Reg b × Bool) × Reg (bankWidth c) => z.1.2) he)
      (congrArg (fun z : (Reg b × Bool) × Reg (bankWidth c) => z.2) he)
  ext a d
  simp [allInputs,inputColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

theorem allError_factor (c b : ℕ) (hb : 0<b) :
    finiteCodeWordMatrix (width c b hb) (word c b hb)*allInputs c b hb-allIdeal c b hb=
      jointColumns c b hb*Matrix.blockDiagonal (fun x : Reg (bankWidth c) =>
        RegisteredFrame.smallError (massWidth c) b hb (returnedRaw c x)) := by
  have hf (x : Reg (bankWidth c)) :
      finiteCodeWordMatrix (width c b hb) (word c b hb)*inputColumns c b hb x-
        columns c b hb x (fun _ => false)*RegisteredFrame.targetModel b
          (RegisteredFrame.idealRotation (massWidth c) (returnedRaw c x))*RegisteredFrame.zeroColumns b=
      columns c b hb x (fun _ => false)*RegisteredFrame.smallError (massWidth c) b hb (returnedRaw c x) := by
    rw [input_factor,← Matrix.mul_assoc,word_columns]
    simp only [RegisteredFrame.smallError,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  ext r v
  have h := congrFun (congrFun (hf v.2) r) v.1
  simpa [allInputs,allIdeal,jointColumns,columns,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply,mul_ite] using h

attribute [local irreducible] width word

private theorem contraction {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : Matrix I J ℂ) (hF : F.conjTranspose*F=1) : ‖F‖≤1 := by
  have hp : IsStarProjection (1 : Matrix J J ℂ) := by rw [isStarProjection_iff']; simp
  have hn : ‖F‖*‖F‖≤1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,hF]
    exact IsStarProjection.norm_le _ hp
  nlinarith [norm_nonneg F]

private theorem block_slice {X I O : Type} [Fintype X] [DecidableEq X] [Fintype I]
    (D : X → Matrix O I ℂ) (v : Qatlib.Foundations.PureStateMath.QState (I × X)) (o : O) (x : X) :
    (Matrix.blockDiagonal D *ᵥ v) (o,x)=(D x *ᵥ (fun i => v (i,x))) o := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,ite_mul]

private theorem block_bound {X I O : Type} [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (D : X → Matrix O I ℂ) (C : ℝ) (hC : 0≤C) (hD : ∀ x, ‖D x‖≤C) :
    ‖Matrix.blockDiagonal D‖≤C := by
  apply l2_opNorm_le_of_mulVec_le hC
  intro v
  have hs : (∑ r, ‖(Matrix.blockDiagonal D *ᵥ v) r‖^2)≤C^2*∑ r, ‖v r‖^2 := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have h := (l2_norm_mulVec_fromVec_le (D x) (fun i => v (i,x))).trans
      (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,norm_toEuclidean_fromVec_sq,norm_toEuclidean_fromVec_sq] at hsq
    simpa only [block_slice] using hsq
  rw [← norm_toEuclidean_fromVec_sq,← norm_toEuclidean_fromVec_sq] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  nlinarith [hs]

/-- All unsigned leaf banks and coherent prefix/target/reference inputs.
The actual program totalizes zero parents to (0,1); every failure output is
retained. Input scratch/selectors are zero, with no supplied output witness. -/
theorem all_reference_error {R : Type} [Fintype R] [DecidableEq R]
    (c b : ℕ) (hb : 0<b) (hb2 : 2≤b) :
    ‖((finiteCodeWordMatrix (width c b hb) (word c b hb)*allInputs c b hb-allIdeal c b hb) ⊗ₖ
      (1 : Matrix R R ℂ))‖≤12/((2^b : ℕ) : ℝ) := by
  have he := contraction (jointColumns c b hb) (jointColumns_gram c b hb)
  have hd := block_bound (fun x : Reg (bankWidth c) => RegisteredFrame.smallError (massWidth c) b hb (returnedRaw c x))
    (12/((2^b : ℕ) : ℝ)) (by positivity)
    (fun x => RegisteredFrame.smallError_bound (massWidth c) b hb hb2 ⟨returnedRaw c x,returned_legal c x⟩)
  have hI : ‖(1 : Matrix R R ℂ)‖≤1 := by
    apply IsStarProjection.norm_le
    rw [isStarProjection_iff']; simp
  rw [allError_factor]
  calc
    _ ≤ ‖jointColumns c b hb*Matrix.blockDiagonal (fun x : Reg (bankWidth c) =>
        RegisteredFrame.smallError (massWidth c) b hb (returnedRaw c x))‖*‖(1 : Matrix R R ℂ)‖ := l2_norm_kronecker_le _ _
    _ ≤ ‖jointColumns c b hb*Matrix.blockDiagonal (fun x : Reg (bankWidth c) =>
        RegisteredFrame.smallError (massWidth c) b hb (returnedRaw c x))‖ := mul_le_of_le_one_right (norm_nonneg _) hI
    _ ≤ ‖Matrix.blockDiagonal (fun x : Reg (bankWidth c) =>
        RegisteredFrame.smallError (massWidth c) b hb (returnedRaw c x))‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he)
    _ ≤ _ := hd



theorem width_exact (c b : ℕ) (hb : 0<b) : width c b hb=coreWidth c b hb+36*c+73 := by
  simp only [width,tailWidth,choose_nodes,bankWidth,massWidth]
  omega

theorem word_resources (c b : ℕ) (hb : 0<b) :
    finiteWordLegal (width c b hb) (word c b hb)=true ∧
      QueryCount (finiteCodeCircuit (width c b hb) (word c b hb))=0 ∧
      GateCount (finiteCodeCircuit (width c b hb) (word c b hb))=(word c b hb).length ∧
      (word c b hb).length=2*(load c b hb).length+(RegisteredFrame.full (massWidth c) b hb).length ∧
      (word c b hb).length≤2*(30*(32*massWidth c+8)+2*massWidth c)+
        2*(30*(256*b*(massWidth c+b+3)^2+10*massWidth c+65*b+65)+5*b+3)+
        3*(2400*(b+1)+736)+134*b+78 := by
  have ha:=load_resources c b hb
  have hr:=RegisteredFrame.full_resources (massWidth c) b hb
  have he : finiteWordLegal (width c b hb) (RegisteredFrame.full (massWidth c) b hb)=true :=
    by simpa only [width] using word_legal (n:=coreWidth c b hb) (k:=tailWidth c) _ hr.1
  have hi:=finite_gate_word_paid_adjoint_semantics (width c b hb) (load c b hb) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) ha.1
  have hl : finiteWordLegal (width c b hb) (word c b hb)=true := by
    simpa only [word,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨⟨ha.1,he⟩,hi.1⟩
  have hn : (word c b hb).length=2*(load c b hb).length+(RegisteredFrame.full (massWidth c) b hb).length := by
    simp only [word,List.length_append,hi.2.1]
    omega
  refine ⟨hl,(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2,hn,?_⟩
  have hA:=ha.2.2.2
  have hR:=hr.2.2.2.2
  rw [hn]
  omega

/-- The fraction is derived from actual choose-return bits, including its
executed zero-parent guard; no parent/output correctness certificate. -/
theorem chosen_probability (c : ℕ) (x : Reg (bankWidth c)) :
    RegisteredFrame.probability (massWidth c) ((choose c).value x)=
      if booleanWordLSBValue (massWidth c) (parent c x)=0 then 0 else
        (booleanWordLSBValue (massWidth c) (right c x) : ℚ)/
          (booleanWordLSBValue (massWidth c) (parent c x) : ℚ) := by
  have hl : booleanWordAdderLeft (massWidth c) (returnedRaw c x)=numerator c x := by
    funext j; simp [returnedRaw,booleanWordAdderLeft,booleanWordAdderInput,j.isLt]
  have hr : booleanWordAdderRight (massWidth c) (returnedRaw c x)=denominator c x := by
    funext j; simp [returnedRaw,booleanWordAdderRight,booleanWordAdderInput]
  rw [choose_value,RegisteredFrame.probability,hl,hr]
  by_cases h : booleanWordLSBValue (massWidth c) (parent c x)=0
  · simp [numerator,denominator,h,zero_value,one_value]
  · simp [numerator,denominator,h]


attribute [local semireducible] width

-- Root of the same four-leaf bank; every total and guard is executed.
private def rootSteps (c : ℕ) : List (GrandDAGCounts.Step (BankSignal c)) := [
  .call (addLow c) (pair (massWidth c) (leafWire c 0) (leafWire c 1)) (putReg c 0),
  .call (addLow c) (pair (massWidth c) (leafWire c 2) (leafWire c 3)) (putReg c 1),
  .call (addLow c) (pair (massWidth c) (.reg 0) (.reg 1)) (putReg c 2),
  .nonzero (.reg 2) (putNz c),
  .mux (.reg 1) (fun _ => .constant false) .nz (putReg c 4),
  .mux (.reg 2) (oneWire c) .nz (putReg c 5)]
private def rootBase (c : ℕ) : GrandDAGBlock (bankWidth c) (Fin (2*massWidth c)) :=
  (run (initial c) (rootSteps c)).select (pair (massWidth c) (.reg 4) (.reg 5))
def rootRight (c : ℕ) (x : Reg (bankWidth c)) := parentBits c x 2 3
def rootTotal (c : ℕ) (x : Reg (bankWidth c)) :=
  (addLow c).value (booleanWordAdderInput (massWidth c) (parentBits c x 0 1) (rootRight c x))
def rootNumerator (c : ℕ) (x : Reg (bankWidth c)) : Reg (massWidth c) :=
  if booleanWordLSBValue (massWidth c) (rootTotal c x)≠0 then rootRight c x else fun _ => false
def rootDenominator (c : ℕ) (x : Reg (bankWidth c)) : Reg (massWidth c) :=
  if booleanWordLSBValue (massWidth c) (rootTotal c x)≠0 then rootTotal c x else fun j => decide (j.val=0)
def rootRaw (c : ℕ) (x : Reg (bankWidth c)) :=
  booleanWordAdderInput (massWidth c) (rootNumerator c x) (rootDenominator c x)
private theorem rootBase_value (c : ℕ) (x : Reg (bankWidth c)) :
    (rootBase c).value x=rootRaw c x := by
  simp only [rootBase,GrandDAGBlock.value_select,value_run,initial_value,initial_state,
    rootSteps,eval,GrandDAGCounts.Step.eval,pair_map,state_leaf,state_regs,state_nz,
    state_zero,state_one,update_reg,update_nz]
  simp [rootRaw,rootNumerator,rootDenominator,rootTotal,rootRight,parentBits,Function.update]
private def padBlock {m : ℕ} {I : Type} (g : GrandDAGBlock m I) : ℕ → GrandDAGBlock m I
  | 0 => g
  | k+1 => padBlock ((g.push (.constant false)).select Sum.inl) k
private theorem padBlock_nodes {m : ℕ} {I : Type} (g : GrandDAGBlock m I) (k : ℕ) :
    (padBlock g k).nodes=g.nodes+k := by
  induction k generalizing g with
  | zero => simp [padBlock]
  | succ k ih => simp [padBlock,ih]; omega
private theorem padBlock_value {m : ℕ} {I : Type} (g : GrandDAGBlock m I) (k : ℕ) (x : Reg m) :
    (padBlock g k).value x=g.value x := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => rw [padBlock,ih]; funext j; simp
private def rootPadded (c : ℕ) := padBlock (rootBase c) (massWidth c-1)
private theorem root_nodes (c : ℕ) : (rootPadded c).nodes=(choose c).nodes := by
  rw [rootPadded,padBlock_nodes,choose_nodes]
  have h : (rootBase c).nodes=31*massWidth c+9 := by
    simp [rootBase,nodes_run,initial,rootSteps,GrandDAGCounts.Step.nodeCost,addLow,GrandDAGBlock.input]; omega
  rw [h]; unfold massWidth; omega
private theorem graph_cast_value {m n n' : ℕ} (h : n=n') (g : BooleanDAG m n)
    (x : Reg m) (i : Fin (m+n)) :
    booleanDAGValue (h ▸ g) x (Fin.cast (congrArg (m+·) h) i)=booleanDAGValue g x i := by
  subst n'; rfl

def rootGraph (c : ℕ) : BooleanDAG (bankWidth c) (choose c).nodes := (root_nodes c) ▸ (rootPadded c).graph
def rootOut (c : ℕ) (j : Fin (2*massWidth c)) : Fin (bankWidth c+(choose c).nodes) :=
  Fin.cast (congrArg (bankWidth c+·) (root_nodes c)) ((rootPadded c).out j)
theorem root_graph_value (c : ℕ) (x : Reg (bankWidth c)) (j : Fin (2*massWidth c)) :
    booleanDAGValue (rootGraph c) x (rootOut c j)=rootRaw c x j := by
  rw [rootGraph,rootOut,graph_cast_value]
  change (rootPadded c).value x j=_
  rw [rootPadded,padBlock_value,rootBase_value]

theorem rootTotal_value (c : ℕ) (x : Reg (bankWidth c)) :
    booleanWordLSBValue (massWidth c) (rootTotal c x)=
      booleanWordLSBValue (massWidth c) (leafBits c x 0)+
      booleanWordLSBValue (massWidth c) (leafBits c x 1)+
      booleanWordLSBValue (massWidth c) (leafBits c x 2)+
      booleanWordLSBValue (massWidth c) (leafBits c x 3) := by
  rw [rootTotal,addLow_value,rootRight,parent_value,parent_value,Nat.mod_eq_of_lt]
  · omega
  · have h0:=leaf_lt c x 0; have h1:=leaf_lt c x 1
    have h2:=leaf_lt c x 2; have h3:=leaf_lt c x 3
    simp only [massWidth,pow_add,Nat.reducePow] at *; omega

theorem root_legal (c : ℕ) (x : Reg (bankWidth c)) :
    0<booleanWordLSBValue (massWidth c) (booleanWordAdderRight (massWidth c) (rootRaw c x)) ∧
    booleanWordLSBValue (massWidth c) (booleanWordAdderLeft (massWidth c) (rootRaw c x))≤
      booleanWordLSBValue (massWidth c) (booleanWordAdderRight (massWidth c) (rootRaw c x)) := by
  have hl : booleanWordAdderLeft (massWidth c) (rootRaw c x)=rootNumerator c x := by
    funext j; simp [rootRaw,booleanWordAdderLeft,booleanWordAdderInput,j.isLt]
  have hr : booleanWordAdderRight (massWidth c) (rootRaw c x)=rootDenominator c x := by
    funext j; simp [rootRaw,booleanWordAdderRight,booleanWordAdderInput]
  rw [hl,hr]
  unfold rootNumerator rootDenominator
  split_ifs with h
  · refine ⟨by omega,?_⟩
    rw [rootRight,parent_value,rootTotal_value]; omega
  · simp only [zero_value,one_value]; omega

def rootLoad (c b : ℕ) (hb : 0<b) : List FiniteGateCode :=
  grandBooleanCode (rootGraph c) (rootOut c) (chooseEmbedding c b hb)
theorem rootLoad_resources (c b : ℕ) (hb : 0<b) :
    finiteWordLegal (width c b hb) (rootLoad c b hb)=true ∧
    QueryCount (finiteCodeCircuit (width c b hb) (rootLoad c b hb))=0 ∧
    GateCount (finiteCodeCircuit (width c b hb) (rootLoad c b hb))=(rootLoad c b hb).length ∧
    (rootLoad c b hb).length≤30*(32*massWidth c+8)+2*massWidth c := by
  have h:=grandBooleanCode_resources (rootGraph c) (rootOut c) (chooseEmbedding c b hb)
  simpa only [choose_nodes, rootLoad] using h

theorem rootLoad_basis (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c))
    (r : Reg (2*massWidth c)) (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (rootLoad c b hb)) (Qatlib.Foundations.PureStateMath.Ket (frame c b hb x r y t))=
      Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun j => r j ^^ rootRaw c x j) y t) := by
  have h:=grandBooleanCode_basis (rootGraph c) (rootOut c) (chooseEmbedding c b hb)
    (frame c b hb x r y t) x r
  have ho : booleanDAGOutput (rootGraph c) (rootOut c) x r=(fun j => r j ^^ rootRaw c x j) := by
    funext j; change (r j ^^ booleanDAGValue (rootGraph c) x (rootOut c j))=_
    rw [root_graph_value]
  have hi := congrArg (fun z => ApplyGate (finiteCodeWordMatrix (width c b hb) (rootLoad c b hb)) (Qatlib.Foundations.PureStateMath.Ket z))
    (choose_extend c b hb x r r y t)
  have he := congrArg Qatlib.Foundations.PureStateMath.Ket (choose_extend c b hb x r (booleanDAGOutput (rootGraph c) (rootOut c) x r) y t)
  exact hi.symm.trans (h.trans (he.trans (congrArg (fun z => Qatlib.Foundations.PureStateMath.Ket (frame c b hb x z y t)) ho)))

theorem rootLoad_columns (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) :
    finiteCodeWordMatrix (width c b hb) (rootLoad c b hb)*columns c b hb x (fun _ => false)=
      columns c b hb x (rootRaw c x) := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,columns_ket,columns_ket]
  simpa only [Bool.false_xor, ApplyGate] using rootLoad_basis c b hb x (fun _ => false) v.1 v.2

theorem rootUnload_columns (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) :
    finiteCodeWordMatrix (width c b hb) (finiteWordAdjoint (rootLoad c b hb))*columns c b hb x (rootRaw c x)=
      columns c b hb x (fun _ => false) := by
  have hl:=(rootLoad_resources c b hb).1
  have hu : (finiteCodeWordMatrix (width c b hb) (rootLoad c b hb)).conjTranspose*
      finiteCodeWordMatrix (width c b hb) (rootLoad c b hb)=1 :=
    Matrix.mem_unitaryGroup_iff'.mp (finite_code_word_determinant_invariant _ _ hl).1
  rw [finiteWordMatrix_adjoint _ _ hl,← rootLoad_columns c b hb x,← Matrix.mul_assoc,hu,Matrix.one_mul]

def rootWord (c b : ℕ) (hb : 0<b) :=
  rootLoad c b hb++RegisteredFrame.full (massWidth c) b hb++finiteWordAdjoint (rootLoad c b hb)
theorem rootWord_columns (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) :
    finiteCodeWordMatrix (width c b hb) (rootWord c b hb)*columns c b hb x (fun _ => false)=
      columns c b hb x (fun _ => false)*RegisteredFrame.smallOAA b
        (RegisteredFrame.smallBlock b (RegisteredFrame.probability (massWidth c) (rootRaw c x))) := by
  have hm : finiteCodeWordMatrix (width c b hb) (RegisteredFrame.full (massWidth c) b hb)*
      columns c b hb x (rootRaw c x)=columns c b hb x (rootRaw c x)*RegisteredFrame.smallOAA b
        (RegisteredFrame.smallBlock b (RegisteredFrame.probability (massWidth c) (rootRaw c x))) := by
    apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
    intro v
    have h:=full_context (massWidth c) b (tailWidth c) hb ⟨rootRaw c x,root_legal c x⟩
      (frame c b hb x (fun _ => false) (fun _ => false) false) (Qatlib.Foundations.PureStateMath.Ket v)
    have h1:=context_columns c b hb x (rootRaw c x) (Qatlib.Foundations.PureStateMath.Ket v)
    have h2:=context_columns c b hb x (rootRaw c x)
      (RegisteredFrame.smallOAA b (RegisteredFrame.smallBlock b (RegisteredFrame.probability (massWidth c) (rootRaw c x))) *ᵥ Qatlib.Foundations.PureStateMath.Ket v)
    simpa only [ApplyGate,Matrix.mulVec_mulVec] using
      (congrArg (ApplyGate (finiteCodeWordMatrix (width c b hb) (RegisteredFrame.full (massWidth c) b hb))) h1.symm).trans (h.trans h2)
  rw [rootWord,finiteWordMatrix_append,finiteWordMatrix_append,Matrix.mul_assoc,
    Matrix.mul_assoc,rootLoad_columns,hm,← Matrix.mul_assoc,rootUnload_columns]

noncomputable def rootIdeal (c b : ℕ) (hb : 0<b) :
    Matrix (Reg (width c b hb)) (Bool × Reg (bankWidth c)) ℂ :=
  fun r v => (columns c b hb v.2 (fun _ => false)*
    RegisteredFrame.targetModel b (RegisteredFrame.idealRotation (massWidth c) (rootRaw c v.2))*RegisteredFrame.zeroColumns b) r v.1

theorem rootError_factor (c b : ℕ) (hb : 0<b) :
    finiteCodeWordMatrix (width c b hb) (rootWord c b hb)*allInputs c b hb-rootIdeal c b hb=
      jointColumns c b hb*Matrix.blockDiagonal (fun x : Reg (bankWidth c) =>
        RegisteredFrame.smallError (massWidth c) b hb (rootRaw c x)) := by
  have hf (x : Reg (bankWidth c)) :
      finiteCodeWordMatrix (width c b hb) (rootWord c b hb)*inputColumns c b hb x-
        columns c b hb x (fun _ => false)*RegisteredFrame.targetModel b
          (RegisteredFrame.idealRotation (massWidth c) (rootRaw c x))*RegisteredFrame.zeroColumns b=
      columns c b hb x (fun _ => false)*RegisteredFrame.smallError (massWidth c) b hb (rootRaw c x) := by
    rw [input_factor,← Matrix.mul_assoc,rootWord_columns]
    simp only [RegisteredFrame.smallError,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  ext r v
  have h := congrFun (congrFun (hf v.2) r) v.1
  simpa [allInputs,rootIdeal,jointColumns,columns,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply,mul_ite] using h

theorem root_reference_error {R : Type} [Fintype R] [DecidableEq R]
    (c b : ℕ) (hb : 0<b) (hb2 : 2≤b) :
    ‖((finiteCodeWordMatrix (width c b hb) (rootWord c b hb)*allInputs c b hb-rootIdeal c b hb) ⊗ₖ
      (1 : Matrix R R ℂ))‖≤12/((2^b : ℕ) : ℝ) := by
  have he := contraction (jointColumns c b hb) (jointColumns_gram c b hb)
  have hd := block_bound (fun x : Reg (bankWidth c) => RegisteredFrame.smallError (massWidth c) b hb (rootRaw c x))
    (12/((2^b : ℕ) : ℝ)) (by positivity)
    (fun x => RegisteredFrame.smallError_bound (massWidth c) b hb hb2 ⟨rootRaw c x,root_legal c x⟩)
  have hI : ‖(1 : Matrix R R ℂ)‖≤1 := by
    apply IsStarProjection.norm_le
    rw [isStarProjection_iff']; simp
  rw [rootError_factor]
  calc
    _ ≤ ‖jointColumns c b hb*Matrix.blockDiagonal (fun x : Reg (bankWidth c) =>
        RegisteredFrame.smallError (massWidth c) b hb (rootRaw c x))‖*‖(1 : Matrix R R ℂ)‖ := l2_norm_kronecker_le _ _
    _ ≤ ‖jointColumns c b hb*Matrix.blockDiagonal (fun x : Reg (bankWidth c) =>
        RegisteredFrame.smallError (massWidth c) b hb (rootRaw c x))‖ := mul_le_of_le_one_right (norm_nonneg _) hI
    _ ≤ ‖Matrix.blockDiagonal (fun x : Reg (bankWidth c) =>
        RegisteredFrame.smallError (massWidth c) b hb (rootRaw c x))‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he)
    _ ≤ _ := hd

def rootWord_resources (c b : ℕ) (hb : 0<b) :
    finiteWordLegal (width c b hb) (rootWord c b hb)=true ∧
    QueryCount (finiteCodeCircuit (width c b hb) (rootWord c b hb))=0 ∧
    GateCount (finiteCodeCircuit (width c b hb) (rootWord c b hb))=(rootWord c b hb).length ∧
    (rootWord c b hb).length=2*(rootLoad c b hb).length+(RegisteredFrame.full (massWidth c) b hb).length := by
  have ha:=rootLoad_resources c b hb
  have hr:=RegisteredFrame.full_resources (massWidth c) b hb
  have he : finiteWordLegal (width c b hb) (RegisteredFrame.full (massWidth c) b hb)=true :=
    by simpa only [width] using word_legal (n:=coreWidth c b hb) (k:=tailWidth c) _ hr.1
  have hi:=finite_gate_word_paid_adjoint_semantics (width c b hb) (rootLoad c b hb) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) ha.1
  have hl : finiteWordLegal (width c b hb) (rootWord c b hb)=true := by
    simpa only [rootWord,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨⟨ha.1,he⟩,hi.1⟩
  refine ⟨hl,(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2,?_⟩
  simp only [rootWord,List.length_append,hi.2.1]; omega

-- Two paid CXs transfer an unknown source into a fresh zero destination.
-- On arbitrary inputs the exact reversible map is (a,d) ↦ (d,a XOR d).
def moveWord {L : ℕ} (a d : Fin L) : List FiniteGateCode := [.cx a.val d.val,.cx d.val a.val]
def moveState {L : ℕ} (a d : Fin L) (x : Reg L) : Reg L :=
  Function.update (Function.update x d (x a ^^ x d)) a (x d)
theorem moveWord_basis {L : ℕ} (a d : Fin L) (had : a≠d) (x : Reg L) :
    ApplyGate (finiteCodeWordMatrix L (moveWord a d)) (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket (moveState a d x) := by
  have hlegal : a.val<L ∧ d.val<L ∧ a.val≠d.val := ⟨a.isLt,d.isLt,fun h => had (Fin.ext h)⟩
  have hlegal' : d.val<L ∧ a.val<L ∧ d.val≠a.val := ⟨d.isLt,a.isLt,Ne.symm hlegal.2.2⟩
  simp only [moveWord,finite_phase_word_cons,show finiteCodeWordMatrix L []=1 from rfl,Matrix.one_mul,
    finiteCodeMatrix,dif_pos hlegal,dif_pos hlegal',applyGate_mul,
    applyGate_cnotGate_ket L a d had,applyGate_cnotGate_ket L d a (Ne.symm had),
    Function.update_self,Function.update_of_ne had]
  cases ha : x a <;> cases hd : x d <;> simp [moveState,ha,hd]
theorem moveWord_fresh {L : ℕ} (a d : Fin L) (had : a≠d) (x : Reg L) (hd : x d=false) :
    ApplyGate (finiteCodeWordMatrix L (moveWord a d)) (Qatlib.Foundations.PureStateMath.Ket x)=
      Qatlib.Foundations.PureStateMath.Ket (Function.update (Function.update x d (x a)) a false) := by
  rw [moveWord_basis a d had]
  simp [moveState,hd]
theorem moveWord_zero {L : ℕ} (a d : Fin L) (had : a≠d) (x : Reg L)
    (ha : x a=false) (hd : x d=false) :
    ApplyGate (finiteCodeWordMatrix L (moveWord a d)) (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket x := by
  rw [moveWord_fresh a d had x hd]
  apply congrArg Qatlib.Foundations.PureStateMath.Ket
  funext i
  by_cases hi : i=a
  · subst i; simp [ha]
  · by_cases hi' : i=d
    · subst i; simp [Function.update_of_ne (Ne.symm had),ha,hd]
    · simp [Function.update_of_ne hi,Function.update_of_ne hi']
theorem moveWord_resources {L : ℕ} (a d : Fin L) (had : a≠d) :
    finiteWordLegal L (moveWord a d)=true ∧ (moveWord a d).length=2 := by
  have hv : a.val≠d.val := fun h => had (Fin.ext h)
  simp [moveWord,finiteWordLegal,finiteCodeLegal,a.isLt,d.isLt,hv,Ne.symm hv]

private theorem join_update_left {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin n) (v : Bool) :
    Function.update (join s t) (i.castAdd k) v=join (Function.update s i v) t := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · by_cases ha : a=i
    · subst a; simp only [Function.update_self,join_left]
    · have hn : a.castAdd k≠i.castAdd k := fun h => ha (Fin.castAdd_injective n k h)
      simp only [Function.update_of_ne hn,join_left,Function.update_of_ne ha]
  · have hn : Fin.natAdd n a≠i.castAdd k := by intro h; have hv:=congrArg Fin.val h; have hi:=i.isLt; dsimp at hv; omega
    simp only [Function.update_of_ne hn,join_right]
private theorem join_update_right {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin k) (v : Bool) :
    Function.update (join s t) (Fin.natAdd n i) v=join s (Function.update t i v) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · have hn : a.castAdd k≠Fin.natAdd n i := by intro h; have hv:=congrArg Fin.val h; have ha:=a.isLt; dsimp at hv; omega
    simp only [Function.update_of_ne hn,join_left]
  · by_cases ha : a=i
    · subst a; simp only [Function.update_self,join_right]
    · have hn : Fin.natAdd n a≠Fin.natAdd n i := by intro h; apply ha; apply Fin.ext; have hv:=congrArg Fin.val h; dsimp at hv; omega
      simp only [Function.update_of_ne hn,join_right,Function.update_of_ne ha]

def treeTarget (c b : ℕ) (hb : 0<b) : Fin (width c b hb) :=
  (RegisteredFrame.target (massWidth c) b hb).castAdd (tailWidth c)
def treePrefix (c b : ℕ) (hb : 0<b) : Fin (width c b hb) :=
  Fin.natAdd (coreWidth c b hb) ((branchSlot c).castAdd (choose c).nodes)
theorem treeTarget_prefix_ne (c b : ℕ) (hb : 0<b) : treeTarget c b hb≠treePrefix c b hb := by
  intro h; have hv:=congrArg Fin.val h
  have ht:=(RegisteredFrame.target (massWidth c) b hb).isLt
  change _=coreWidth c b hb+_ at hv
  dsimp only [treeTarget,Fin.val_castAdd] at hv
  change (RegisteredFrame.target (massWidth c) b hb).val<coreWidth c b hb at ht
  omega
private theorem frame_update_target (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c))
    (r : Reg (2*massWidth c)) (y : Reg b) (t v : Bool) :
    Function.update (frame c b hb x r y t) (treeTarget c b hb) v=frame c b hb x r y v := by
  exact (join_update_left (RegisteredFrame.pack (massWidth c) b hb r (fun _ => false) y t)
    (tail c x) (RegisteredFrame.target (massWidth c) b hb) v).trans
      (congrArg (fun z => join z (tail c x)) (RegisteredFrame.pack_update_target (massWidth c) b hb r (fun _ => false) y t v))
private theorem dag_update_input (m n : ℕ) (x : Reg m) (j : Fin m) (v : Bool) :
    Function.update (booleanDAGInput m n 0 x (fun _ => false)) (j.castAdd (n+0)) v=
      booleanDAGInput m n 0 (Function.update x j v) (fun _ => false) := by
  change Function.update (booleanDAGInput m n 0 x (fun _ => false)) (j.castAdd n) v=_
  funext i
  refine Fin.addCases (m:=m) (n:=n) (fun a => ?_) (fun a => ?_) i
  · by_cases ha : a=j
    · subst a; rw [Function.update_self]; simp [booleanDAGInput,j.isLt]
    · have hn : a.castAdd n≠j.castAdd n := fun h => ha (Fin.castAdd_injective m n h)
      rw [Function.update_of_ne hn]
      simp [booleanDAGInput,a.isLt,Function.update_of_ne ha]
  · have hn : Fin.natAdd m a≠j.castAdd n := by
      intro h; have hv:=congrArg Fin.val h; have hj:=j.isLt; dsimp at hv; omega
    rw [Function.update_of_ne hn]
    have hi : ¬ m+a.val < m := by omega
    simp [booleanDAGInput,hi]
private theorem frame_update_prefix (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c))
    (r : Reg (2*massWidth c)) (y : Reg b) (t v : Bool) :
    Function.update (frame c b hb x r y t) (treePrefix c b hb) v=
      frame c b hb (Function.update x (branchSlot c) v) r y t := by
  have h:=join_update_right (RegisteredFrame.pack (massWidth c) b hb r (fun _ => false) y t)
    (tail c x) ((branchSlot c).castAdd (choose c).nodes) v
  have h' : Function.update (tail c x) ((branchSlot c).castAdd (choose c).nodes) v=
      tail c (Function.update x (branchSlot c) v) := dag_update_input (bankWidth c) (choose c).nodes x (branchSlot c) v
  exact h.trans (congrArg (fun z => join (RegisteredFrame.pack (massWidth c) b hb r (fun _ => false) y t) z) h')

def targetMove (c b : ℕ) (hb : 0<b) := moveWord (treeTarget c b hb) (treePrefix c b hb)
theorem targetMove_basis (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c))
    (y : Reg b) (t : Bool) (hx : x (branchSlot c)=false) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (targetMove c b hb))
      (Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _ => false) y t))=
      Qatlib.Foundations.PureStateMath.Ket (frame c b hb (Function.update x (branchSlot c) t) (fun _ => false) y false) := by
  have ht : frame c b hb x (fun _ => false) y t (treeTarget c b hb)=t := by
    exact (frame_left c b hb x (fun _ => false) y t (RegisteredFrame.target (massWidth c) b hb)).trans
      (RegisteredFrame.pack_target (massWidth c) b hb (fun _ => false) (fun _ => false) y t)
  have hp : frame c b hb x (fun _ => false) y t (treePrefix c b hb)=false := by
    exact (frame_input c b hb x (fun _ => false) y t (branchSlot c)).trans hx
  rw [targetMove,moveWord_fresh _ _ (treeTarget_prefix_ne c b hb) _ hp,ht,
    frame_update_prefix,frame_update_target]

-- External spill is initialized zero and remains part of every physical output.
noncomputable def zeroExtension (n k : ℕ) : Matrix (Reg (n+k)) (Reg n) ℂ :=
  fun r s => if r=join s (fun _ => false) then 1 else 0
private theorem zeroExtension_ket (n k : ℕ) (s : Reg n) :
    zeroExtension n k *ᵥ Qatlib.Foundations.PureStateMath.Ket s=Qatlib.Foundations.PureStateMath.Ket (join s (fun _ => false)) := by
  funext r; simp [zeroExtension,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
private theorem zeroExtension_gram (n k : ℕ) : (zeroExtension n k).conjTranspose*zeroExtension n k=1 := by
  have hf : Function.Injective (fun s : Reg n => join s (fun _ : Fin k => false)) := by
    intro s t h; funext i
    simpa only [join_left] using congrFun h (i.castAdd k)
  ext a d
  simp [zeroExtension,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]
private theorem zeroContext (n k : ℕ) (s : Reg n) :
    wireContextExtend (frontWires n k) (join (fun _ => false) (fun _ => false)) s=
      join s (fun _ => false) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change wireContextExtend (frontWires n k) _ s ((frontWires n k) j)=_
    rw [(wire_context_extend _ _ _ _).1,join_left]
  · have hn : ¬∃ a, (frontWires n k) a=Fin.natAdd n j := by
      rintro ⟨a,ha⟩; have hv:=congrArg Fin.val ha; have hi:=a.isLt
      change a.val=n+j.val at hv; omega
    rw [(wire_context_extend _ _ _ _).2.1 s _ hn,join_right,join_right]
private theorem zeroExtension_context (n k : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    wireContextEmbed (frontWires n k) (join (fun _ => false) (fun _ => false)) ψ=zeroExtension n k *ᵥ ψ := by
  conv_lhs => rw [state_ket_expansion ψ]
  conv_rhs => rw [state_ket_expansion ψ]
  simp only [context_sum,context_smul,Matrix.mulVec_sum,Matrix.mulVec_smul,wire_context_ket,
    zeroContext,zeroExtension_ket]
private theorem word_extension (n k : ℕ) (gs : List FiniteGateCode) (hg : finiteWordLegal n gs=true) :
    finiteCodeWordMatrix (n+k) gs*zeroExtension n k=zeroExtension n k*finiteCodeWordMatrix n gs := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro s
  have h:=word_context n k gs hg (join (fun _ => false) (fun _ => false)) (Qatlib.Foundations.PureStateMath.Ket s)
  simpa only [zeroExtension_context,ApplyGate,Matrix.mulVec_mulVec] using h

def spillSource (c b : ℕ) (hb : 0<b) (j : Fin b) : Fin (width c b hb+b) :=
  ((RegisteredFrame.selector (massWidth c) b hb j).castAdd (tailWidth c)).castAdd b
def spillDest (c b : ℕ) (hb : 0<b) (j : Fin b) : Fin (width c b hb+b) := Fin.natAdd (width c b hb) j
private theorem spill_ne (c b : ℕ) (hb : 0<b) (j : Fin b) : spillSource c b hb j≠spillDest c b hb j := by
  intro h; have hv:=congrArg Fin.val h
  have hs:=(RegisteredFrame.selector (massWidth c) b hb j).isLt
  change (RegisteredFrame.selector (massWidth c) b hb j).val<coreWidth c b hb at hs
  change _=width c b hb+j.val at hv
  dsimp only [spillSource,Fin.val_castAdd] at hv
  unfold width at hv; omega
private def spillList (c b : ℕ) (hb : 0<b) (js : List (Fin b)) : List FiniteGateCode :=
  js.flatMap (fun j => moveWord (spillSource c b hb j) (spillDest c b hb j))
def spillWord (c b : ℕ) (hb : 0<b) := spillList c b hb (List.finRange b)
private theorem spillList_zero (c b : ℕ) (hb : 0<b) (js : List (Fin b)) (s : Reg (width c b hb+b))
    (hs : ∀ j, s (spillSource c b hb j)=false) (hd : ∀ j, s (spillDest c b hb j)=false) :
    ApplyGate (finiteCodeWordMatrix (width c b hb+b) (spillList c b hb js)) (Qatlib.Foundations.PureStateMath.Ket s)=Qatlib.Foundations.PureStateMath.Ket s := by
  induction js with
  | nil => exact applyGate_one (Qatlib.Foundations.PureStateMath.Ket s)
  | cons j js ih =>
    change ApplyGate (finiteCodeWordMatrix _ (moveWord _ _++spillList c b hb js)) (Qatlib.Foundations.PureStateMath.Ket s)=_
    rw [finiteWordMatrix_append,applyGate_mul,moveWord_zero _ _ (spill_ne c b hb j) s (hs j) (hd j)]
    exact ih
private theorem spill_ideal_basis (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width c b hb+b) (spillWord c b hb))
      (Qatlib.Foundations.PureStateMath.Ket (join (frame c b hb x (fun _ => false) (fun _ => false) t) (fun _ => false)))=
      Qatlib.Foundations.PureStateMath.Ket (join (frame c b hb x (fun _ => false) (fun _ => false) t) (fun _ => false)) := by
  apply spillList_zero
  · intro j
    exact (join_left _ _ _).trans ((frame_left c b hb x (fun _ => false) (fun _ => false) t _).trans
      (RegisteredFrame.pack_selector (massWidth c) b hb (fun _ => false) (fun _ => false) (fun _ => false) t j))
  · intro j; exact join_right _ _ j

def transferWord (c b : ℕ) (hb : 0<b) := spillWord c b hb++targetMove c b hb
private theorem transfer_ideal_basis (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) (t : Bool)
    (hx : x (branchSlot c)=false) :
    ApplyGate (finiteCodeWordMatrix (width c b hb+b) (transferWord c b hb))
      (zeroExtension (width c b hb) b *ᵥ Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _ => false) (fun _ => false) t))=
      zeroExtension (width c b hb) b *ᵥ
        Qatlib.Foundations.PureStateMath.Ket (frame c b hb (Function.update x (branchSlot c) t) (fun _ => false) (fun _ => false) false) := by
  rw [transferWord,finiteWordMatrix_append,applyGate_mul,zeroExtension_ket,spill_ideal_basis]
  have hl:=(moveWord_resources (treeTarget c b hb) (treePrefix c b hb) (treeTarget_prefix_ne c b hb)).1
  have h:=congrArg (fun A => A *ᵥ Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _ => false) (fun _ => false) t))
    (word_extension (width c b hb) b (targetMove c b hb) hl)
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,zeroExtension_ket] at h
  have ht:=targetMove_basis c b hb x (fun _ => false) t hx
  change finiteCodeWordMatrix (width c b hb) (targetMove c b hb) *ᵥ Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _ => false) (fun _ => false) t)=_ at ht
  rw [ht] at h
  exact h

-- Two exact injective banks: root input prefix0 and child input target0.
def leafBank (c : ℕ) (x : Reg (4*c)) (p : Bool) : Reg (bankWidth c) := join x (fun _ : Fin 1 => p)
private theorem leafBank_prefix (c : ℕ) (x : Reg (4*c)) (p : Bool) : leafBank c x p (branchSlot c)=p :=
  join_right x (fun _ : Fin 1 => p) 0
private theorem leafBank_injective (c : ℕ) : Function.Injective (fun v : Bool × Reg (4*c) => leafBank c v.2 v.1) := by
  intro v u h
  apply Prod.ext
  · simpa only [leafBank_prefix] using congrFun h (branchSlot c)
  · funext i; simpa only [leafBank,join_left] using congrFun h (i.castAdd 1)
private theorem leafBank_update (c : ℕ) (x : Reg (4*c)) (p q : Bool) :
    Function.update (leafBank c x p) (branchSlot c) q=leafBank c x q := by
  exact join_update_right x (fun _ : Fin 1 => p) 0 q |>.trans (by
    apply congrArg (join x); funext i; have hi : i=0 := Fin.ext (by omega); subst i; rfl)
noncomputable def beforeRoot (c : ℕ) : Matrix (Bool × Reg (bankWidth c)) (Bool × Reg (4*c)) ℂ :=
  fun r v => if r=(v.1,leafBank c v.2 false) then 1 else 0
noncomputable def afterRoot (c : ℕ) : Matrix (Bool × Reg (bankWidth c)) (Bool × Reg (4*c)) ℂ :=
  fun r v => if r=(false,leafBank c v.2 v.1) then 1 else 0
private theorem beforeRoot_ket (c : ℕ) (v : Bool × Reg (4*c)) :
    beforeRoot c *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket (v.1,leafBank c v.2 false) := by
  funext r; simp [beforeRoot,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
private theorem afterRoot_ket (c : ℕ) (v : Bool × Reg (4*c)) :
    afterRoot c *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket (false,leafBank c v.2 v.1) := by
  funext r; simp [afterRoot,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
private theorem beforeRoot_gram (c : ℕ) : (beforeRoot c).conjTranspose*beforeRoot c=1 := by
  have hf : Function.Injective (fun v : Bool × Reg (4*c) => (v.1,leafBank c v.2 false)) := by
    intro v u h
    have he:=leafBank_injective c (a₁:=(false,v.2)) (a₂:=(false,u.2)) (congrArg Prod.snd h)
    exact Prod.ext (congrArg (fun z : Bool × Reg (bankWidth c) => z.1) h)
      (Prod.mk.inj he).2
  ext a d
  simp [beforeRoot,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]
private theorem afterRoot_gram (c : ℕ) : (afterRoot c).conjTranspose*afterRoot c=1 := by
  have hf : Function.Injective (fun v : Bool × Reg (4*c) => (false,leafBank c v.2 v.1)) := by
    intro v u h; exact leafBank_injective c (congrArg Prod.snd h)
  ext a d
  simp [afterRoot,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]
noncomputable def rootRotations (c : ℕ) : Matrix (Bool × Reg (4*c)) (Bool × Reg (4*c)) ℂ :=
  Matrix.blockDiagonal (fun x : Reg (4*c) => RegisteredFrame.idealRotation (massWidth c) (rootRaw c (leafBank c x false)))
noncomputable def rootCoefficients (c : ℕ) := afterRoot c*rootRotations c
private theorem rootRotations_bound (c : ℕ) : ‖rootRotations c‖≤1 := by
  apply block_bound _ 1 (by norm_num)
  intro x
  have hp:=RegisteredFrame.probability_range (massWidth c) (rootRaw c (leafBank c x false))
    (root_legal c (leafBank c x false)).1 (root_legal c (leafBank c x false)).2
  have hu:=Dyadic.realRotation_unitary _ _ (Dyadic.rational_target_unit_circle _ hp.1 hp.2 false false)
  exact contraction _ (Matrix.mem_unitaryGroup_iff'.mp hu)
private theorem rootCoefficients_bound (c : ℕ) : ‖rootCoefficients c‖≤1 :=
  (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (contraction _ (afterRoot_gram c))
    (rootRotations_bound c) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))

private theorem allInputs_ket (c b : ℕ) (hb : 0<b) (v : Bool × Reg (bankWidth c)) :
    allInputs c b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket (frame c b hb v.2 (fun _ => false) (fun _ => false) v.1) := by
  funext r; simp [allInputs,inputColumns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
private theorem rootIdeal_ket (c b : ℕ) (hb : 0<b) (v : Bool × Reg (bankWidth c)) :
    rootIdeal c b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket v=
      RegisteredFrame.idealRotation (massWidth c) (rootRaw c v.2) false v.1 •
        Qatlib.Foundations.PureStateMath.Ket (frame c b hb v.2 (fun _ => false) (fun _ => false) false)+
      RegisteredFrame.idealRotation (massWidth c) (rootRaw c v.2) true v.1 •
        Qatlib.Foundations.PureStateMath.Ket (frame c b hb v.2 (fun _ => false) (fun _ => false) true) := by
  have he : rootIdeal c b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket v=
      (columns c b hb v.2 (fun _ => false)*RegisteredFrame.targetModel b
        (RegisteredFrame.idealRotation (massWidth c) (rootRaw c v.2))*RegisteredFrame.zeroColumns b) *ᵥ Qatlib.Foundations.PureStateMath.Ket v.1 := by
    funext r; simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,rootIdeal]
  rw [he]
  rw [← Matrix.mulVec_mulVec,RegisteredFrame.zeroColumns_ket,← Matrix.mulVec_mulVec,
    RegisteredFrame.targetModel_ket,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
    columns_ket,columns_ket]
private theorem rootRotations_ket (c : ℕ) (v : Bool × Reg (4*c)) :
    rootRotations c *ᵥ Qatlib.Foundations.PureStateMath.Ket v=
      RegisteredFrame.idealRotation (massWidth c) (rootRaw c (leafBank c v.2 false)) false v.1 • Qatlib.Foundations.PureStateMath.Ket (false,v.2)+
      RegisteredFrame.idealRotation (massWidth c) (rootRaw c (leafBank c v.2 false)) true v.1 • Qatlib.Foundations.PureStateMath.Ket (true,v.2) := by
  funext r
  simp only [mulVec_ket_apply]
  rcases r with ⟨t,x⟩
  by_cases hx : x=v.2
  · subst x; cases t <;> simp [rootRotations,Matrix.blockDiagonal_apply,Qatlib.Foundations.PureStateMath.Ket,Prod.ext_iff]
  · cases t <;> simp [rootRotations,Matrix.blockDiagonal_apply,Qatlib.Foundations.PureStateMath.Ket,Prod.ext_iff,hx]

theorem transferRoot_columns (c b : ℕ) (hb : 0<b) :
    finiteCodeWordMatrix (width c b hb+b) (transferWord c b hb)*
      zeroExtension (width c b hb) b*rootIdeal c b hb*beforeRoot c=
      zeroExtension (width c b hb) b*allInputs c b hb*rootCoefficients c := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  simp only [rootCoefficients,← Matrix.mulVec_mulVec,beforeRoot_ket,rootIdeal_ket,
    rootRotations_ket,Matrix.mulVec_add,Matrix.mulVec_smul,afterRoot_ket,allInputs_ket]
  have h (t : Bool) := transfer_ideal_basis c b hb (leafBank c v.2 false) t (leafBank_prefix c v.2 false)
  simp only [ApplyGate,leafBank_update] at h
  rw [h false,h true]

private theorem spillList_resources (c b : ℕ) (hb : 0<b) (js : List (Fin b)) :
    finiteWordLegal (width c b hb+b) (spillList c b hb js)=true ∧
      (spillList c b hb js).length=2*js.length := by
  induction js with
  | nil => simp [spillList,finiteWordLegal]
  | cons j js ih =>
    have h:=moveWord_resources (spillSource c b hb j) (spillDest c b hb j) (spill_ne c b hb j)
    change finiteWordLegal _ (moveWord _ _++spillList c b hb js)=true ∧
      (moveWord _ _++spillList c b hb js).length=2*(j::js).length
    simp only [finiteWordLegal,List.all_append,Bool.and_eq_true] at h ih ⊢
    exact ⟨⟨h.1,ih.1⟩,by rw [List.length_append,h.2,ih.2,List.length_cons]; omega⟩
theorem transferWord_resources (c b : ℕ) (hb : 0<b) :
    finiteWordLegal (width c b hb+b) (transferWord c b hb)=true ∧
    (transferWord c b hb).length=2*(b+1) := by
  have hs:=spillList_resources c b hb (List.finRange b)
  have ht:=moveWord_resources (treeTarget c b hb) (treePrefix c b hb) (treeTarget_prefix_ne c b hb)
  have hl:=word_legal (n:=width c b hb) (k:=b) (targetMove c b hb) ht.1
  refine ⟨?_,?_⟩
  · simpa only [transferWord,spillWord,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨hs.1,hl⟩
  · simp only [transferWord,List.length_append,spillWord,hs.2,List.length_finRange,targetMove,ht.2]; omega

def twoDepthWord (c b : ℕ) (hb : 0<b) := rootWord c b hb++transferWord c b hb++word c b hb
noncomputable def twoInputs (c b : ℕ) (hb : 0<b) := zeroExtension (width c b hb) b*allInputs c b hb*beforeRoot c
noncomputable def twoIdeal (c b : ℕ) (hb : 0<b) := zeroExtension (width c b hb) b*allIdeal c b hb*rootCoefficients c

theorem twoDepth_resources (c b : ℕ) (hb : 0<b) :
    finiteWordLegal (width c b hb+b) (twoDepthWord c b hb)=true ∧
    QueryCount (finiteCodeCircuit (width c b hb+b) (twoDepthWord c b hb))=0 ∧
    GateCount (finiteCodeCircuit (width c b hb+b) (twoDepthWord c b hb))=(twoDepthWord c b hb).length ∧
    (twoDepthWord c b hb).length=2*(rootLoad c b hb).length+2*(load c b hb).length+
      2*(RegisteredFrame.full (massWidth c) b hb).length+2*(b+1) := by
  have hr:=rootWord_resources c b hb
  have hc:=word_resources c b hb
  have hp:=transferWord_resources c b hb
  have hrl:=word_legal (n:=width c b hb) (k:=b) _ hr.1
  have hcl:=word_legal (n:=width c b hb) (k:=b) _ hc.1
  have hl : finiteWordLegal (width c b hb+b) (twoDepthWord c b hb)=true := by
    simpa only [twoDepthWord,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨⟨hrl,hp.1⟩,hcl⟩
  refine ⟨hl,(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2,?_⟩
  simp only [twoDepthWord,List.length_append,hr.2.2.2,hc.2.2.2.1,hp.2]
  omega

private theorem norm_mul_left {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (F : Matrix A B ℂ) (G : Matrix B C ℂ) (hF : ‖F‖≤1) : ‖F*G‖≤‖G‖ :=
  (Matrix.l2_opNorm_mul F G).trans (mul_le_of_le_one_left (norm_nonneg _) hF)
private theorem norm_mul_right {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (F : Matrix A B ℂ) (G : Matrix B C ℂ) (hG : ‖G‖≤1) : ‖F*G‖≤‖F‖ :=
  (Matrix.l2_opNorm_mul F G).trans (mul_le_of_le_one_right (norm_nonneg _) hG)
private theorem legalWord_bound (L : ℕ) (gs : List FiniteGateCode) (h : finiteWordLegal L gs=true) :
    ‖finiteCodeWordMatrix L gs‖≤1 :=
  contraction _ (Matrix.mem_unitaryGroup_iff'.mp (finite_code_word_determinant_invariant L gs h).1)

private theorem root_error_bound (c b : ℕ) (hb : 0<b) (hb2 : 2≤b) :
    ‖finiteCodeWordMatrix (width c b hb) (rootWord c b hb)*allInputs c b hb-rootIdeal c b hb‖≤
      12/((2^b : ℕ) : ℝ) := by
  rw [rootError_factor]
  apply (norm_mul_left _ _ (contraction _ (jointColumns_gram c b hb))).trans
  exact block_bound _ _ (by positivity) (fun x =>
    RegisteredFrame.smallError_bound (massWidth c) b hb hb2 ⟨rootRaw c x,root_legal c x⟩)
private theorem child_error_bound (c b : ℕ) (hb : 0<b) (hb2 : 2≤b) :
    ‖finiteCodeWordMatrix (width c b hb) (word c b hb)*allInputs c b hb-allIdeal c b hb‖≤
      12/((2^b : ℕ) : ℝ) := by
  rw [allError_factor]
  apply (norm_mul_left _ _ (contraction _ (jointColumns_gram c b hb))).trans
  exact block_bound _ _ (by positivity) (fun x =>
    RegisteredFrame.smallError_bound (massWidth c) b hb hb2 ⟨returnedRaw c x,returned_legal c x⟩)

theorem twoError_factor (c b : ℕ) (hb : 0<b) :
    finiteCodeWordMatrix (width c b hb+b) (twoDepthWord c b hb)*twoInputs c b hb-twoIdeal c b hb=
      finiteCodeWordMatrix (width c b hb+b) (word c b hb)*
        finiteCodeWordMatrix (width c b hb+b) (transferWord c b hb)*zeroExtension (width c b hb) b*
          (finiteCodeWordMatrix (width c b hb) (rootWord c b hb)*allInputs c b hb-rootIdeal c b hb)*beforeRoot c+
      zeroExtension (width c b hb) b*
        (finiteCodeWordMatrix (width c b hb) (word c b hb)*allInputs c b hb-allIdeal c b hb)*rootCoefficients c := by
  have hr:=word_extension (width c b hb) b (rootWord c b hb) (rootWord_resources c b hb).1
  have hc:=word_extension (width c b hb) b (word c b hb) (word_resources c b hb).1
  have hroot : finiteCodeWordMatrix (width c b hb+b) (rootWord c b hb)*
      (zeroExtension (width c b hb) b*(allInputs c b hb*beforeRoot c))=
      zeroExtension (width c b hb) b*(finiteCodeWordMatrix (width c b hb) (rootWord c b hb)*(allInputs c b hb*beforeRoot c)) := by
    rw [← Matrix.mul_assoc,hr,Matrix.mul_assoc]
  have hactual : finiteCodeWordMatrix (width c b hb+b) (twoDepthWord c b hb)*twoInputs c b hb=
      finiteCodeWordMatrix (width c b hb+b) (word c b hb)*
        finiteCodeWordMatrix (width c b hb+b) (transferWord c b hb)*zeroExtension (width c b hb) b*
        (finiteCodeWordMatrix (width c b hb) (rootWord c b hb)*allInputs c b hb)*beforeRoot c := by
    simp only [twoDepthWord,finiteWordMatrix_append,twoInputs,Matrix.mul_assoc]
    rw [hroot]
  have hmid : finiteCodeWordMatrix (width c b hb+b) (word c b hb)*
      finiteCodeWordMatrix (width c b hb+b) (transferWord c b hb)*zeroExtension (width c b hb) b*
        rootIdeal c b hb*beforeRoot c=
      zeroExtension (width c b hb) b*finiteCodeWordMatrix (width c b hb) (word c b hb)*
        allInputs c b hb*rootCoefficients c := by
    calc
      _=finiteCodeWordMatrix (width c b hb+b) (word c b hb)*
          (finiteCodeWordMatrix (width c b hb+b) (transferWord c b hb)*zeroExtension (width c b hb) b*rootIdeal c b hb*beforeRoot c) := by simp only [Matrix.mul_assoc]
      _=_ := by rw [transferRoot_columns]; simp only [← Matrix.mul_assoc,hc]
  rw [hactual]
  simp only [twoIdeal,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc]
  rw [hmid]
  abel

/-- The actual root, paid transfer of every selector/target, then the actual
child layer, on the same four original leaf counts. Every physical row is
retained. Initial prefix, source scratch, selectors and spill are zero. -/
theorem twoDepth_reference_error {R : Type} [Fintype R] [DecidableEq R]
    (c b : ℕ) (hb : 0<b) (hb2 : 2≤b) :
    ‖((finiteCodeWordMatrix (width c b hb+b) (twoDepthWord c b hb)*twoInputs c b hb-twoIdeal c b hb) ⊗ₖ
      (1 : Matrix R R ℂ))‖≤24/((2^b : ℕ) : ℝ) := by
  have hE:=contraction _ (zeroExtension_gram (width c b hb) b)
  have hJ:=contraction _ (beforeRoot_gram c)
  have hC:=rootCoefficients_bound c
  have hU:=legalWord_bound (width c b hb+b) (word c b hb)
    (word_legal (n:=width c b hb) (k:=b) _ (word_resources c b hb).1)
  have hP:=legalWord_bound (width c b hb+b) (transferWord c b hb) (transferWord_resources c b hb).1
  have hleft : ‖finiteCodeWordMatrix (width c b hb+b) (word c b hb)*
      finiteCodeWordMatrix (width c b hb+b) (transferWord c b hb)*zeroExtension (width c b hb) b‖≤1 :=
    (norm_mul_right _ _ hE).trans ((norm_mul_right _ _ hP).trans hU)
  have hbase : ‖finiteCodeWordMatrix (width c b hb+b) (twoDepthWord c b hb)*twoInputs c b hb-twoIdeal c b hb‖≤
      12/((2^b : ℕ) : ℝ)+12/((2^b : ℕ) : ℝ) := by
    rw [twoError_factor]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact (norm_mul_right _ _ hJ).trans ((norm_mul_left _ _ hleft).trans (root_error_bound c b hb hb2))
    · exact (norm_mul_right _ _ hC).trans ((norm_mul_left _ _ hE).trans (child_error_bound c b hb hb2))
  have hI : ‖(1 : Matrix R R ℂ)‖≤1 := by
    apply IsStarProjection.norm_le
    rw [isStarProjection_iff']; simp
  calc
    _≤‖finiteCodeWordMatrix (width c b hb+b) (twoDepthWord c b hb)*twoInputs c b hb-twoIdeal c b hb‖*‖(1 : Matrix R R ℂ)‖ := l2_norm_kronecker_le _ _
    _≤‖finiteCodeWordMatrix (width c b hb+b) (twoDepthWord c b hb)*twoInputs c b hb-twoIdeal c b hb‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hI
    _≤12/((2^b : ℕ) : ℝ)+12/((2^b : ℕ) : ℝ) := hbase
    _=24/((2^b : ℕ) : ℝ) := by ring

-- Identification of the ideal two-level preparation, separately from its
-- arbitrary-first-target isometry/error contract.
noncomputable def massRotation (l r : ℕ) : Matrix Bool Bool ℂ :=
  Dyadic.realRotation (if l+r=0 then 1 else Real.sqrt ((l : ℝ)/(l+r)))
    (if l+r=0 then 0 else Real.sqrt ((r : ℝ)/(l+r)))
private theorem massRotation_eq (w : ℕ) (raw : Reg (2*w)) (l r : ℕ)
    (hp : RegisteredFrame.probability w raw=if l+r=0 then 0 else (r : ℚ)/(l+r)) :
    RegisteredFrame.idealRotation w raw=massRotation l r := by
  rw [RegisteredFrame.idealRotation,hp]
  by_cases h : l+r=0
  · simp [massRotation,h,Dyadic.signedRoot]
  · have hc : (1-(r : ℚ)/(l+r) : ℚ)= (l : ℚ)/(l+r) := by
      have hzq : (l : ℚ)+r≠0 := by exact_mod_cast h
      field_simp; ring
    simp only [if_neg h,hc,Dyadic.signedRoot,Bool.false_eq_true,if_false,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_add,massRotation]

private theorem root_probability (c : ℕ) (x : Reg (bankWidth c)) :
    RegisteredFrame.probability (massWidth c) (rootRaw c x)=
      if booleanWordLSBValue (massWidth c) (rootTotal c x)=0 then 0 else
        (booleanWordLSBValue (massWidth c) (rootRight c x) : ℚ)/
          (booleanWordLSBValue (massWidth c) (rootTotal c x) : ℚ) := by
  have hl : booleanWordAdderLeft (massWidth c) (rootRaw c x)=rootNumerator c x := by
    funext j; simp [rootRaw,booleanWordAdderLeft,booleanWordAdderInput,j.isLt]
  have hr : booleanWordAdderRight (massWidth c) (rootRaw c x)=rootDenominator c x := by
    funext j; simp [rootRaw,booleanWordAdderRight,booleanWordAdderInput]
  rw [RegisteredFrame.probability,hl,hr]
  by_cases h : booleanWordLSBValue (massWidth c) (rootTotal c x)=0
  · simp [rootNumerator,rootDenominator,h,zero_value,one_value]
  · simp [rootNumerator,rootDenominator,h]

def leafMass (c : ℕ) (x : Reg (4*c)) (r : Fin 4) :=
  booleanWordLSBValue (massWidth c) (leafBits c (leafBank c x false) r)
private theorem leafMass_bank (c : ℕ) (x : Reg (4*c)) (p : Bool) (r : Fin 4) :
    booleanWordLSBValue (massWidth c) (leafBits c (leafBank c x p) r)=leafMass c x r := by
  rw [leaf_value,leafMass,leaf_value]
  congr 1
  funext j
  have hj : (leafSlot c r j).val<4*c := by
    have hr:=r.isLt; have hji:=j.isLt; have hrc : r.val*c≤3*c := Nat.mul_le_mul_right c (by omega)
    dsimp only [leafSlot]; omega
  let a : Fin (4*c) := ⟨(leafSlot c r j).val,hj⟩
  have he : leafSlot c r j=a.castAdd 1 := Fin.ext rfl
  simp only [he,leafBank,join_left]

def leftMass (c : ℕ) (x : Reg (4*c)) := leafMass c x 0+leafMass c x 1
def rightMass (c : ℕ) (x : Reg (4*c)) := leafMass c x 2+leafMass c x 3
def totalMass (c : ℕ) (x : Reg (4*c)) := leftMass c x+rightMass c x

theorem root_ideal_rotation (c : ℕ) (x : Reg (4*c)) :
    RegisteredFrame.idealRotation (massWidth c) (rootRaw c (leafBank c x false))=
      massRotation (leftMass c x) (rightMass c x) := by
  apply massRotation_eq
  rw [root_probability,rootTotal_value,rootRight,parent_value]
  simp only [leafMass_bank,leftMass,rightMass,Nat.cast_add,add_assoc]

theorem child_ideal_rotation (c : ℕ) (x : Reg (4*c)) (p : Bool) :
    RegisteredFrame.idealRotation (massWidth c) (returnedRaw c (leafBank c x p))=
      if p then massRotation (leafMass c x 2) (leafMass c x 3)
      else massRotation (leafMass c x 0) (leafMass c x 1) := by
  have hp:=chosen_probability c (leafBank c x p)
  rw [choose_value] at hp
  cases p <;> simp only [parent,right,leafBank_prefix,Bool.false_eq_true,if_false,if_true,
    parent_value,leafMass_bank] at hp ⊢ <;> apply massRotation_eq <;> simpa only [Nat.cast_add] using hp

private theorem massRotation_column (l r : ℕ) (q : Bool) :
    massRotation l r q false=
      ((if l+r=0 then (if q then 0 else 1) else Real.sqrt (((if q then r else l : ℕ) : ℝ)/(l+r))) : ℂ) := by
  by_cases h : l+r=0
  · simp only [massRotation,if_pos h]
    cases q <;> simp [Dyadic.realRotation,PauliX,PauliZ,permMatrix]
  · simp only [massRotation,if_neg h]
    cases q <;> simp [Dyadic.realRotation,Matrix.mul_apply,PauliX,PauliZ,permMatrix]

/-- A zero parent contributes no ideal branch when the root total is positive;
its executed child guard still remains part of the actual circuit. -/
private theorem sqrt_mass_split (a parent total : ℕ) (ha : a≤parent) (ht : 0<total) :
    Real.sqrt ((parent : ℝ)/total)*
      (if parent=0 then (1 : ℝ) else Real.sqrt ((a : ℝ)/parent))=
      Real.sqrt ((a : ℝ)/total) := by
  by_cases hp : parent=0
  · have hz : a=0 := by omega
    simp [hp,hz]
  · rw [if_neg hp,← Real.sqrt_mul (div_nonneg (by positivity) (by positivity))]
    congr 1
    have hp' : (parent : ℝ)≠0 := by exact_mod_cast hp
    field_simp

/-- Label p is the root/MSB choice; q is the child/LSB choice. -/
noncomputable def leafAmplitude (c : ℕ) (x : Reg (4*c)) (p q : Bool) : ℂ :=
  massRotation (leftMass c x) (rightMass c x) p false*
    (if p then massRotation (leafMass c x 2) (leafMass c x 3)
      else massRotation (leafMass c x 0) (leafMass c x 1)) q false

private theorem mass_rotation_split (l r total : ℕ) (q : Bool) (ht : 0<total) :
    (Real.sqrt (((l+r : ℕ) : ℝ)/total) : ℂ)*massRotation l r q false=
      (Real.sqrt (((if q then r else l : ℕ) : ℝ)/total) : ℂ) := by
  rw [massRotation_column]
  by_cases hz : l+r=0
  · have hl : l=0 := by omega
    have hr : r=0 := by omega
    simp [hl,hr]
  · rw [if_neg hz,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    simpa only [if_neg hz,Nat.cast_add] using
      sqrt_mass_split (if q then r else l) (l+r) total (by cases q <;> simp) ht

theorem leafAmplitude_normalized (c : ℕ) (x : Reg (4*c)) (p q : Bool)
    (ht : 0<totalMass c x) :
    leafAmplitude c x p q=
      (Real.sqrt ((leafMass c x (if p then (if q then 3 else 2) else (if q then 1 else 0)) : ℝ)/totalMass c x) : ℂ) := by
  have ht0 : leftMass c x+rightMass c x≠0 := by unfold totalMass at ht; omega
  unfold leafAmplitude
  rw [massRotation_column]
  simp only [if_neg ht0]
  cases p <;> cases q
  · simpa [leftMass,totalMass,Nat.cast_add] using
      mass_rotation_split (leafMass c x 0) (leafMass c x 1) (totalMass c x) false ht
  · simpa [leftMass,totalMass,Nat.cast_add] using
      mass_rotation_split (leafMass c x 0) (leafMass c x 1) (totalMass c x) true ht
  · simpa [rightMass,totalMass,Nat.cast_add] using
      mass_rotation_split (leafMass c x 2) (leafMass c x 3) (totalMass c x) false ht
  · simpa [rightMass,totalMass,Nat.cast_add] using
      mass_rotation_split (leafMass c x 2) (leafMass c x 3) (totalMass c x) true ht

private theorem allIdeal_ket (c b : ℕ) (hb : 0<b) (v : Bool × Reg (bankWidth c)) :
    allIdeal c b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket v=
      RegisteredFrame.idealRotation (massWidth c) (returnedRaw c v.2) false v.1 •
        Qatlib.Foundations.PureStateMath.Ket (frame c b hb v.2 (fun _ => false) (fun _ => false) false)+
      RegisteredFrame.idealRotation (massWidth c) (returnedRaw c v.2) true v.1 •
        Qatlib.Foundations.PureStateMath.Ket (frame c b hb v.2 (fun _ => false) (fun _ => false) true) := by
  have he : allIdeal c b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket v=
      (columns c b hb v.2 (fun _ => false)*RegisteredFrame.targetModel b
        (RegisteredFrame.idealRotation (massWidth c) (returnedRaw c v.2))*RegisteredFrame.zeroColumns b) *ᵥ Qatlib.Foundations.PureStateMath.Ket v.1 := by
    funext r; simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,allIdeal]
  rw [he,← Matrix.mulVec_mulVec,RegisteredFrame.zeroColumns_ket,← Matrix.mulVec_mulVec,
    RegisteredFrame.targetModel_ket,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
    columns_ket,columns_ket]
def leafOutput (c b : ℕ) (hb : 0<b) (x : Reg (4*c)) (p q : Bool) : Reg (width c b hb+b) :=
  join (frame c b hb (leafBank c x p) (fun _ => false) (fun _ => false) q) (fun _ => false)

theorem twoIdeal_preparation (c b : ℕ) (hb : 0<b) (x : Reg (4*c)) :
    twoIdeal c b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,x)=
      ∑ p : Bool, ∑ q : Bool, leafAmplitude c x p q • Qatlib.Foundations.PureStateMath.Ket (leafOutput c b hb x p q) := by
  simp only [twoIdeal,rootCoefficients,← Matrix.mulVec_mulVec,rootRotations_ket,
    Matrix.mulVec_add,Matrix.mulVec_smul,afterRoot_ket,allIdeal_ket,zeroExtension_ket]
  simp only [Fintype.sum_bool,leafAmplitude,leafOutput,root_ideal_rotation,
    child_ideal_rotation,Bool.false_eq_true,if_true,if_false,smul_add,smul_smul]
  abel

theorem twoIdeal_normalized (c b : ℕ) (hb : 0<b) (x : Reg (4*c)) (ht : 0<totalMass c x) :
    twoIdeal c b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,x)=
      ∑ p : Bool, ∑ q : Bool,
        (Real.sqrt ((leafMass c x (if p then (if q then 3 else 2) else (if q then 1 else 0)) : ℝ)/totalMass c x) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (leafOutput c b hb x p q) := by
  rw [twoIdeal_preparation]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [leafAmplitude_normalized c x p q ht]

theorem twoIdeal_zero_total (c b : ℕ) (hb : 0<b) (x : Reg (4*c)) (ht : totalMass c x=0) :
    twoIdeal c b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,x)=Qatlib.Foundations.PureStateMath.Ket (leafOutput c b hb x false false) := by
  have h0 : leafMass c x 0=0 := by unfold totalMass leftMass rightMass at ht; omega
  have h1 : leafMass c x 1=0 := by unfold totalMass leftMass rightMass at ht; omega
  have h2 : leafMass c x 2=0 := by unfold totalMass leftMass rightMass at ht; omega
  have h3 : leafMass c x 3=0 := by unfold totalMass leftMass rightMass at ht; omega
  rw [twoIdeal_preparation]
  simp [leafAmplitude,leftMass,rightMass,h0,h1,h2,h3,
    massRotation,Dyadic.realRotation,PauliX,PauliZ,permMatrix]

/-- The two label bits are actual physical prefix/target wires. -/
theorem leafOutput_labels (c b : ℕ) (hb : 0<b) (x : Reg (4*c)) (p q : Bool) :
    leafOutput c b hb x p q ((treePrefix c b hb).castAdd b)=p ∧
      leafOutput c b hb x p q ((treeTarget c b hb).castAdd b)=q := by
  constructor
  · exact (join_left _ _ _).trans ((frame_input c b hb (leafBank c x p) (fun _ => false) (fun _ => false) q (branchSlot c)).trans
      (leafBank_prefix c x p))
  · exact (join_left _ _ _).trans ((frame_left c b hb (leafBank c x p) (fun _ => false) (fun _ => false) q _).trans
      (RegisteredFrame.pack_target (massWidth c) b hb (fun _ => false) (fun _ => false) (fun _ => false) q))

theorem twoInputs_gram (c b : ℕ) (hb : 0<b) : (twoInputs c b hb).conjTranspose*twoInputs c b hb=1 := by
  have gram_mul {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (F : Matrix A B ℂ) (G : Matrix B C ℂ) (hF : F.conjTranspose*F=1)
      (hG : G.conjTranspose*G=1) : (F*G).conjTranspose*(F*G)=1 := by
    calc
      _=G.conjTranspose*((F.conjTranspose*F)*G) := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _=1 := by rw [hF,Matrix.one_mul,hG]
  exact gram_mul _ _ (gram_mul _ _ (zeroExtension_gram (width c b hb) b) (allInputs_gram c b hb)) (beforeRoot_gram c)

theorem twoDepth_length_bound (c b : ℕ) (hb : 0<b) :
    (twoDepthWord c b hb).length≤4*(30*(32*massWidth c+8)+2*massWidth c)+
      2*(2*(30*(256*b*(massWidth c+b+3)^2+10*massWidth c+65*b+65)+5*b+3)+
        3*(2400*(b+1)+736)+134*b+78)+2*(b+1) := by
  rw [(twoDepth_resources c b hb).2.2.2]
  have hr:=(rootLoad_resources c b hb).2.2.2
  have hc:=(load_resources c b hb).2.2.2
  have hf:=(RegisteredFrame.full_resources (massWidth c) b hb).2.2.2.2
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredTree
