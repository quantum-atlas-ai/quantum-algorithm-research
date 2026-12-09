import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeDispatchModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeChronology
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerEmbedding
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QueryComplexity.DegreeMethod.NatReadEmit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Executions of the fixed field-staging and native-request table. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeDispatch
open Matrix Turing



/-- This is only the classical projection of the actual fixed table.
Every interaction is a stopping boundary, rather than a free known gate. -/
def classicalProgram : Label → TM2.Stmt (fun _ : Bank => Bool) Label Local := fun l =>
  match code l with
  | .classical body => body
  | _ => .halt

private theorem frame_eq {K : Type} [DecidableEq K]
    (ports : K → Bank) (saved target : Bank → Bits) (data : K → Bits)
    (hinj : Function.Injective ports)
    (hat : ∀ k,target (ports k)=data k)
    (hout : ∀ bank,(∀ k,ports k≠bank) → target bank=saved bank) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame ports saved data=target := by
  classical
  funext bank
  by_cases hh : ∃ k,ports k=bank
  · obtain ⟨k,rfl⟩ := hh
    exact (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at ports saved data hinj k).trans (hat k).symm
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame,dif_neg hh]
    exact (hout bank (fun k he => hh ⟨k,he⟩)).symm

private theorem call_run {K Δ CalleeLocal : Type} [DecidableEq K]
    (ports : K → Bank) (label : Δ → Label) (returnTo : Label)
    (get : Local → CalleeLocal) (put : Local → CalleeLocal → Local)
    (hinj : Function.Injective ports)
    (hget : ∀ v s,get (put v s)=s)
    (hput : ∀ v s t,put (put v s) t=put v t)
    (hself : ∀ v,put v (get v)=v)
    (callee : Δ → TM2.Stmt (fun _ : K => Bool) Δ CalleeLocal)
    (hcode : ∀ l,classicalProgram (label l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt ports label returnTo get put (callee l))
    (l : Δ) (v : Local) (S : Bank → Bits) (ticks : ℕ)
    (last : TM2.Cfg (fun _ : K => Bool) Δ CalleeLocal)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun callee ticks
      ⟨some l,get v,fun k => S (ports k)⟩=some last) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram ticks ⟨some (label l),v,S⟩ =
      some (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg label returnTo put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame ports S) v last) := by
  have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame ports S (fun k => S (ports k))=S :=
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same ports S _ hinj (fun _ => rfl)
  obtain ⟨hN,_⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution ports label returnTo get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame ports S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at ports S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update ports S data hinj k bits)
    hget hput callee classicalProgram hcode v ticks _ _ hr
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hself] using hN

private theorem drain_call (bank : Bank) (label : Fin 1 → Label) (ret : Label)
    (hcode : ∀ l,classicalProgram (label l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode bank) label ret
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l))
    (S : Bank → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram ((S bank).length+1) ⟨some (label 0),v,S⟩ =
      some ⟨some ret,putIO v none,Function.update S bank []⟩ := by
  have hi : Function.Injective (drainCode bank) := by
    intro a b _; exact Subsingleton.elim a b
  have hsel : (fun k => S (drainCode bank k))=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (S bank) := rfl
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (S bank) (getIO v)
  rw [←hsel] at hr
  have hh := call_run (drainCode bank) label ret getIO putIO hi
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram hcode 0 v S ((S bank).length+1) _ hr
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (drainCode bank) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []) =
      Function.update S bank [] := by
    apply frame_eq _ _ _ _ hi
    · intro k; simp [drainCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
    · intro b hb
      have hne : b≠bank := fun he => hb 0 (by simpa [drainCode] using he.symm)
      simp [hne]
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none,hf] using hh

/-- Real field staging. A zero natural has an empty value tape, but still
undergoes the checked delimiter/accept path and yields its actual true flag. -/
theorem read_field (destination : Bank)
    (hd : destination≠.reader ∧ destination≠.markers ∧ destination≠.payload ∧
      destination≠.temporary ∧ destination≠.discard)
    (label : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label → Label) (ret : Label)
    (hcode : ∀ l,classicalProgram (label l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode destination) label ret getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l))
    (n : ℕ) (tail : Bits) (S : Bank → Bits) (v : Local)
    (hr : S .reader=natBits n++tail)
    (hm : S .markers=[]) (hp : S .payload=[]) (hv : S destination=[])
    (ht : S .temporary=[]) (ho : S .discard=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram (7*n.bits.length+10)
      ⟨some (label (.read .unary)),v,S⟩ =
      some ⟨some ret,putRead v ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none),
        Function.update (Function.update (Function.update S .reader tail)
          destination n.bits) .discard (natBits n).reverse⟩ := by
  have hi : Function.Injective (readCode destination) := by
    intro a b hh
    cases a <;> cases b <;> simp_all [readCode]
  have hsel : (fun k => S (readCode destination k))=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store (natBits n++tail) [] [] [] [] [] := by
    funext k; cases k <;> simp [readCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store,hr,hm,hp,hv,ht,ho]
  have hN := Qatlib.Concepts.QueryComplexity.DegreeMethod.NatReadEmit.canonical_execution_exact n tail [] (getRead v)
  rw [←hsel] at hN
  have hRun := call_run (readCode destination) label ret getRead putRead hi
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program hcode (.read .unary) v S (7*n.bits.length+10) _ hN
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (readCode destination) S
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store tail [] [] n.bits [] ((natBits n).reverse++[])) =
      Function.update (Function.update (Function.update S .reader tail)
        destination n.bits) .discard (natBits n).reverse := by
    apply frame_eq _ _ _ _ hi
    · intro k; cases k <;> simp_all [readCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store,ne_comm]
    · intro bank hb
      have hr' : bank≠.reader := fun he => hb .reader (by simpa [readCode] using he.symm)
      have hv' : bank≠destination := fun he => hb .value (by simpa [readCode] using he.symm)
      have ho' : bank≠.discard := fun he => hb .output (by simpa [readCode] using he.symm)
      simp [hr',hv',ho']
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none,hf] using hRun

/-- Proof-side descriptions of the five tapes reached after the real reads.
These functions are not called by the program's classical transition table. -/
theorem readonly_copy (ports : Fin 3 → Bank) (hinj : Function.Injective ports)
    (label : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label → Label) (ret : Label)
    (hcode : ∀ l,classicalProgram (label l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt ports label ret getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l))
    (bits out : Bits) (S : Bank → Bits) (v : Local)
    (hS : ∀ j,S (ports j)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] out j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram (2*bits.length+3)
      ⟨some (label .emit),v,S⟩ =
      some ⟨some ret,putIO v none,Function.update S (ports 2) (bits.reverse++out)⟩ := by
  obtain ⟨hr,_⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete bits out (getIO v)
  have hsel : (fun j => S (ports j))=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] out := funext hS
  rw [←hsel] at hr
  have hh := call_run ports label ret getIO putIO hinj
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program hcode .emit v S (2*bits.length+3) _ hr
  have hdata : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] (bits.reverse++out)=
      Function.update (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] out) 2 (bits.reverse++out) := by
    funext j; fin_cases j <;> rfl
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame ports S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple bits [] (bits.reverse++out))=
      Function.update S (ports 2) (bits.reverse++out) := by
    rw [hdata,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ _ hinj,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same _ _ _ hinj hS]
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none,hf] using hh

theorem transfer_segment (source dest : Bank) (hne : source≠dest)
    (label : Fin 1 → Label) (ret : Label)
    (hcode : ∀ l,classicalProgram (label l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt ![source,dest] label ret
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l))
    (S : Bank → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram ((S source).length+1) ⟨some (label 0),v,S⟩ =
      some ⟨some ret,putIO v none,
        Function.update (Function.update S source []) dest
          ((S source).reverse++S dest)⟩ := by
  let ports : Fin 2 → Bank := ![source,dest]
  have hi : Function.Injective ports := by
    intro a b hh
    fin_cases a <;> fin_cases b <;> simp_all [ports]
  have hsel : (fun k => S (ports k))=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (S source) (S dest) := by
    funext k; fin_cases k <;> rfl
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run (S source) (S dest) (getIO v)
  rw [←hsel] at hr
  have hh := call_run ports label ret getIO putIO hi
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram hcode 0 v S ((S source).length+1) _ hr
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame ports S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] ((S source).reverse++S dest)) =
      Function.update (Function.update S source []) dest
        ((S source).reverse++S dest) := by
    apply frame_eq _ _ _ _ hi
    · intro k; fin_cases k <;> simp [ports,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair,hne]
    · intro bank hb
      have hs : bank≠source := fun he => hb 0 (by simpa [ports] using he.symm)
      have hd : bank≠dest := fun he => hb 1 (by simpa [ports] using he.symm)
      simp [hs,hd]
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none,hf] using hh

def opcodeArguments (op : NativeWord.Opcode) : List ℕ := op.fields.tail
def opcodeValues (op : NativeWord.Opcode) (i : Fin 5) : ℕ :=
  (opcodeArguments op).getD i.val 0
def opcodeTapes (op : NativeWord.Opcode) (i : Fin 5) : Bits :=
  (opcodeValues op i).bits

def opcodeRequest : NativeWord.Opcode → Request
  | .h _ => .known .h
  | .x _ => .known .x
  | .t _ => .known .t
  | .tdg _ => .known .tdg
  | .rzPi _ => .known .rzPi
  | .cx _ _ => .known .cx
  | .rotation _ _ _ _ _ => .known .rotation
  | .pauli _ _ _ => .known .pauli
  | .phase _ _ _ _ => .known .phase
  | .mark => .known .mark
  | .forward => .forward
  | .backward => .backward

def opcodeEvent (op : NativeWord.Opcode) : HybridController.Event :=
  match opcodeRequest op with
  | .known gate => .known gate (opcodeTapes op)
  | .forward => .forward
  | .backward => .backward

theorem opcode_values (op : NativeWord.Opcode) :
    HybridController.argumentValues (opcodeTapes op)=opcodeValues op := by
  funext i
  exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits _

theorem opcode_request_records (op : NativeWord.Opcode) :
    HybridController.requestRecords [opcodeEvent op]=[op] := by
  cases op <;>
    simp [opcodeEvent,opcodeRequest,HybridController.requestRecords,opcode_values,
      HybridController.descriptorOpcode,opcodeValues,opcodeArguments,NativeWord.Opcode.fields,
      HybridController.fin2,HybridController.fin4,Nat.mod_eq_of_lt]
  all_goals first | rfl | (congr 1; omega)

theorem opcode_ports_canonical (op : NativeWord.Opcode) (i : Fin 5) :
    (HybridController.argumentValues (opcodeTapes op) i).bits=opcodeTapes op i := by
  rw [opcode_values]
  rfl

def emptyPorts (S : Bank → Bits) : Bank → Bits
  | .operand _ => []
  | bank => S bank

def clearTicks (S : Bank → Bits) : ℕ :=
  ((S (.operand 0)).length+1)+((S (.operand 1)).length+1)+
    ((S (.operand 2)).length+1)+((S (.operand 3)).length+1)+
    ((S (.operand 4)).length+1)

/-- The five real ports are all erased before a new record, including every
unused port. Their old payload lengths are actually paid for. -/
theorem clear_ports (S : Bank → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram (clearTicks S)
      ⟨some (.clearPorts 0 0),v,S⟩ =
      some ⟨some (.readTag (.read .unary)),putIO v none,emptyPorts S⟩ := by
  let u := putIO v none
  let S₁ := Function.update S (.operand 0) []
  let S₂ := Function.update S₁ (.operand 1) []
  let S₃ := Function.update S₂ (.operand 2) []
  let S₄ := Function.update S₃ (.operand 3) []
  let S₅ := Function.update S₄ (.operand 4) []
  have h₀ := drain_call (.operand 0) (Label.clearPorts 0) (afterClear 0)
    (fun _ => rfl) S v
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram ((S (.operand 0)).length+1)
    ⟨some (.clearPorts 0 0),v,S⟩=some ⟨some (.clearPorts 1 0),u,S₁⟩ at h₀
  have h₁ := drain_call (.operand 1) (Label.clearPorts 1) (afterClear 1)
    (fun _ => rfl) S₁ u
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram ((S (.operand 1)).length+1)
    ⟨some (.clearPorts 1 0),u,S₁⟩=some ⟨some (.clearPorts 2 0),u,S₂⟩ at h₁
  have h₂ := drain_call (.operand 2) (Label.clearPorts 2) (afterClear 2)
    (fun _ => rfl) S₂ u
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram ((S (.operand 2)).length+1)
    ⟨some (.clearPorts 2 0),u,S₂⟩=some ⟨some (.clearPorts 3 0),u,S₃⟩ at h₂
  have h₃ := drain_call (.operand 3) (Label.clearPorts 3) (afterClear 3)
    (fun _ => rfl) S₃ u
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram ((S (.operand 3)).length+1)
    ⟨some (.clearPorts 3 0),u,S₃⟩=some ⟨some (.clearPorts 4 0),u,S₄⟩ at h₃
  have h₄ := drain_call (.operand 4) (Label.clearPorts 4) (afterClear 4)
    (fun _ => rfl) S₄ u
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram ((S (.operand 4)).length+1)
    ⟨some (.clearPorts 4 0),u,S₄⟩=some ⟨some (.readTag (.read .unary)),u,S₅⟩ at h₄
  have hS : S₅=emptyPorts S := by
    funext bank
    cases bank <;> first | rfl | (rename_i i; fin_cases i <;> rfl)
  rw [clearTicks,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,
    h₀,Option.bind_some,h₁,Option.bind_some,h₂,Option.bind_some,h₃,Option.bind_some,
    h₄,hS]

def compareStore (S : Bank → Bits) (bits : Bits) : Bank → Bits :=
  Function.update (Function.update S .headerValue bits) .compareNormal bits

/-- Header agreement is checked by the actual pair of destructive pops.
The terminating empty/empty comparison is a charged source step as well. -/
theorem header_compare (S : Bank → Bits) (bits : Bits) (v : Local) :
    ∃ w,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram (bits.length+1)
        ⟨some .compareHeader,v,compareStore S bits⟩ =
        some ⟨some (.clearPorts 0 0),w,compareStore S []⟩ := by
  induction bits generalizing v with
  | nil =>
    refine ⟨putParserIO (putIO v none) none,?_⟩
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,
      classicalProgram,code,compareStore,putParserIO,putIO]
    funext bank; cases bank <;> rfl
  | cons bit bits ih =>
    let u := putParserIO (putIO v (some bit)) (some bit)
    have hS : Function.update
        (Function.update (compareStore S (bit::bits)) .headerValue bits)
        .compareNormal bits=compareStore S bits := by
      funext bank; cases bank <;> rfl
    have hStep : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram 1
        ⟨some .compareHeader,v,compareStore S (bit::bits)⟩ =
        some ⟨some .compareHeader,u,compareStore S bits⟩ := by
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,classicalProgram,code,
        compareStore,putIO,putParserIO,u]
      exact hS
    obtain ⟨w,hTail⟩ := ih u
    refine ⟨w,?_⟩
    rw [show (bit::bits).length+1=1+(bits.length+1) by simp only [List.length_cons]; omega,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hStep,Option.bind_some,hTail]

def bodyStore (input dimension reader tag discard : Bits) (ports : Fin 5 → Bits) : Bank → Bits
  | .input => input
  | .dimension => dimension
  | .reader => reader
  | .tagValue => tag
  | .discard => discard
  | .operand i => ports i
  | _ => []

private def fieldsBytes (values : List ℕ) : Bits := values.flatMap natBits
private def fieldsTicks (values : List ℕ) : ℕ :=
  (values.map (fun n => 9*n.bits.length+13)).sum

/-- Proof notation for the successive real writes, never a local processor. -/
def writtenFields (slot : Fin 5) : List ℕ → (Fin 5 → Bits) → Fin 5 → Bits
  | [],ports => ports
  | n::ns,ports =>
    if ns=[] then Function.update ports slot n.bits
    else if h : slot.val+1<5 then
      writtenFields ⟨slot.val+1,h⟩ ns (Function.update ports slot n.bits)
    else Function.update ports slot n.bits

private theorem fields_ticks_le (values : List ℕ) :
    fieldsTicks values≤13*(fieldsBytes values).length := by
  induction values with
  | nil => simp [fieldsTicks,fieldsBytes]
  | cons n values ih =>
    simp only [fieldsTicks,List.map_cons,List.sum_cons] at *
    simp only [fieldsBytes,List.flatMap_cons,List.length_append,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length] at *
    omega

private theorem read_body_field (request : Request) (slot more : Fin 5)
    (n : ℕ) (tail input dimension : Bits) (ports : Fin 5 → Bits)
    (hp : ports slot=[]) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram (7*n.bits.length+10)
      ⟨some (.field request slot more (.read .unary)),v,
        bodyStore input dimension (natBits n++tail) [] [] ports⟩ =
      some ⟨some (.fieldDone request slot more),
        putRead v ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none),
        bodyStore input dimension tail [] (natBits n).reverse
          (Function.update ports slot n.bits)⟩ := by
  have hr := read_field (.operand slot) (by simp) (Label.field request slot more)
    (.fieldDone request slot more) (fun _ => rfl) n tail
    (bodyStore input dimension (natBits n++tail) [] [] ports) v rfl rfl rfl hp rfl rfl
  have hs : Function.update (Function.update
      (Function.update (bodyStore input dimension (natBits n++tail) [] [] ports) .reader tail)
      (.operand slot) n.bits) .discard (natBits n).reverse =
      bodyStore input dimension tail [] (natBits n).reverse (Function.update ports slot n.bits) := by
    funext bank
    cases bank <;> try rfl
    rename_i i
    by_cases hi : i=slot
    · subst i; simp [bodyStore]
    · have hbank : Bank.operand i≠Bank.operand slot := by simpa using hi
      simp [bodyStore,hi,hbank]
  rw [hs] at hr
  exact hr

private theorem field_execution (request : Request) (values : List ℕ) (slot more : Fin 5)
    (hlen : values.length=more.val+1) (hfit : slot.val+values.length≤5)
    (input dimension tail : Bits) (ports : Fin 5 → Bits)
    (hempty : ∀ i : Fin 5,slot.val ≤ i.val → ports i=[])
    (v : Local) :
    ∃ w,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram (fieldsTicks values)
        ⟨some (.field request slot more (.read .unary)),v,
          bodyStore input dimension (fieldsBytes values++tail) [] [] ports⟩ =
        some ⟨some (.issue request),w,
          bodyStore input dimension tail [] [] (writtenFields slot values ports)⟩ := by
  induction values generalizing slot more ports v with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons n values ih =>
    let v₁ := putRead v ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)
    let v₂ := putIO v₁ none
    let ports₁ := Function.update ports slot n.bits
    have hR := read_body_field request slot more n (fieldsBytes values++tail)
      input dimension ports (hempty slot le_rfl) v
    have hB : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram 1
        ⟨some (.fieldDone request slot more),v₁,
          bodyStore input dimension (fieldsBytes values++tail) [] (natBits n).reverse ports₁⟩ =
        some ⟨some (.fieldDiscard request slot more 0),v₁,
          bodyStore input dimension (fieldsBytes values++tail) [] (natBits n).reverse ports₁⟩ := by rfl
    have hD := drain_call .discard (Label.fieldDiscard request slot more)
      (afterField request slot more) (fun _ => rfl)
      (bodyStore input dimension (fieldsBytes values++tail) [] (natBits n).reverse ports₁) v₁
    have hs : Function.update
        (bodyStore input dimension (fieldsBytes values++tail) [] (natBits n).reverse ports₁)
        .discard []=bodyStore input dimension (fieldsBytes values++tail) [] [] ports₁ := by
      funext bank; cases bank <;> rfl
    simp only [bodyStore,List.length_reverse,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length,hs] at hD
    have hHead : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram (9*n.bits.length+13)
        ⟨some (.field request slot more (.read .unary)),v,
          bodyStore input dimension (fieldsBytes (n::values)++tail) [] [] ports⟩ =
        some ⟨some (afterField request slot more),v₂,
          bodyStore input dimension (fieldsBytes values++tail) [] [] ports₁⟩ := by
      have hh : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram
          ((7*n.bits.length+10)+1+(2*n.bits.length+1+1))
          ⟨some (.field request slot more (.read .unary)),v,
            bodyStore input dimension (natBits n++(fieldsBytes values++tail)) [] [] ports⟩ =
          some ⟨some (afterField request slot more),v₂,
            bodyStore input dimension (fieldsBytes values++tail) [] [] ports₁⟩ := by
        rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hR,Option.bind_some,hB,Option.bind_some,hD]
      simpa only [show (7*n.bits.length+10)+1+(2*n.bits.length+1+1)=9*n.bits.length+13 by omega,
        fieldsBytes,List.flatMap_cons,List.append_assoc] using hh
    cases values with
    | nil =>
      have hm : more.val=0 := by simp only [List.length_cons,List.length_nil] at hlen; omega
      refine ⟨v₂,?_⟩
      simpa only [fieldsTicks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Nat.add_zero,afterField,if_pos hm,writtenFields,if_true,
        fieldsBytes,List.flatMap_nil,List.append_nil,List.nil_append,ports₁] using hHead
    | cons n' values =>
      have hm : more.val≠0 := by simp only [List.length_cons] at hlen; omega
      have hslt : slot.val+1<5 := by simp only [List.length_cons] at hfit; omega
      let nextSlot : Fin 5 := ⟨slot.val+1,hslt⟩
      let nextMore : Fin 5 := ⟨more.val-1,by have hh:=more.isLt; omega⟩
      have hnext : (n'::values).length=nextMore.val+1 := by
        simp only [List.length_cons] at hlen ⊢
        dsimp [nextMore]
        omega
      have hnextfit : nextSlot.val+(n'::values).length≤5 := by
        dsimp [nextSlot]
        simp only [List.length_cons] at hfit ⊢
        omega
      have hnextempty : ∀ i : Fin 5,nextSlot.val ≤ i.val → ports₁ i=[] := by
        intro i hi
        have hne : i≠slot := by intro he; subst i; dsimp [nextSlot] at hi; omega
        simpa only [ports₁,Function.update_of_ne hne] using hempty i (by dsimp [nextSlot] at hi; omega)
      obtain ⟨w,hTail⟩ := ih nextSlot nextMore hnext hnextfit ports₁ hnextempty v₂
      refine ⟨w,?_⟩
      simp only [afterField,if_neg hm,dif_pos hslt] at hHead
      rw [show fieldsTicks (n::n'::values)=
        (9*n.bits.length+13)+fieldsTicks (n'::values) by rfl,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hHead,Option.bind_some]
      simpa only [writtenFields,List.cons_ne_nil,if_false,dif_pos hslt,ports₁] using hTail

private def tagBits (tag : Fin 13) : Bits :=
  ![[],[true],[false,true],[true,true],[false,false,true],[true,false,true],
    [false,true,true],[true,true,true],[false,false,false,true],[true,false,false,true],
    [false,true,false,true],[true,true,false,true],[false,false,true,true]] tag

private theorem tagBits_eq (tag : Fin 13) : tag.val.bits=tagBits tag := by
  fin_cases tag <;> decide

private def scannedLocal (tag : Fin 13) (v : Local) : Local :=
  {v with io:=none,parser:={v.parser with tag:=⟨tag.val,by omega⟩}}

private theorem body_tag_update (input dimension reader tag discard : Bits)
    (ports : Fin 5 → Bits) (bits : Bits) :
    Function.update (bodyStore input dimension reader tag discard ports) .tagValue bits=
      bodyStore input dimension reader bits discard ports := by
  funext bank; cases bank <;> rfl

private theorem tag_execution (tag : Fin 13)
    (input dimension reader discard : Bits) (ports : Fin 5 → Bits)
    (v : Local) (hv : v.parser.tag=0) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram (tag.val.bits.length+1)
      ⟨some (.tag 0),v,bodyStore input dimension reader tag.val.bits discard ports⟩ =
      some ⟨some .dispatch,scannedLocal tag v,
        bodyStore input dimension reader [] discard ports⟩ := by
  rw [tagBits_eq]
  fin_cases tag <;>
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,TM2.stepAux,classicalProgram,code,bodyStore,
      addTagBit,hv,tagBits,scannedLocal,putIO]
  all_goals first
    | exact congrArg (fun t : Fin 16 => {v.parser with tag:=t}) hv
    | (funext bank; cases bank <;> rfl)

private theorem read_body_tag (n : ℕ) (tail input dimension : Bits)
    (ports : Fin 5 → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram (7*n.bits.length+10)
      ⟨some (.readTag (.read .unary)),v,
        bodyStore input dimension (natBits n++tail) [] [] ports⟩ =
      some ⟨some .tagReady,putRead v ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none),
        bodyStore input dimension tail n.bits (natBits n).reverse ports⟩ := by
  have hr := read_field .tagValue (by simp) Label.readTag .tagReady (fun _ => rfl)
    n tail (bodyStore input dimension (natBits n++tail) [] [] ports) v
    rfl rfl rfl rfl rfl rfl
  have hs : Function.update (Function.update
      (Function.update (bodyStore input dimension (natBits n++tail) [] [] ports) .reader tail)
      .tagValue n.bits) .discard (natBits n).reverse =
      bodyStore input dimension tail n.bits (natBits n).reverse ports := by
    funext bank; cases bank <;> rfl
  rw [hs] at hr
  exact hr

private def argsEntry (request : Request) (args : List ℕ) (hlen : args.length≤5) : Label :=
  if hz : args=[] then .issue request else
    .field request 0
      ⟨args.length-1,by have hp:=List.length_pos_iff.mpr hz; omega⟩ (.read .unary)

private theorem after_tag_args (request : Request) (args : List ℕ) (hlen : args.length≤5) :
    afterTagDiscard (some request) ⟨args.length,by omega⟩=argsEntry request args hlen := by
  cases args with
  | nil => rfl
  | cons n args => simp [afterTagDiscard,argsEntry]

private theorem args_execution (request : Request) (args : List ℕ) (hlen : args.length≤5)
    (input dimension tail : Bits) (v : Local) :
    ∃ w,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram (fieldsTicks args)
        ⟨some (argsEntry request args hlen),v,
          bodyStore input dimension (fieldsBytes args++tail) [] [] (fun _ => [])⟩ =
        some ⟨some (.issue request),w,
          bodyStore input dimension tail [] [] (writtenFields 0 args (fun _ => []))⟩ := by
  cases args with
  | nil => exact ⟨v,rfl⟩
  | cons n args =>
    exact field_execution request (n::args) 0
      ⟨(n::args).length-1,by simp only [List.length_cons] at hlen ⊢; omega⟩
      (by simp only [List.length_cons]; omega) (by simpa using hlen)
      input dimension tail (fun _ => []) (fun _ _ => rfl) v

private theorem record_fields_prepared (tag : Fin 13) (request : Request)
    (args : List ℕ) (hlen : args.length≤5)
    (hd : dispatchLabel ⟨tag.val,by omega⟩=
      .tagDiscard (some request) ⟨args.length,by omega⟩ 0)
    (input dimension tail : Bits) (v : Local) :
    ∃ ticks w,
      ticks≤15*(fieldsBytes (tag.val::args)).length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram ticks
        ⟨some (.readTag (.read .unary)),v,
          bodyStore input dimension (fieldsBytes (tag.val::args)++tail) [] [] (fun _ => [])⟩ =
        some ⟨some (.issue request),w,
          bodyStore input dimension tail [] [] (writtenFields 0 args (fun _ => []))⟩ := by
  let v₁ := putRead v ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField tag.val.bits none),none)
  let v₂ := resetTag v₁
  let v₃ := scannedLocal tag v₂
  let v₄ := putIO v₃ none
  have hR := read_body_tag tag.val (fieldsBytes args++tail) input dimension (fun _ => []) v
  have hB : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram 1
      ⟨some .tagReady,v₁,
        bodyStore input dimension (fieldsBytes args++tail) tag.val.bits (natBits tag.val).reverse (fun _ => [])⟩ =
      some ⟨some (.tag 0),v₂,
        bodyStore input dimension (fieldsBytes args++tail) tag.val.bits (natBits tag.val).reverse (fun _ => [])⟩ := by rfl
  have hT := tag_execution tag input dimension (fieldsBytes args++tail)
    (natBits tag.val).reverse (fun _ => []) v₂ rfl
  have hD : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram 1
      ⟨some .dispatch,v₃,
        bodyStore input dimension (fieldsBytes args++tail) [] (natBits tag.val).reverse (fun _ => [])⟩ =
      some ⟨some (.tagDiscard (some request) ⟨args.length,by omega⟩ 0),v₃,
        bodyStore input dimension (fieldsBytes args++tail) [] (natBits tag.val).reverse (fun _ => [])⟩ := by
    simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,classicalProgram,code,v₃,scannedLocal] using
      congrArg (fun l => some (⟨some l,v₃,
        bodyStore input dimension (fieldsBytes args++tail) [] (natBits tag.val).reverse (fun _ => [])⟩ :
          TM2.Cfg (fun _ : Bank => Bool) Label Local)) hd
  have hS := drain_call .discard
    (Label.tagDiscard (some request) ⟨args.length,by omega⟩)
    (afterTagDiscard (some request) ⟨args.length,by omega⟩) (fun _ => rfl)
    (bodyStore input dimension (fieldsBytes args++tail) [] (natBits tag.val).reverse (fun _ => [])) v₃
  have hs : Function.update
      (bodyStore input dimension (fieldsBytes args++tail) [] (natBits tag.val).reverse (fun _ => []))
      .discard []=bodyStore input dimension (fieldsBytes args++tail) [] [] (fun _ => []) := by
    funext bank; cases bank <;> rfl
  simp only [bodyStore,List.length_reverse,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length,hs] at hS
  rw [after_tag_args request args hlen] at hS
  obtain ⟨w,hA⟩ := args_execution request args hlen input dimension tail v₄
  refine ⟨(10*tag.val.bits.length+15)+fieldsTicks args,w,?_,?_⟩
  · have hf := fields_ticks_le args
    simp only [fieldsBytes] at hf
    simp only [fieldsBytes,List.flatMap_cons,List.length_append,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
    omega
  · have hin : fieldsBytes (tag.val::args)++tail=
        natBits tag.val++(fieldsBytes args++tail) := by
      simp only [fieldsBytes,List.flatMap_cons,List.append_assoc]
    rw [hin,show 10*tag.val.bits.length+15=
      (7*tag.val.bits.length+10)+1+(tag.val.bits.length+1)+1+(2*tag.val.bits.length+1+1) by omega,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,
      hR,Option.bind_some,hB,Option.bind_some,hT,Option.bind_some,hD,Option.bind_some,
      hS,Option.bind_some,hA]

private theorem written_opcode_tapes (op : NativeWord.Opcode) :
    writtenFields 0 (opcodeArguments op) (fun _ => [])=opcodeTapes op := by
  funext i
  cases op <;> fin_cases i <;> rfl

/-- A complete encoded record is read, its success flag is checked, its
exact five canonical ports are reached, and the true hardware-request label
is reached. No quantum instruction is executed by this classical segment. -/
theorem record_prepared (op : NativeWord.Opcode)
    (input dimension tail : Bits) (v : Local) :
    ∃ ticks w,
      ticks≤15*(NativeWord.encodeOpcode op).length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram ticks
        ⟨some (.readTag (.read .unary)),v,
          bodyStore input dimension (NativeWord.encodeOpcode op++tail) [] [] (fun _ => [])⟩ =
        some ⟨some (.issue (opcodeRequest op)),w,
          bodyStore input dimension tail [] [] (opcodeTapes op)⟩ := by
  rw [←written_opcode_tapes op]
  cases op with
  | h wire => exact record_fields_prepared 1 (.known .h) [wire] (by simp) rfl input dimension tail v
  | x wire => exact record_fields_prepared 2 (.known .x) [wire] (by simp) rfl input dimension tail v
  | t wire => exact record_fields_prepared 3 (.known .t) [wire] (by simp) rfl input dimension tail v
  | tdg wire => exact record_fields_prepared 4 (.known .tdg) [wire] (by simp) rfl input dimension tail v
  | rzPi wire => exact record_fields_prepared 5 (.known .rzPi) [wire] (by simp) rfl input dimension tail v
  | cx control target => exact record_fields_prepared 6 (.known .cx) [control,target] (by simp) rfl input dimension tail v
  | rotation j c s d adj => exact record_fields_prepared 7 (.known .rotation) ([j.val,c,s,d,(if adj then 1 else 0)] : List ℕ) (by simp) rfl input dimension tail v
  | pauli j wire axis => exact record_fields_prepared 8 (.known .pauli) [j.val,wire,axis.val] (by simp) rfl input dimension tail v
  | phase a b c adj => exact record_fields_prepared 9 (.known .phase) ([a.val,b.val,c.val,(if adj then 1 else 0)] : List ℕ) (by simp) rfl input dimension tail v
  | mark => exact record_fields_prepared 10 (.known .mark) [] (by decide) rfl input dimension tail v
  | forward => exact record_fields_prepared 11 .forward [] (by decide) rfl input dimension tail v
  | backward => exact record_fields_prepared 12 .backward [] (by decide) rfl input dimension tail v

private theorem cleanup_empty (input dimension : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram 15
      ⟨some (cleanupEntry true),v,bodyStore input dimension [] [] [] (fun _ => [])⟩ =
      some ⟨some .done,putIO v none,bodyStore input dimension [] [] [] (fun _ => [])⟩ := by
  simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,TM2.stepAux,classicalProgram,code,cleanupEntry,
    afterCleanup,cleanupBanks,cleanupCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram,
    bodyStore,getIO,putIO]
  funext bank
  cases bank <;> first | rfl | (rename_i i; fin_cases i <;> rfl)

/-- The complete terminator, genuine EOF check, and fifteen work-port drains
reach the explicit done continuation. It does not execute the enclosing halt
or a label measurement and preserves the two readonly source tapes. -/
theorem end_of_stream (input dimension : Bits) (v : Local) :
    ∃ w,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram 31
        ⟨some (.readTag (.read .unary)),v,
          bodyStore input dimension (natBits 0) [] [] (fun _ => [])⟩ =
        some ⟨some .done,w,bodyStore input dimension [] [] [] (fun _ => [])⟩ := by
  let v₁ := putRead v ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField [] none),none)
  let v₂ := resetTag v₁
  let v₃ := scannedLocal 0 v₂
  let v₄ := putIO v₃ none
  have hR := read_body_tag 0 [] input dimension (fun _ => []) v
  simp only [Nat.zero_bits,List.length_nil,Nat.mul_zero,Nat.zero_add,List.append_nil] at hR
  rw [show (natBits 0).reverse=[false] by decide] at hR
  have hB : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram 1
      ⟨some .tagReady,v₁,bodyStore input dimension [] [] [false] (fun _ => [])⟩ =
      some ⟨some (.tag 0),v₂,bodyStore input dimension [] [] [false] (fun _ => [])⟩ := by rfl
  have hT := tag_execution 0 input dimension [] [false] (fun _ => []) v₂ rfl
  simp only [Fin.val_zero,Nat.zero_bits,List.length_nil,Nat.zero_add] at hT
  have hD : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram 1
      ⟨some .dispatch,v₃,bodyStore input dimension [] [] [false] (fun _ => [])⟩ =
      some ⟨some (.tagDiscard none 0 0),v₃,
        bodyStore input dimension [] [] [false] (fun _ => [])⟩ := by rfl
  have hS := drain_call .discard (Label.tagDiscard none 0) .eof
    (fun _ => rfl) (bodyStore input dimension [] [] [false] (fun _ => [])) v₃
  have hs : Function.update (bodyStore input dimension [] [] [false] (fun _ => [])) .discard []=
      bodyStore input dimension [] [] [] (fun _ => []) := by
    funext bank; cases bank <;> rfl
  simp only [bodyStore,List.length_cons,List.length_nil,Nat.zero_add,hs] at hS
  have hE : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram 1
      ⟨some .eof,v₄,bodyStore input dimension [] [] [] (fun _ => [])⟩ =
      some ⟨some (cleanupEntry true),v₄,bodyStore input dimension [] [] [] (fun _ => [])⟩ := by
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,classicalProgram,code,bodyStore,v₄,putIO]
  have hC := cleanup_empty input dimension v₄
  refine ⟨putIO v₄ none,?_⟩
  rw [show 31=10+1+1+1+2+1+15 by decide,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,
    hR,Option.bind_some,hB,Option.bind_some,hT,Option.bind_some,hD,Option.bind_some,
    hS,Option.bind_some,hE,Option.bind_some,hC]

/-- The readonly serialized source is copied, its actual header is read, and
the original dimension is independently copied and compared. Arbitrary old
operand payloads survive this prefix and are erased by `clear_ports` next. -/
theorem header_prefix (n : ℕ) (tail : Bits) (ports : Fin 5 → Bits) (v : Local) :
    ∃ w,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram
        (2*(natBits n++tail).length+13*n.bits.length+21)
        ⟨some (.boot .emit),v,
          bodyStore (natBits n++tail).reverse n.bits [] [] [] ports⟩ =
        some ⟨some (.clearPorts 0 0),w,
          bodyStore (natBits n++tail).reverse n.bits tail [] [] ports⟩ := by
  let bytes := natBits n++tail
  let init := bodyStore bytes.reverse n.bits [] [] [] ports
  let S₀ := bodyStore bytes.reverse n.bits bytes [] [] ports
  let S₁ := Function.update (Function.update (Function.update S₀ .reader tail)
    .headerValue n.bits) .discard (natBits n).reverse
  let S₂ := Function.update S₁ .discard []
  let S₃ := Function.update S₂ .compareReverse n.bits.reverse
  let S₄ := Function.update (Function.update S₃ .compareReverse []) .compareNormal n.bits
  let base := bodyStore bytes.reverse n.bits tail [] [] ports
  let v₁ := putIO v none
  let v₂ := putRead v₁ ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)
  let v₃ := putIO v₂ none
  have hv₃ : putIO v₃ none=v₃ := rfl
  have hiBoot : Function.Injective bootCode := by
    intro a b hh; fin_cases a <;> fin_cases b <;> simp_all [bootCode]
  have hBoot := readonly_copy bootCode hiBoot Label.boot (.header (.read .unary))
    (fun _ => rfl) bytes.reverse [] init v (by intro i; fin_cases i <;> rfl)
  have hBootS : Function.update init (bootCode 2) (bytes.reverse.reverse++[])=S₀ := by
    funext bank; cases bank <;> simp [init,S₀,bodyStore,bootCode]
  rw [hBootS] at hBoot
  simp only [List.length_reverse] at hBoot
  have hR := read_field .headerValue (by simp) Label.header .headerDone (fun _ => rfl)
    n tail S₀ v₁ rfl rfl rfl rfl rfl rfl
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram (7*n.bits.length+10)
    ⟨some (.header (.read .unary)),v₁,S₀⟩=some ⟨some .headerDone,v₂,S₁⟩ at hR
  have hB : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram 1 ⟨some .headerDone,v₂,S₁⟩=
      some ⟨some (.headerDiscard 0),v₂,S₁⟩ := by rfl
  have hD := drain_call .discard Label.headerDiscard (.copyDimension .emit)
    (fun _ => rfl) S₁ v₂
  have hDlen : (S₁ .discard).length=2*n.bits.length+1 := by
    simp only [S₁,Function.update_self,List.length_reverse,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
  rw [hDlen] at hD
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram (2*n.bits.length+1+1)
    ⟨some (.headerDiscard 0),v₂,S₁⟩=some ⟨some (.copyDimension .emit),v₃,S₂⟩ at hD
  have hiDim : Function.Injective dimensionCopyCode := by
    intro a b hh; fin_cases a <;> fin_cases b <;> simp_all [dimensionCopyCode]
  have hCopy := readonly_copy dimensionCopyCode hiDim Label.copyDimension (.dimensionNormal 0)
    (fun _ => rfl) n.bits [] S₂ v₃ (by intro i; fin_cases i <;> rfl)
  simp only [List.append_nil,hv₃] at hCopy
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram (2*n.bits.length+3)
    ⟨some (.copyDimension .emit),v₃,S₂⟩=some ⟨some (.dimensionNormal 0),v₃,S₃⟩ at hCopy
  have hT := transfer_segment .compareReverse .compareNormal (by decide)
    Label.dimensionNormal .compareHeader (fun _ => rfl) S₃ v₃
  have hTlen : (S₃ .compareReverse).length=n.bits.length := by
    simp only [S₃,Function.update_self,List.length_reverse]
  have hTS : Function.update (Function.update S₃ .compareReverse []) .compareNormal
      ((S₃ .compareReverse).reverse++S₃ .compareNormal)=S₄ := by
    simp [S₄,S₃,S₂,S₁,S₀,bodyStore]
  rw [hTlen,hTS,hv₃] at hT
  have hFrame : S₄=compareStore base n.bits := by
    funext bank; cases bank <;> simp [S₄,S₃,S₂,S₁,S₀,base,bodyStore,compareStore]
  obtain ⟨w,hC⟩ := header_compare base n.bits v₃
  have hEmpty : compareStore base []=base := by
    funext bank; cases bank <;> rfl
  rw [hEmpty,←hFrame] at hC
  refine ⟨w,?_⟩
  rw [show 2*(natBits n++tail).length+13*n.bits.length+21=
    (2*bytes.length+3)+(7*n.bits.length+10)+1+(2*n.bits.length+1+1)+
      (2*n.bits.length+3)+(n.bits.length+1)+(n.bits.length+1) by dsimp [bytes]; omega,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,
    hBoot,Option.bind_some,hR,Option.bind_some,hB,Option.bind_some,hD,Option.bind_some,
    hCopy,Option.bind_some,hT,Option.bind_some,hC]

def opcodeCharge (op : NativeWord.Opcode) : HybridController.Charge :=
  match opcodeRequest op with
  | .known _ => {classical:=1,gates:=1}
  | .forward => {classical:=1,forward:=1}
  | .backward => {classical:=1,backward:=1}

noncomputable def opcodeAction (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (op : NativeWord.Opcode) (X : Operator (HybridController.Dimension n)) :
    Operator (HybridController.Dimension n) :=
  match opcodeRequest op with
  | .known gate => conjBranch (HybridController.knownMatrix n gate (opcodeTapes op)) X
  | .forward => conjBranch (HybridController.oracleMatrix n B) X
  | .backward => conjBranch (HybridController.oracleMatrix n B)ᴴ X

/-- One reached issue label makes one actual native request. In particular
the two oracle directions carry their own query charge and their own matrices. -/
theorem issue_step {pc bankCount n : ℕ} (P : HybridController.Program pc bankCount)
    (banks : Bank → Fin bankCount) (labels : Label → Fin pc)
    (E : (Bank → Bits) → Fin bankCount → Bits)
    (hE : ∀ S k,E S (banks k)=S k)
    (hports : ∀ i,P.operands i=banks (.operand i))
    (hknown : ∀ gate,P.code (labels (.issue (.known gate)))=
      .known gate (labels (.clearPorts 0 0)))
    (hforward : P.code (labels (.issue .forward))=.forward (labels (.clearPorts 0 0)))
    (hbackward : P.code (labels (.issue .backward))=.backward (labels (.clearPorts 0 0)))
    (B : Matrix (Reg n) (Reg n) ℂ) (op : NativeWord.Opcode)
    (input dimension tail : Bits) (v : Local) (X : Operator (HybridController.Dimension n)) :
    HybridController.step P B
      ⟨NativeControllerEmbedding.frameConfig E labels
        ⟨some (.issue (opcodeRequest op)),v,bodyStore input dimension tail [] [] (opcodeTapes op)⟩,
        X,.running⟩ =
      [⟨⟨NativeControllerEmbedding.frameConfig E labels
          ⟨some (.clearPorts 0 0),v,bodyStore input dimension tail [] [] (opcodeTapes op)⟩,
          opcodeAction n B op X,.running⟩,opcodeCharge op,[opcodeEvent op]⟩] := by
  have hargs : (fun i => E (bodyStore input dimension tail [] [] (opcodeTapes op)) (P.operands i))=
      opcodeTapes op := by
    funext i
    rw [hports,hE]
    rfl
  cases hreq : opcodeRequest op with
  | known gate =>
    have hargs' : HybridController.arguments P
        ⟨some (labels (.issue (.known gate))),v,
          E (bodyStore input dimension tail [] [] (opcodeTapes op))⟩=opcodeTapes op := by
      change (fun i => E (bodyStore input dimension tail [] [] (opcodeTapes op)) (P.operands i))=_
      exact hargs
    simp [HybridController.step,HybridController.single,HybridController.advance,
      NativeControllerEmbedding.frameConfig,hreq,hknown,hargs',
      opcodeAction,opcodeCharge,opcodeEvent]
  | forward =>
    simp [HybridController.step,HybridController.single,HybridController.advance,
      NativeControllerEmbedding.frameConfig,hreq,hforward,opcodeAction,opcodeCharge,opcodeEvent]
  | backward =>
    simp [HybridController.step,HybridController.single,HybridController.advance,
      NativeControllerEmbedding.frameConfig,hreq,hbackward,opcodeAction,opcodeCharge,opcodeEvent]

private theorem opcode_port_length_le (op : NativeWord.Opcode) (i : Fin 5) :
    (opcodeTapes op i).length≤(NativeWord.encodeOpcode op).length := by
  cases op <;> fin_cases i <;>
    simp [opcodeTapes,opcodeValues,opcodeArguments,NativeWord.encodeOpcode,
      NativeWord.Opcode.fields,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length] <;> omega

private theorem record_steps_bound (op : NativeWord.Opcode) (ticks : ℕ)
    (ht : ticks≤15*(NativeWord.encodeOpcode op).length)
    (input dimension tail : Bits) :
    ticks+1+clearTicks (bodyStore input dimension tail [] [] (opcodeTapes op))≤
      32*(NativeWord.encodeOpcode op).length := by
  have h₀ := opcode_port_length_le op 0
  have h₁ := opcode_port_length_le op 1
  have h₂ := opcode_port_length_le op 2
  have h₃ := opcode_port_length_le op 3
  have h₄ := opcode_port_length_le op 4
  have hp := NativeWord.encodeOpcode_length_pos op
  simp only [clearTicks,bodyStore]
  omega

noncomputable def wordAction (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ) :
    List NativeWord.Opcode → Operator (HybridController.Dimension n) →
      Operator (HybridController.Dimension n)
  | [],X => X
  | op::ops,X => wordAction n B ops (opcodeAction n B op X)

def wordPublicCharge : List NativeWord.Opcode → HybridController.PublicCharge
  | [] => HybridController.zeroPublic
  | op::ops => (opcodeCharge op).public.add (wordPublicCharge ops)

private theorem requests_append (left right : List HybridController.Event) :
    HybridController.requestRecords (left++right)=
      HybridController.requestRecords left++HybridController.requestRecords right := by
  induction left with
  | nil => rfl
  | cons event events ih => cases event <;> simp [HybridController.requestRecords,ih]

private theorem requests_classical (ticks : ℕ) :
    HybridController.requestRecords (List.replicate ticks .classical)=[] := by
  induction ticks with
  | zero => rfl
  | succ ticks ih => simp [List.replicate_succ,HybridController.requestRecords,ih]

private theorem public_add (a b : HybridController.Charge) :
    (a.add b).public=a.public.add b.public := rfl

private theorem public_record (a b : ℕ) (op : NativeWord.Opcode) :
    ((({classical:=a} : HybridController.Charge).add (opcodeCharge op)).add
      {classical:=b}).public=(opcodeCharge op).public := by
  cases h : opcodeRequest op <;>
    simp [opcodeCharge,h,HybridController.Charge.public,HybridController.Charge.add]

/-- The fixed paid classical trajectory of the dispatcher. A hardware request
changes only its finite continuation, and its genuine classical dispatch fee
is exactly the one-tick sweep cost of this goto. No quantum action is asserted
by this auxiliary table. -/
def paidProgram : Label → TM2.Stmt (fun _ : Bank => Bool) Label Local := fun l =>
  match code l with
  | .classical body => body
  | .known _ next | .forward next | .backward next => .goto (fun _ => next)
  | _ => .halt

private theorem live_source_run
    (M : Label → TM2.Stmt (fun _ : Bank => Bool) Label Local)
    (t : ℕ) (first last : TM2.Cfg (fun _ : Bank => Bool) Label Local)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M t first=some last) (hl : last.l≠none) : first.l≠none := by
  intro hf
  cases t with
  | zero =>
    have he : first=last := Option.some.inj hr
    exact hl (he ▸ hf)
  | succ t =>
    rcases first with ⟨l,v,S⟩
    change l=none at hf
    subst l
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step] at hr

private theorem live_run_change
    (M N : Label → TM2.Stmt (fun _ : Bank => Bool) Label Local)
    (hMN : ∀ l,M l≠.halt → N l=M l)
    (t : ℕ) (first last : TM2.Cfg (fun _ : Bank => Bool) Label Local)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M t first=some last) (hl : last.l≠none) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun N t first=some last ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock N t first=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M t first := by
  induction t generalizing first with
  | zero => exact ⟨hr,rfl⟩
  | succ t ih =>
    rcases first with ⟨l,v,S⟩
    cases l with
    | none => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step] at hr
    | some l =>
      have hne : M l≠.halt := by
        intro hh
        have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M t ⟨none,v,S⟩=some last := by
          simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,hh,TM2.stepAux] using hr
        exact live_source_run M t _ last hn hl rfl
      let next := TM2.stepAux (M l) v S
      have hs : TM2.step M ⟨some l,v,S⟩=some next := rfl
      have hs' : TM2.step N ⟨some l,v,S⟩=some next := by
        simp only [TM2.step,hMN l hne]
        rfl
      obtain ⟨hRun,hClock⟩ := ih next (by
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hr)
      constructor
      · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs',Option.bind_some] using hRun
      · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs,hs',hMN l hne,hClock]

/-- Every already proved live classical segment has exactly the same actual
ticks and sweep cost in the paid trajectory. Request labels are not crossed
by the source segment. -/
theorem classical_to_paid (t : ℕ)
    (first last : TM2.Cfg (fun _ : Bank => Bool) Label Local)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram t first=some last) (hl : last.l≠none) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram t first=some last ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock paidProgram t first=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock classicalProgram t first := by
  apply live_run_change classicalProgram paidProgram ?_ t first last hr hl
  intro l h
  cases hc : code l
  case classical body => simp only [paidProgram,classicalProgram,hc]
  all_goals exact False.elim (h (by simp [classicalProgram,hc]))

private theorem paid_issue (request : Request) (v : Local) (S : Bank → Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram 1 ⟨some (.issue request),v,S⟩=
      some ⟨some (.clearPorts 0 0),v,S⟩ := by
  cases request <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,paidProgram,code,
    requestInstruction,TM2.stepAux]

theorem opcode_descriptor (op : NativeWord.Opcode) (gate : GateTag)
    (h : opcodeRequest op=.known gate) :
    HybridController.descriptorOpcode gate (HybridController.argumentValues (opcodeTapes op))=op := by
  have hh := opcode_request_records op
  simpa only [opcodeEvent,h,HybridController.requestRecords,List.cons.injEq,
    and_true] using hh

private theorem opcode_denote_kind (n : ℕ) (op : NativeWord.Opcode) :
    match opcodeRequest op with
    | .known _ => ∃ U,NativeWord.denoteOpcode n op=.gate U
    | .forward => NativeWord.denoteOpcode n op=.forward
    | .backward => NativeWord.denoteOpcode n op=.backward := by
  cases op <;> simp only [opcodeRequest,NativeWord.denoteOpcode]
  all_goals first
    | rfl
    | exact ⟨_,rfl⟩
    | (split <;> exact ⟨_,rfl⟩)
    | (rename_i wire
       change ∃ U,(if h : wire<2*n+3 then
         (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate _ : AdjointStep (LocalPhysicalRegister n)) else .gate 1)=.gate U
       split <;> exact ⟨_,rfl⟩)

private theorem relabel_adjoint (n : ℕ) (U : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ) :
    (relabelGate (localPhysicalFinCode n) U)ᴴ=relabelGate (localPhysicalFinCode n) Uᴴ :=
  Matrix.conjTranspose_reindex (localPhysicalFinCode n) (localPhysicalFinCode n) U

/-- Hardware requests from the five paid ports have exactly the ordinary
direction-tagged CP action of the corresponding decoded record. -/
theorem opcode_action_eq_stepMap (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (op : NativeWord.Opcode) (X : Operator (HybridController.Dimension n)) :
    opcodeAction n B op X=
      NativeInitialized.stepMap n B (NativeWord.denoteOpcode n op) X := by
  have hkind := opcode_denote_kind n op
  cases hreq : opcodeRequest op with
  | known gate =>
    rw [hreq] at hkind
    obtain ⟨U,hU⟩ := hkind
    simp only [opcodeAction,hreq,HybridController.knownMatrix,
      opcode_descriptor op gate hreq,NativeInitialized.stepMap,hU,instructionMatrix]
  | forward =>
    rw [hreq] at hkind
    simp only [opcodeAction,hreq,HybridController.oracleMatrix,
      NativeInitialized.stepMap,hkind,instructionMatrix]
  | backward =>
    rw [hreq] at hkind
    simp only [opcodeAction,hreq,HybridController.oracleMatrix,
      NativeInitialized.stepMap,hkind,instructionMatrix,relabel_adjoint]

/-- No second record reversal occurs at execution: the parser has already
produced the chronological order consumed by this fold. -/
theorem wordAction_eq_cpFold (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (ops : List NativeWord.Opcode) (X : Operator (HybridController.Dimension n)) :
    wordAction n B ops X=
      NativeInitialized.cpFold n B (ops.map (NativeWord.denoteOpcode n)) X := by
  induction ops generalizing X with
  | nil => rfl
  | cons op ops ih =>
    simp only [wordAction,List.map_cons,NativeInitialized.cpFold,LinearMap.comp_apply,
      ←opcode_action_eq_stepMap,ih]

theorem opcode_ranges (op : NativeWord.Opcode) (gate : GateTag)
    (h : opcodeRequest op=.known gate) :
    HybridController.descriptorRanges gate (HybridController.argumentValues (opcodeTapes op)) := by
  cases op <;> cases gate <;>
    simp only [opcodeRequest,reduceCtorEq] at h <;> try contradiction
  all_goals simp [HybridController.descriptorRanges,opcode_values,opcodeValues,
    opcodeArguments,NativeWord.Opcode.fields]
  all_goals first | omega | (split_ifs <;> omega)

theorem opcode_event_legal (n : ℕ) (op : NativeWord.Opcode) (hop : op.Legal n) :
    HybridController.legalEvents n [opcodeEvent op] := by
  intro event hevent
  have heq : event=opcodeEvent op := by simpa only [List.mem_singleton] using hevent
  subst event
  cases hreq : opcodeRequest op with
  | forward => simp only [opcodeEvent,hreq]
  | backward => simp only [opcodeEvent,hreq]
  | known gate =>
    simp only [opcodeEvent,hreq]
    change HybridController.DescriptorReady n gate (opcodeTapes op)
    refine ⟨opcode_ports_canonical op,opcode_ranges op gate hreq,?_⟩
    rw [opcode_descriptor op gate hreq]
    exact hop

/-- The actual request ledger agrees with both ordinary query polarities and
the old gate count, independently of unknown oracle values. -/
theorem wordPublicCharge_counts (n : ℕ) (ops : List NativeWord.Opcode) :
    wordPublicCharge ops=
      ⟨0,NativeInitialized.forwardCalls (ops.map (NativeWord.denoteOpcode n)),
        NativeInitialized.backwardCalls (ops.map (NativeWord.denoteOpcode n)),
        adjointGateCount (ops.map (NativeWord.denoteOpcode n)),0⟩ := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have hkind := opcode_denote_kind n op
    cases hreq : opcodeRequest op with
    | known gate =>
      rw [hreq] at hkind
      obtain ⟨U,hU⟩ := hkind
      simp [wordPublicCharge,ih,opcodeCharge,hreq,HybridController.Charge.public,
        HybridController.PublicCharge.add,hU,NativeInitialized.forwardCalls,
        NativeInitialized.backwardCalls,adjointGateCount,Nat.add_comm]
    | forward =>
      rw [hreq] at hkind
      simp [wordPublicCharge,ih,opcodeCharge,hreq,HybridController.Charge.public,
        HybridController.PublicCharge.add,hkind,NativeInitialized.forwardCalls,
        NativeInitialized.backwardCalls,adjointGateCount,Nat.add_comm]
    | backward =>
      rw [hreq] at hkind
      simp [wordPublicCharge,ih,opcodeCharge,hreq,HybridController.Charge.public,
        HybridController.PublicCharge.add,hkind,NativeInitialized.forwardCalls,
        NativeInitialized.backwardCalls,adjointGateCount,Nat.add_comm]

private theorem legal_classical (n ticks : ℕ) :
    HybridController.legalEvents n (List.replicate ticks .classical) := by
  intro event hevent
  have heq : event=HybridController.Event.classical := (List.mem_replicate.mp hevent).2
  subst event
  trivial

private theorem legal_append (n : ℕ) (left right : List HybridController.Event) :
    HybridController.legalEvents n (left++right) ↔
      HybridController.legalEvents n left ∧ HybridController.legalEvents n right := by
  simp only [HybridController.legalEvents,List.mem_append,or_imp,forall_and]

section Embed
variable {pc bankCount n : ℕ}
    (P : HybridController.Program pc bankCount)
    (banks : Bank → Fin bankCount) (labels : Label → Fin pc)
    (E : (Bank → Bits) → Fin bankCount → Bits)
    (hE : ∀ S k,E S (banks k)=S k)
    (hupdate : ∀ S k bits,E (Function.update S k bits)=Function.update (E S) (banks k) bits)
    (hcode : ∀ l body,code l=.classical body →
      P.code (labels l)=.classical (NativeControllerAssembly.mapStmt banks labels body))
    (hports : ∀ i,P.operands i=banks (.operand i))
    (hknown : ∀ gate,P.code (labels (.issue (.known gate)))=
      .known gate (labels (.clearPorts 0 0)))
    (hforward : P.code (labels (.issue .forward))=.forward (labels (.clearPorts 0 0)))
    (hbackward : P.code (labels (.issue .backward))=.backward (labels (.clearPorts 0 0)))

private theorem projection_eq : NativeControllerEmbedding.classicalProjection code=classicalProgram := by
  funext l
  unfold NativeControllerEmbedding.classicalProjection classicalProgram
  cases code l <;> rfl

include hE hupdate hcode in
private theorem lift_classical
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ)
    (first last : TM2.Cfg (fun _ : Bank => Bool) Label Local)
    (X : Operator (HybridController.Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun classicalProgram ticks first=some last) (hl : last.l≠none) :
    HybridController.run P B ticks
      ⟨NativeControllerEmbedding.frameConfig E labels first,X,.running⟩=
      [HybridController.classicalReceipt
        (NativeControllerEmbedding.frameConfig E labels last) X ticks
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock classicalProgram ticks first)] := by
  have hr' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (NativeControllerEmbedding.classicalProjection code) ticks first=some last := by
    rw [projection_eq]
    exact hr
  have hh := NativeControllerEmbedding.classical_run_frame code P banks labels E hE hupdate hcode
    B ticks first last X hr' hl
  simpa only [projection_eq] using hh

include hE hupdate hcode hports hknown hforward hbackward in
/-- A complete record segment of the actual hybrid program: paid decoding,
one real native request, and paid clearing of all five operand tapes. -/
theorem record_run
    (B : Matrix (Reg n) (Reg n) ℂ) (op : NativeWord.Opcode)
    (input dimension tail : Bits) (v : Local) (X : Operator (HybridController.Dimension n)) :
    ∃ ticks w,
      ticks≤15*(NativeWord.encodeOpcode op).length ∧
      let first : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
        ⟨some (.readTag (.read .unary)),v,
          bodyStore input dimension (NativeWord.encodeOpcode op++tail) [] [] (fun _ => [])⟩
      let ready : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
        ⟨some (.clearPorts 0 0),w,bodyStore input dimension tail [] [] (opcodeTapes op)⟩
      let clearSteps := clearTicks ready.stk
      HybridController.run P B (ticks+1+clearSteps)
        ⟨NativeControllerEmbedding.frameConfig E labels first,X,.running⟩=
        [⟨⟨NativeControllerEmbedding.frameConfig E labels
            ⟨some (.readTag (.read .unary)),putIO w none,
              bodyStore input dimension tail [] [] (fun _ => [])⟩,
            opcodeAction n B op X,.running⟩,
          (({classical:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock classicalProgram ticks first} : HybridController.Charge).add
            (opcodeCharge op)).add
            {classical:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock classicalProgram clearSteps ready},
          (List.replicate ticks .classical++[opcodeEvent op])++
            List.replicate clearSteps .classical⟩] ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram (ticks+1+clearSteps) first=
        some ⟨some (.readTag (.read .unary)),putIO w none,
          bodyStore input dimension tail [] [] (fun _ => [])⟩ := by
  obtain ⟨ticks,w,ht,hr⟩ := record_prepared op input dimension tail v
  refine ⟨ticks,w,ht,?_⟩
  dsimp only
  let first : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
    ⟨some (.readTag (.read .unary)),v,
      bodyStore input dimension (NativeWord.encodeOpcode op++tail) [] [] (fun _ => [])⟩
  let issue : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
    ⟨some (.issue (opcodeRequest op)),w,bodyStore input dimension tail [] [] (opcodeTapes op)⟩
  let ready : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
    ⟨some (.clearPorts 0 0),w,bodyStore input dimension tail [] [] (opcodeTapes op)⟩
  let last : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
    ⟨some (.readTag (.read .unary)),putIO w none,
      bodyStore input dimension tail [] [] (fun _ => [])⟩
  have hRead := lift_classical P banks labels E hE hupdate hcode B ticks first issue X hr (by simp [issue])
  have hIssue : HybridController.run P B 1
      ⟨NativeControllerEmbedding.frameConfig E labels issue,X,.running⟩=
      [⟨⟨NativeControllerEmbedding.frameConfig E labels ready,opcodeAction n B op X,.running⟩,
        opcodeCharge op,[opcodeEvent op]⟩] := by
    rw [HybridController.run,issue_step P banks labels E hE hports hknown hforward hbackward]
    simp [HybridController.run,HybridController.Charge.add]
    rfl
  have hClear := clear_ports (bodyStore input dimension tail [] [] (opcodeTapes op)) w
  have hs : emptyPorts (bodyStore input dimension tail [] [] (opcodeTapes op))=
      bodyStore input dimension tail [] [] (fun _ => []) := by
    funext bank; cases bank <;> rfl
  rw [hs] at hClear
  have hTail := lift_classical P banks labels E hE hupdate hcode B
    (clearTicks (bodyStore input dimension tail [] [] (opcodeTapes op)))
    ready last (opcodeAction n B op X) hClear (by simp [last])
  constructor
  · rw [HybridController.run_add,HybridController.run_add,hRead]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,
      HybridController.classicalReceipt,hIssue,List.map_cons,List.map_nil,hTail]
    rfl
  · have hReadPaid := (classical_to_paid ticks first issue hr (by simp [issue])).1
    have hTailPaid := (classical_to_paid _ ready last hClear (by simp [last])).1
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hReadPaid,Option.bind_some,paid_issue,
      Option.bind_some,hTailPaid]

include hE hupdate hcode hports hknown hforward hbackward in
/-- An arbitrary finite list of complete records is executed in its given
chronological order. Both oracle directions and every known request are read
from the reached event trace; the operand banks are empty again at return. -/
theorem records_run
    (B : Matrix (Reg n) (Reg n) ℂ) (ops : List NativeWord.Opcode)
    (input dimension tail : Bits) (v : Local) (X : Operator (HybridController.Dimension n)) :
    ∃ (ticks : ℕ) (w : Local) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      ticks≤32*(NativeWord.encodeBlock ops).length ∧
      charge.public=wordPublicCharge ops ∧
      HybridController.requestRecords events=ops ∧
      HybridController.run P B ticks
        ⟨NativeControllerEmbedding.frameConfig E labels
          ⟨some (.readTag (.read .unary)),v,
            bodyStore input dimension (NativeWord.encodeBlock ops++tail) [] [] (fun _ => [])⟩,
          X,.running⟩ =
        [⟨⟨NativeControllerEmbedding.frameConfig E labels
            ⟨some (.readTag (.read .unary)),w,
              bodyStore input dimension tail [] [] (fun _ => [])⟩,
            wordAction n B ops X,.running⟩,charge,events⟩] ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram ticks
        ⟨some (.readTag (.read .unary)),v,
          bodyStore input dimension (NativeWord.encodeBlock ops++tail) [] [] (fun _ => [])⟩=
        some ⟨some (.readTag (.read .unary)),w,
          bodyStore input dimension tail [] [] (fun _ => [])⟩ ∧
      (NativeWord.Legal n ops → HybridController.legalEvents n events) := by
  induction ops generalizing v X with
  | nil =>
    refine ⟨0,v,{},[],by simp [NativeWord.encodeBlock],rfl,rfl,rfl,rfl,?_⟩
    intro _ event hevent
    simp only [List.not_mem_nil] at hevent
  | cons op ops ih =>
    obtain ⟨a,u,ha,hA,hAPaid⟩ := record_run P banks labels E hE hupdate hcode hports hknown hforward hbackward
      B op input dimension (NativeWord.encodeBlock ops++tail) v X
    let first : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
      ⟨some (.readTag (.read .unary)),v,
        bodyStore input dimension (NativeWord.encodeOpcode op++(NativeWord.encodeBlock ops++tail)) [] [] (fun _ => [])⟩
    let ready : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
      ⟨some (.clearPorts 0 0),u,
        bodyStore input dimension (NativeWord.encodeBlock ops++tail) [] [] (opcodeTapes op)⟩
    let b := clearTicks ready.stk
    let c : HybridController.Charge :=
      (({classical:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock classicalProgram a first} : HybridController.Charge).add
        (opcodeCharge op)).add {classical:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock classicalProgram b ready}
    let events := (List.replicate a HybridController.Event.classical++[opcodeEvent op])++
      List.replicate b HybridController.Event.classical
    change HybridController.run P B (a+1+b)
      ⟨NativeControllerEmbedding.frameConfig E labels first,X,.running⟩=
      [⟨⟨NativeControllerEmbedding.frameConfig E labels
          ⟨some (.readTag (.read .unary)),putIO u none,
            bodyStore input dimension (NativeWord.encodeBlock ops++tail) [] [] (fun _ => [])⟩,
          opcodeAction n B op X,.running⟩,c,events⟩] at hA
    obtain ⟨t,w,c',events',ht,hpub,hreq,hRest,hRestPaid,hRestLegal⟩ :=
      ih (putIO u none) (opcodeAction n B op X)
    refine ⟨(a+1+b)+t,w,c.add c',events++events',?_,?_,?_,?_,?_,?_⟩
    · have hab := record_steps_bound op a ha input dimension (NativeWord.encodeBlock ops++tail)
      simpa only [NativeWord.encodeBlock,List.flatMap_cons,List.length_append,Nat.mul_add,b,ready]
        using Nat.add_le_add hab ht
    · rw [public_add,hpub]
      exact congrArg (fun q => q.add (wordPublicCharge ops)) (public_record _ _ op)
    · simp only [requests_append,hreq,events,requests_classical,opcode_request_records,
        List.nil_append,List.append_nil,List.singleton_append]
    · have hin : NativeWord.encodeBlock (op::ops)++tail=
          NativeWord.encodeOpcode op++(NativeWord.encodeBlock ops++tail) := by
        simp only [NativeWord.encodeBlock,List.flatMap_cons,List.append_assoc]
      rw [hin,HybridController.run_add,hA]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,hRest,
        List.map_cons,List.map_nil]
      rfl
    · have hin : NativeWord.encodeBlock (op::ops)++tail=
          NativeWord.encodeOpcode op++(NativeWord.encodeBlock ops++tail) := by
        simp only [NativeWord.encodeBlock,List.flatMap_cons,List.append_assoc]
      rw [hin,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hAPaid,Option.bind_some,hRestPaid]
    · intro hlegal
      have hop : op.Legal n := hlegal op (by simp)
      have htail : NativeWord.Legal n ops := fun a ha => hlegal a (List.mem_cons_of_mem op ha)
      apply (legal_append n events events').2
      refine ⟨?_,hRestLegal htail⟩
      exact (legal_append n _ _).2
        ⟨(legal_append n _ _).2 ⟨legal_classical n a,opcode_event_legal n op hop⟩,
          legal_classical n b⟩

def portsTicks (ports : Fin 5 → Bits) : ℕ :=
  clearTicks (bodyStore [] [] [] [] [] ports)

include hE hupdate hcode hports hknown hforward hbackward in
/-- Complete readonly-stream dispatch, including header agreement, old-port
erasure, every ordinary-direction request, terminator/EOF, and final cleanup.
The active done label belongs to the caller and is not a controller halt. -/
theorem dispatch_run
    (B : Matrix (Reg n) (Reg n) ℂ) (ops : List NativeWord.Opcode)
    (ports : Fin 5 → Bits) (v : Local) (X : Operator (HybridController.Dimension n)) :
    let bytes := natBits n++(NativeWord.encodeBlock ops++natBits 0)
    ∃ (ticks : ℕ) (w : Local) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      0<ticks ∧ ticks≤64*(1+bytes.length+portsTicks ports) ∧
      charge.public=wordPublicCharge ops ∧ HybridController.requestRecords events=ops ∧
      HybridController.run P B ticks
        ⟨NativeControllerEmbedding.frameConfig E labels
          ⟨some (.boot .emit),v,bodyStore bytes.reverse n.bits [] [] [] ports⟩,X,.running⟩ =
        [⟨⟨NativeControllerEmbedding.frameConfig E labels
            ⟨some .done,w,bodyStore bytes.reverse n.bits [] [] [] (fun _ => [])⟩,
            wordAction n B ops X,.running⟩,charge,events⟩] ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram ticks
        ⟨some (.boot .emit),v,bodyStore bytes.reverse n.bits [] [] [] ports⟩=
        some ⟨some .done,w,bodyStore bytes.reverse n.bits [] [] [] (fun _ => [])⟩ ∧
      (NativeWord.Legal n ops → HybridController.legalEvents n events) := by
  dsimp only
  let bytes := natBits n++(NativeWord.encodeBlock ops++natBits 0)
  let init : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
    ⟨some (.boot .emit),v,bodyStore bytes.reverse n.bits [] [] [] ports⟩
  let a := 2*bytes.length+13*n.bits.length+21
  obtain ⟨u,hH⟩ := header_prefix n (NativeWord.encodeBlock ops++natBits 0) ports v
  let afterHeader : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
    ⟨some (.clearPorts 0 0),u,bodyStore bytes.reverse n.bits (NativeWord.encodeBlock ops++natBits 0) [] [] ports⟩
  let b := portsTicks ports
  have hHeader := lift_classical P banks labels E hE hupdate hcode B a init afterHeader X hH (by simp [afterHeader])
  have hC := clear_ports afterHeader.stk u
  have hcStore : emptyPorts afterHeader.stk=
      bodyStore bytes.reverse n.bits (NativeWord.encodeBlock ops++natBits 0) [] [] (fun _ => []) := by
    funext bank; cases bank <;> rfl
  rw [hcStore] at hC
  let afterClear : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
    ⟨some (.readTag (.read .unary)),putIO u none,
      bodyStore bytes.reverse n.bits (NativeWord.encodeBlock ops++natBits 0) [] [] (fun _ => [])⟩
  have hClear := lift_classical P banks labels E hE hupdate hcode B b afterHeader afterClear X hC (by simp [afterClear])
  obtain ⟨t,z,charge,events,ht,hpub,hreq,hWord,hWordPaid,hWordLegal⟩ :=
    records_run P banks labels E hE hupdate hcode hports hknown hforward hbackward B ops
      bytes.reverse n.bits (natBits 0) (putIO u none) X
  let beforeEOF : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
    ⟨some (.readTag (.read .unary)),z,bodyStore bytes.reverse n.bits (natBits 0) [] [] (fun _ => [])⟩
  change HybridController.run P B t
    ⟨NativeControllerEmbedding.frameConfig E labels afterClear,X,.running⟩=
    [⟨⟨NativeControllerEmbedding.frameConfig E labels beforeEOF,
      wordAction n B ops X,.running⟩,charge,events⟩] at hWord
  obtain ⟨w,hEof⟩ := end_of_stream bytes.reverse n.bits z
  let last : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
    ⟨some .done,w,bodyStore bytes.reverse n.bits [] [] [] (fun _ => [])⟩
  have hEnd := lift_classical P banks labels E hE hupdate hcode B 31 beforeEOF last
    (wordAction n B ops X) hEof (by simp [last])
  let c₀ : HybridController.Charge := {classical:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock classicalProgram a init}
  let c₁ : HybridController.Charge := {classical:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock classicalProgram b afterHeader}
  let c₂ : HybridController.Charge := {classical:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock classicalProgram 31 beforeEOF}
  refine ⟨a+b+t+31,w,((c₀.add c₁).add charge).add c₂,
    ((List.replicate a .classical++List.replicate b .classical)++events)++List.replicate 31 .classical,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [a]; omega
  · have hL : bytes.length=2*n.bits.length+1+(NativeWord.encodeBlock ops).length+1 := by
      simp only [bytes,List.length_append,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length,
        show (natBits 0).length=1 from rfl]
      omega
    change a+b+t+31≤64*(1+bytes.length+b)
    dsimp [a]
    omega
  · have hh : (((c₀.add c₁).add charge).add c₂).public=charge.public := by
      cases charge
      simp [c₀,c₁,c₂,HybridController.Charge.add,HybridController.Charge.public]
    exact hh.trans hpub
  · simp only [requests_append,requests_classical,hreq,List.nil_append,List.append_nil]
  · rw [HybridController.run_add,HybridController.run_add,HybridController.run_add,hHeader]
    simp only [HybridController.classicalReceipt,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,hClear,List.map_cons,List.map_nil,hWord,hEnd]
    rfl
  · have hHPaid := (classical_to_paid a init afterHeader hH (by simp [afterHeader])).1
    have hCPaid := (classical_to_paid b afterHeader afterClear hC (by simp [afterClear])).1
    have hEPaid := (classical_to_paid 31 beforeEOF last hEof (by simp [last])).1
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hHPaid,Option.bind_some,
      hCPaid,Option.bind_some,hWordPaid,Option.bind_some,hEPaid]
  · intro hlegal
    exact (legal_append n _ _).2
      ⟨(legal_append n _ _).2
        ⟨(legal_append n _ _).2 ⟨legal_classical n a,legal_classical n b⟩,hWordLegal hlegal⟩,
        legal_classical n 31⟩

end Embed



/-- The same field-decoding witness is a real paid trajectory, including the
one request dispatch and the actual clearing of all five argument ports. -/
theorem paid_record (op : NativeWord.Opcode) (input dimension tail : Bits) (v : Local) :
    ∃ (t : ℕ) (w : Local),t≤32*(NativeWord.encodeOpcode op).length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram t
        ⟨some (.readTag (.read .unary)),v,
          bodyStore input dimension (NativeWord.encodeOpcode op++tail) [] [] (fun _ => [])⟩=
      some ⟨some (.readTag (.read .unary)),w,
        bodyStore input dimension tail [] [] (fun _ => [])⟩ := by
  obtain ⟨a,u,ha,hA⟩ := record_prepared op input dimension tail v
  have hA' := (classical_to_paid a _ _ hA (by simp)).1
  have hC := clear_ports (bodyStore input dimension tail [] [] (opcodeTapes op)) u
  have hs : emptyPorts (bodyStore input dimension tail [] [] (opcodeTapes op))=
      bodyStore input dimension tail [] [] (fun _ => []) := by
    funext bank; cases bank <;> rfl
  rw [hs] at hC
  have hC' := (classical_to_paid _ _ _ hC (by simp)).1
  refine ⟨a+1+clearTicks (bodyStore input dimension tail [] [] (opcodeTapes op)),
    putIO u none,record_steps_bound op a ha input dimension tail,?_⟩
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hA',Option.bind_some,paid_issue,
    Option.bind_some,hC']

theorem paid_records (ops : List NativeWord.Opcode) (input dimension tail : Bits) (v : Local) :
    ∃ (t : ℕ) (w : Local),t≤32*(NativeWord.encodeBlock ops).length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram t
        ⟨some (.readTag (.read .unary)),v,
          bodyStore input dimension (NativeWord.encodeBlock ops++tail) [] [] (fun _ => [])⟩=
      some ⟨some (.readTag (.read .unary)),w,
        bodyStore input dimension tail [] [] (fun _ => [])⟩ := by
  induction ops generalizing v with
  | nil => exact ⟨0,v,by simp [NativeWord.encodeBlock],rfl⟩
  | cons op ops ih =>
    obtain ⟨a,u,ha,hA⟩ := paid_record op input dimension (NativeWord.encodeBlock ops++tail) v
    obtain ⟨b,w,hb,hB⟩ := ih u
    refine ⟨a+b,w,?_,?_⟩
    · simpa only [NativeWord.encodeBlock,List.flatMap_cons,List.length_append,Nat.mul_add]
        using Nat.add_le_add ha hb
    · have hin : NativeWord.encodeBlock (op::ops)++tail=
          NativeWord.encodeOpcode op++(NativeWord.encodeBlock ops++tail) := by
        simp only [NativeWord.encodeBlock,List.flatMap_cons,List.append_assoc]
      rw [hin,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hA,Option.bind_some,hB]

/-- Real paid trajectory for the whole dispatcher, including arbitrary dirty
incoming operand ports. The actual stream and dimension remain readonly. -/
theorem paid_dispatch (n : ℕ) (ops : List NativeWord.Opcode)
    (ports : Fin 5 → Bits) (v : Local) :
    let bytes := natBits n++(NativeWord.encodeBlock ops++natBits 0)
    ∃ (t : ℕ) (w : Local),0<t ∧ t≤64*(1+bytes.length+portsTicks ports) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram t
        ⟨some (.boot .emit),v,bodyStore bytes.reverse n.bits [] [] [] ports⟩=
      some ⟨some .done,w,bodyStore bytes.reverse n.bits [] [] [] (fun _ => [])⟩ := by
  dsimp only
  let bytes := natBits n++(NativeWord.encodeBlock ops++natBits 0)
  let a := 2*bytes.length+13*n.bits.length+21
  obtain ⟨u,hH⟩ := header_prefix n (NativeWord.encodeBlock ops++natBits 0) ports v
  have hH' := (classical_to_paid a _ _ hH (by simp)).1
  have hC := clear_ports
    (bodyStore bytes.reverse n.bits (NativeWord.encodeBlock ops++natBits 0) [] [] ports) u
  have hs : emptyPorts (bodyStore bytes.reverse n.bits (NativeWord.encodeBlock ops++natBits 0) [] [] ports)=
      bodyStore bytes.reverse n.bits (NativeWord.encodeBlock ops++natBits 0) [] [] (fun _ => []) := by
    funext bank; cases bank <;> rfl
  rw [hs] at hC
  have hC' := (classical_to_paid (portsTicks ports) _ _ hC (by simp)).1
  obtain ⟨b,z,hb,hB⟩ := paid_records ops bytes.reverse n.bits (natBits 0) (putIO u none)
  obtain ⟨w,hE⟩ := end_of_stream bytes.reverse n.bits z
  have hE' := (classical_to_paid 31 _ _ hE (by simp)).1
  refine ⟨a+portsTicks ports+b+31,w,?_,?_,?_⟩
  · dsimp [a]; omega
  · have hL : bytes.length=2*n.bits.length+1+(NativeWord.encodeBlock ops).length+1 := by
      simp only [bytes,List.length_append,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length,
        show (natBits 0).length=1 from rfl]
      omega
    change a+portsTicks ports+b+31≤64*(1+bytes.length+portsTicks ports)
    dsimp [a]
    omega
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hH',Option.bind_some,hC',
      Option.bind_some,hB,Option.bind_some,hE']

section PaidEmbed
variable {pc bankCount n : ℕ}
    (P : HybridController.Program pc bankCount)
    (banks : Bank → Fin bankCount) (labels : Label → Fin pc)
    (E : (Bank → Bits) → Fin bankCount → Bits)
    (hE : ∀ S k,E S (banks k)=S k)
    (hupdate : ∀ S k bits,E (Function.update S k bits)=Function.update (E S) (banks k) bits)
    (hcode : ∀ l body,code l=.classical body →
      P.code (labels l)=.classical (NativeControllerAssembly.mapStmt banks labels body))
    (hknown : ∀ gate,P.code (labels (.issue (.known gate)))=
      .known gate (labels (.clearPorts 0 0)))
    (hforward : P.code (labels (.issue .forward))=.forward (labels (.clearPorts 0 0)))
    (hbackward : P.code (labels (.issue .backward))=.backward (labels (.clearPorts 0 0)))

include hE hupdate hcode hknown hforward hbackward in
private theorem paid_step_frame
    (B : Matrix (Reg n) (Reg n) ℂ) (l : Label) (v : Local) (S : Bank → Bits)
    (X : Operator (HybridController.Dimension n)) (hne : paidProgram l≠.halt) :
    ∃ (Y : Operator (HybridController.Dimension n)) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      HybridController.step P B
        ⟨NativeControllerEmbedding.frameConfig E labels ⟨some l,v,S⟩,X,.running⟩=
      [⟨⟨NativeControllerEmbedding.frameConfig E labels
          (TM2.stepAux (paidProgram l) v S),Y,.running⟩,charge,events⟩] ∧
      charge.classical=1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (paidProgram l) v S := by
  by_cases his : ∃ request,l=.issue request
  · obtain ⟨request,rfl⟩ := his
    cases request with
    | known gate =>
      let args := HybridController.arguments P
        (NativeControllerEmbedding.frameConfig E labels ⟨some (.issue (.known gate)),v,S⟩)
      refine ⟨conjBranch (HybridController.knownMatrix n gate args) X,
        {classical:=1,gates:=1},[.known gate args],?_,?_⟩
      · simp [HybridController.step,HybridController.single,HybridController.advance,
          NativeControllerEmbedding.frameConfig,hknown,paidProgram,code,requestInstruction,
          TM2.stepAux,args]
      · simp [paidProgram,code,requestInstruction,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    | forward =>
      refine ⟨conjBranch (HybridController.oracleMatrix n B) X,
        {classical:=1,forward:=1},[.forward],?_,?_⟩
      · simp [HybridController.step,HybridController.single,HybridController.advance,
          NativeControllerEmbedding.frameConfig,hforward,paidProgram,code,requestInstruction,TM2.stepAux]
      · simp [paidProgram,code,requestInstruction,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    | backward =>
      refine ⟨conjBranch (HybridController.oracleMatrix n B)ᴴ X,
        {classical:=1,backward:=1},[.backward],?_,?_⟩
      · simp [HybridController.step,HybridController.single,HybridController.advance,
          NativeControllerEmbedding.frameConfig,hbackward,paidProgram,code,requestInstruction,TM2.stepAux]
      · simp [paidProgram,code,requestInstruction,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
  · have hc : ∃ body,code l=.classical body := by
      cases l <;> first
        | exact ⟨_,rfl⟩
        | exact False.elim (his ⟨_,rfl⟩)
        | exact False.elim (hne rfl)
    obtain ⟨body,hbody⟩ := hc
    refine ⟨X,{classical:=1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock body v S},[.classical],?_,?_⟩
    · change HybridController.step P B ⟨⟨some (labels l),v,E S⟩,X,.running⟩=_
      rw [HybridController.step_classical P B (labels l) v (E S) X
        (NativeControllerAssembly.mapStmt banks labels body) (hcode l body hbody)]
      rw [NativeControllerEmbedding.mapStmt_step_frame banks labels E hE hupdate,
        NativeControllerEmbedding.mapStmt_clock_frame banks labels E hE hupdate]
      simp only [paidProgram,hbody,HybridController.classicalReceipt,List.replicate_one]
    · simp only [paidProgram,hbody]

include hE hupdate hcode hknown hforward hbackward in
/-- Each successful live paid trajectory transports to one ACTUAL hybrid run.
The receipt's accumulated classical fee is exactly this trajectory's real
sweep sum, including one unit for each ordinary gate/query dispatch. -/
theorem paid_run_frame
    (B : Matrix (Reg n) (Reg n) ℂ) (t : ℕ)
    (first last : TM2.Cfg (fun _ : Bank => Bool) Label Local)
    (X : Operator (HybridController.Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram t first=some last) (hl : last.l≠none) :
    ∃ (Y : Operator (HybridController.Dimension n)) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      HybridController.run P B t
        ⟨NativeControllerEmbedding.frameConfig E labels first,X,.running⟩=
      [⟨⟨NativeControllerEmbedding.frameConfig E labels last,Y,.running⟩,charge,events⟩] ∧
      charge.classical=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock paidProgram t first := by
  induction t generalizing first X with
  | zero =>
    have he : first=last := Option.some.inj hr
    subst first
    exact ⟨X,{},[],rfl,rfl⟩
  | succ t ih =>
    rcases first with ⟨l,v,S⟩
    cases l with
    | none => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step] at hr
    | some l =>
      have hne : paidProgram l≠.halt := by
        intro hh
        have hn : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram t ⟨none,v,S⟩=some last := by
          simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,hh,TM2.stepAux] using hr
        exact live_source_run paidProgram t _ last hn hl rfl
      let next := TM2.stepAux (paidProgram l) v S
      have hs : TM2.step paidProgram ⟨some l,v,S⟩=some next := rfl
      obtain ⟨Y,price,events,hStep,hPrice⟩ :=
        paid_step_frame P banks labels E hE hupdate hcode hknown hforward hbackward B l v S X hne
      obtain ⟨Z,rest,restEvents,hRest,hRestPrice⟩ := ih next Y (by
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hr)
      dsimp only [next] at hRest
      refine ⟨Z,price.add rest,events++restEvents,?_,?_⟩
      · rw [HybridController.run,hStep]
        simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,hRest,List.map_cons,List.map_nil]
      · change price.classical+rest.classical=_
        rw [hPrice,hRestPrice]
        simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs]

end PaidEmbed

/-- A uniform, fixed coefficient. Its inputs are sizes of the actual fixed
paid table, never fields supplied by the original input. -/
def dispatchResourceCoefficient (d s : ℕ) : ℕ :=
  64*s*(2+64*d)+(1+64*d)+65

private theorem dispatch_resource_arithmetic (W t d s height clock : ℕ)
    (hW : 1≤W) (ht : t≤64*W) (hh : height≤W+d*t)
    (hc : clock≤t*s*(W+d*t+1)) :
    height≤(1+64*d)*W ∧ clock≤dispatchResourceCoefficient d s*W^2 := by
  have hd := Nat.mul_le_mul_left d ht
  have hheight : height≤(1+64*d)*W := by nlinarith only [hh,hd]
  have hcap : W+d*t+1≤(2+64*d)*W := by nlinarith only [hd,hW]
  have hclock : clock≤(64*s*(2+64*d))*W^2 := by
    calc
      clock≤t*s*(W+d*t+1) := hc
      _≤(64*W)*s*((2+64*d)*W) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right s ht) hcap
      _=(64*s*(2+64*d))*W^2 := by ring
  refine ⟨hheight,hclock.trans ?_⟩
  apply Nat.mul_le_mul_right
  dsimp [dispatchResourceCoefficient]
  omega

theorem dispatch_initial_height (n : ℕ) (ops : List NativeWord.Opcode)
    (ports : Fin 5 → Bits) :
    let bytes := natBits n++(NativeWord.encodeBlock ops++natBits 0)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight (bodyStore bytes.reverse n.bits [] [] [] ports)≤
      1+bytes.length+portsTicks ports := by
  dsimp only
  let bytes : Bits := natBits n++(NativeWord.encodeBlock ops++natBits 0)
  let W : ℕ := 1+bytes.length+portsTicks ports
  have hdim : n.bits.length≤bytes.length := by
    dsimp only [bytes]
    simp only [List.length_append,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
    omega
  have hports : ∀ i : Fin 5,(ports i).length≤portsTicks ports := by
    intro i
    fin_cases i
    · change (ports 0).length≤portsTicks ports
      dsimp only [portsTicks,clearTicks,bodyStore]
      omega
    · change (ports 1).length≤portsTicks ports
      dsimp only [portsTicks,clearTicks,bodyStore]
      omega
    · change (ports 2).length≤portsTicks ports
      dsimp only [portsTicks,clearTicks,bodyStore]
      omega
    · change (ports 3).length≤portsTicks ports
      dsimp only [portsTicks,clearTicks,bodyStore]
      omega
    · change (ports 4).length≤portsTicks ports
      dsimp only [portsTicks,clearTicks,bodyStore]
      omega
  have hTapes : ∀ bank : Bank,
      (bodyStore bytes.reverse n.bits [] [] [] ports bank).length≤W := by
    intro bank
    cases bank
    case input => simp only [bodyStore,List.length_reverse]; dsimp [W]; omega
    case dimension => simp only [bodyStore]; dsimp [W]; omega
    case operand i =>
      change (ports i).length≤W
      exact (hports i).trans (by dsimp [W]; omega)
    all_goals exact Nat.zero_le W
  change Finset.univ.sup (fun bank : Bank =>
    (bodyStore bytes.reverse n.bits [] [] [] ports bank).length)≤W
  exact Finset.sup_le (fun bank _ => hTapes bank)

section PaidResourceEmbed
variable {pc bankCount n : ℕ}
    (P : HybridController.Program pc bankCount)
    (banks : Bank → Fin bankCount) (labels : Label → Fin pc)
    (E : (Bank → Bits) → Fin bankCount → Bits)
    (hE : ∀ S k,E S (banks k)=S k)
    (hupdate : ∀ S k bits,E (Function.update S k bits)=Function.update (E S) (banks k) bits)
    (hcode : ∀ l body,code l=.classical body →
      P.code (labels l)=.classical (NativeControllerAssembly.mapStmt banks labels body))
    (hports : ∀ i,P.operands i=banks (.operand i))
    (hknown : ∀ gate,P.code (labels (.issue (.known gate)))=
      .known gate (labels (.clearPorts 0 0)))
    (hforward : P.code (labels (.issue .forward))=.forward (labels (.clearPorts 0 0)))
    (hbackward : P.code (labels (.issue .backward))=.backward (labels (.clearPorts 0 0)))

include hE hupdate hcode hknown hforward hbackward in
/-- Every earlier actual prefix has precisely the paid source's stack frame
and the same accumulated sweep fee. No extra prefix-classical or clock
certificate is assumed; live completion rules out crossing a halt. -/
theorem paid_prefix_frame
    (B : Matrix (Reg n) (Reg n) ℂ) (t j : ℕ)
    (first last : TM2.Cfg (fun _ : Bank => Bool) Label Local)
    (X : Operator (HybridController.Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram t first=some last)
    (hl : last.l≠none) (hj : j≤t) :
    ∃ (middle : TM2.Cfg (fun _ : Bank => Bool) Label Local)
      (Y : Operator (HybridController.Dimension n)) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram j first=some middle ∧ middle.l≠none ∧
      HybridController.run P B j
        ⟨NativeControllerEmbedding.frameConfig E labels first,X,.running⟩=
        [⟨⟨NativeControllerEmbedding.frameConfig E labels middle,Y,.running⟩,charge,events⟩] ∧
      charge.classical=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock paidProgram j first ∧
      (∀ k,(middle.stk k).length≤
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes paidProgram*j) := by
  have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram (j+(t-j)) first=some last := by
    simpa only [Nat.add_sub_of_le hj] using hr
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add] at hs
  cases hp : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram j first with
  | none => simp only [hp,Option.bind_none,reduceCtorEq] at hs
  | some middle =>
    have htail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram (t-j) middle=some last := by
      simpa only [hp,Option.bind_some] using hs
    have hmid := live_source_run paidProgram (t-j) middle last htail hl
    obtain ⟨Y,charge,events,hRun,hClock⟩ :=
      paid_run_frame P banks labels E hE hupdate hcode hknown hforward hbackward
        B j first middle X hp hmid
    refine ⟨middle,Y,charge,events,rfl,hmid,hRun,hClock,?_⟩
    apply NativeWordMachine.fixed_program_final_lengths_le paidProgram j
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk) first middle hp
    intro k
    exact Finset.le_sup (f:=fun k => (first.stk k).length) (Finset.mem_univ k)

include hE hupdate hcode hports hknown hforward hbackward in
/-- Complete paid dispatch with its real accumulated classical fee and an
all-prefix source-height cap. The same witnesses give the chronological CP
action, request trace, oracle-direction ledger, readonly sources and cleanup.
The quadratic fee bounds only THIS dispatcher segment; no native-producer
clock is squared or hidden in it. -/
theorem dispatch_resources
    (B : Matrix (Reg n) (Reg n) ℂ) (ops : List NativeWord.Opcode)
    (ports : Fin 5 → Bits) (v : Local) (X : Operator (HybridController.Dimension n)) :
    let bytes := natBits n++(NativeWord.encodeBlock ops++natBits 0)
    let W := 1+bytes.length+portsTicks ports
    ∃ (ticks : ℕ) (w : Local) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      0<ticks ∧ ticks≤64*W ∧
      charge.public=wordPublicCharge ops ∧ HybridController.requestRecords events=ops ∧
      HybridController.run P B ticks
        ⟨NativeControllerEmbedding.frameConfig E labels
          ⟨some (.boot .emit),v,bodyStore bytes.reverse n.bits [] [] [] ports⟩,X,.running⟩ =
        [⟨⟨NativeControllerEmbedding.frameConfig E labels
            ⟨some .done,w,bodyStore bytes.reverse n.bits [] [] [] (fun _ => [])⟩,
            wordAction n B ops X,.running⟩,charge,events⟩] ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram ticks
        ⟨some (.boot .emit),v,bodyStore bytes.reverse n.bits [] [] [] ports⟩=
        some ⟨some .done,w,bodyStore bytes.reverse n.bits [] [] [] (fun _ => [])⟩ ∧
      charge.classical=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock paidProgram ticks
        ⟨some (.boot .emit),v,bodyStore bytes.reverse n.bits [] [] [] ports⟩ ∧
      charge.classical≤dispatchResourceCoefficient (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes paidProgram)
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor paidProgram)*W^2 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight paidProgram ticks
        ⟨some (.boot .emit),v,bodyStore bytes.reverse n.bits [] [] [] ports⟩≤
        (1+64*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes paidProgram)*W ∧
      (NativeWord.Legal n ops → HybridController.legalEvents n events) := by
  dsimp only
  let bytes := natBits n++(NativeWord.encodeBlock ops++natBits 0)
  let W := 1+bytes.length+portsTicks ports
  let first : TM2.Cfg (fun _ : Bank => Bool) Label Local :=
    ⟨some (.boot .emit),v,bodyStore bytes.reverse n.bits [] [] [] ports⟩
  obtain ⟨ticks,w,actualCharge,actualEvents,ht,hTicks,hpub,hreq,hRun,hPaid,hLegal⟩ :=
    dispatch_run P banks labels E hE hupdate hcode hports hknown hforward hbackward B ops ports v X
  obtain ⟨Y,charge,events,hRun',hClock⟩ :=
    paid_run_frame P banks labels E hE hupdate hcode hknown hforward hbackward
      B ticks first _ X hPaid (by simp)
  have heq := List.cons.inj (hRun.symm.trans hRun')
  have hfee := congrArg (fun e : HybridController.Execution pc bankCount n => e.charge.classical) heq.1
  change actualCharge.classical=charge.classical at hfee
  have hinit : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk≤W := dispatch_initial_height n ops ports
  have hheight := NativeWordMachine.fixed_program_height_le paidProgram ticks first
  have hclock := NativeWordMachine.fixed_program_clock_le paidProgram ticks first
  have hheight' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight paidProgram ticks first≤
      W+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes paidProgram*ticks :=
    hheight.trans (Nat.add_le_add_right hinit _)
  have hclock' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock paidProgram ticks first≤
      ticks*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor paidProgram*(W+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes paidProgram*ticks+1) :=
    hclock.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hinit _) 1))
  obtain ⟨hh,hc⟩ := dispatch_resource_arithmetic W ticks
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes paidProgram) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor paidProgram)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight paidProgram ticks first)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock paidProgram ticks first) (by dsimp [W]; omega) hTicks hheight' hclock'
  refine ⟨ticks,w,actualCharge,actualEvents,ht,hTicks,hpub,hreq,hRun,hPaid,?_,?_,hh,hLegal⟩
  · exact hfee.trans hClock
  · rw [hfee,hClock]
    exact hc

end PaidResourceEmbed


end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeDispatch
