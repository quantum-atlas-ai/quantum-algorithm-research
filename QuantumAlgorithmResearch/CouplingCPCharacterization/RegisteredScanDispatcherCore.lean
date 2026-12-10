import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGatePacketMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMeasureMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTrivialMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredInitialRepeat
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! One finite stack program for normal running-controller dispatch.
The finite prefix probe is actual tape code, and its saved cells are restored
before entering a branch program. Neither its route nor the configuration
is supplied by the initial finite local. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDispatcherCore
set_option autoImplicit false
open Turing

abbrev CommonSlot := RegisteredScanConfiguredNatCopy.Slot
abbrev GateSlot := RegisteredScanGateRecordMachine.Slot
abbrev GateLocal := RegisteredScanGateRecordMachine.Local
abbrev CommonLocal := RegisteredScanConfiguredNatCopy.Local
abbrev Local := Option Bool × GateLocal × CommonLocal

inductive Slot where
  | bank (k : CommonSlot) | counter | savedPrefix | reply | temporary
  deriving DecidableEq,Fintype
inductive Route where | gate | measure | trivial | repeat
  deriving DecidableEq,Fintype
inductive Action where | gate | measure deriving DecidableEq,Fintype
inductive ProbeKind where
  | gate (tag : Fin 5) | emptyWord | emptyErase | zeroRepeat | finish | measure | positiveRepeat
  deriving DecidableEq,Fintype

def probePrefix : ProbeKind → Bits
  | .gate tag => [false,true,false]++natBits tag.val
  | .emptyWord => [false,true,false]++natBits 5
  | .emptyErase => [false,true,true,false,false]
  | .zeroRepeat => [false,true,true,true,false]
  | .finish => [false,false]
  | .measure => [false,true,true,false,true]
  | .positiveRepeat => [false,true,true,true,true]
def routeOf : ProbeKind → Route
  | .gate _ => .gate | .measure => .measure | .positiveRepeat => .repeat | _ => .trivial

inductive Move where | actionOut (kind : Action) | actionReply | silentReply
  deriving DecidableEq,Fintype
inductive Label where
  | probe | restore (route : Route) (l : Fin 1)
  | gate (l : RegisteredScanGatePacketMachine.Label)
  | measure (l : RegisteredScanMeasureMachine.Label)
  | trivial (l : RegisteredScanTrivialMachine.Label)
  | repeat (l : RegisteredScanConfiguredInitialRepeat.Label)
  | seedAction (kind : Action) | seedSilent | move (job : Move) (l : Fin 1) | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.probe⟩

def getIO (v : Local) : Option Bool := v.1
def putIO (v : Local) (b : Option Bool) : Local := (b,v.2)
def getGate (v : Local) : GateLocal := v.2.1
def putGate (v : Local) (g : GateLocal) : Local := (v.1,g,v.2.2)
def getRepeat (v : Local) : CommonLocal := v.2.2
def putRepeat (v : Local) (r : CommonLocal) : Local := (v.1,v.2.1,r)
abbrev getMeasure := getRepeat
abbrev putMeasure := putRepeat
theorem getIO_put (v : Local) (b : Option Bool) : getIO (putIO v b)=b := rfl
theorem putIO_put (v : Local) (a b : Option Bool) : putIO (putIO v a) b=putIO v b := rfl
theorem putIO_get (v : Local) : putIO v (getIO v)=v := rfl
theorem getGate_put (v : Local) (g : GateLocal) : getGate (putGate v g)=g := rfl
theorem putGate_put (v : Local) (a b : GateLocal) : putGate (putGate v a) b=putGate v b := rfl
theorem putGate_get (v : Local) : putGate v (getGate v)=v := rfl
theorem getRepeat_put (v : Local) (r : CommonLocal) : getRepeat (putRepeat v r)=r := rfl
theorem putRepeat_put (v : Local) (a b : CommonLocal) : putRepeat (putRepeat v a) b=putRepeat v b := rfl
theorem putRepeat_get (v : Local) : putRepeat v (getRepeat v)=v := rfl

def empty : Slot → Bits := fun _ => []
def only (k : Slot) (bits : Bits) : Slot → Bits := Function.update empty k bits
def readerOnly (bits : Bits) : Slot → Bits := only (.bank .reader) bits
def replyOnly (bits : Bits) : Slot → Bits := only .reply bits
def bankOnly (k : CommonSlot) (bits : Bits) : Slot → Bits := only (.bank k) bits

def gateCode : GateSlot → Slot
  | .reader => .bank .reader | .markers => .bank .markers | .payload => .bank .payload
  | .value => .bank .value | .temporary => .bank .temporary | .output => .bank .output
  | .tag => .bank .tag
def measureCode : CommonSlot → Slot := Slot.bank
def repeatCode : RegisteredScanConfiguredInitialRepeat.Slot → Slot
  | .bank k => .bank k | .counter => .counter
def trivialCode : Fin 2 → Slot | 0 => .bank .reader | _ => .reply

def gateFrame (S : GateSlot → Bits) : Slot → Bits
  | .bank .reader => S .reader | .bank .markers => S .markers | .bank .payload => S .payload
  | .bank .value => S .value | .bank .temporary => S .temporary | .bank .output => S .output
  | .bank .tag => S .tag | _ => []
def measureFrame (S : CommonSlot → Bits) : Slot → Bits | .bank k => S k | _ => []
def repeatFrame (S : RegisteredScanConfiguredInitialRepeat.Slot → Bits) : Slot → Bits
  | .bank k => S (.bank k) | .counter => S .counter | _ => []
def trivialFrame (S : Fin 2 → Bits) : Slot → Bits
  | .bank .reader => S 0 | .reply => S 1 | _ => []

theorem gateFrame_at (S : GateSlot → Bits) (k : GateSlot) : gateFrame S (gateCode k)=S k := by cases k <;> rfl
theorem gateFrame_update (S : GateSlot → Bits) (k : GateSlot) (bs : Bits) :
    gateFrame (Function.update S k bs)=Function.update (gateFrame S) (gateCode k) bs := by
  funext j; cases k <;> cases j with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem measureFrame_at (S : CommonSlot → Bits) (k : CommonSlot) : measureFrame S (measureCode k)=S k := rfl
theorem measureFrame_update (S : CommonSlot → Bits) (k : CommonSlot) (bs : Bits) :
    measureFrame (Function.update S k bs)=Function.update (measureFrame S) (measureCode k) bs := by
  funext j; cases j <;> simp [measureFrame,measureCode,Function.update]
theorem repeatFrame_at (S : RegisteredScanConfiguredInitialRepeat.Slot → Bits)
    (k : RegisteredScanConfiguredInitialRepeat.Slot) : repeatFrame S (repeatCode k)=S k := by cases k <;> rfl
theorem repeatFrame_update (S : RegisteredScanConfiguredInitialRepeat.Slot → Bits)
    (k : RegisteredScanConfiguredInitialRepeat.Slot) (bs : Bits) :
    repeatFrame (Function.update S k bs)=Function.update (repeatFrame S) (repeatCode k) bs := by
  funext j; cases k <;> cases j <;> simp [repeatFrame,repeatCode,Function.update]
theorem trivialFrame_at (S : Fin 2 → Bits) (k : Fin 2) : trivialFrame S (trivialCode k)=S k := by fin_cases k <;> rfl
theorem trivialFrame_update (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    trivialFrame (Function.update S k bs)=Function.update (trivialFrame S) (trivialCode k) bs := by
  funext j; fin_cases k <;> cases j with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl

theorem gateFrame_initial (bits : Bits) :
    gateFrame (RegisteredScanGateRecordMachine.store bits [] [] [])=readerOnly bits := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem gateFrame_output (bits : Bits) :
    gateFrame (RegisteredScanGateRecordMachine.store [] [] [] bits)=bankOnly .output bits := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem measureFrame_initial (bits : Bits) :
    measureFrame (RegisteredScanMeasureMachine.store bits [] [] [] [])=readerOnly bits := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem measureFrame_output (bits : Bits) :
    measureFrame (RegisteredScanMeasureMachine.store [] [] bits [] [])=bankOnly .cfg bits := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem repeatFrame_initial (bits : Bits) :
    repeatFrame (RegisteredScanConfiguredInitialRepeat.store bits [] [] [] [])=readerOnly bits := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem repeatFrame_output (bits : Bits) :
    repeatFrame (RegisteredScanConfiguredInitialRepeat.store [] [] [] bits [])=bankOnly .output bits := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem trivialFrame_initial (bits : Bits) :
    trivialFrame (RegisteredScanTrivialMachine.store bits [])=readerOnly bits := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem trivialFrame_output (bits : Bits) :
    trivialFrame (RegisteredScanTrivialMachine.store [] bits)=replyOnly bits := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl

def calleeEntry : Route → Label
  | .gate => .gate .header | .measure => .measure .start
  | .trivial => .trivial .start | .repeat => .repeat .start
def restoreCode : Fin 2 → Slot | 0 => .savedPrefix | _ => .bank .reader
def moveCode : Move → Fin 2 → Slot
  | .actionOut .gate,0 => .bank .output | .actionOut .measure,0 => .bank .cfg
  | .actionOut _,_ => .temporary
  | .actionReply,0 => .temporary | .actionReply,_ => .reply
  | .silentReply,0 => .bank .output | .silentReply,_ => .reply
def moveNext : Move → Label
  | .actionOut _ => .move .actionReply 0 | _ => .done

def pushReply : Bits → TM2.Stmt (fun _ : Slot => Bool) Label Local →
    TM2.Stmt (fun _ : Slot => Bool) Label Local
  | [],q => q
  | b::bs,q => .push .reply (fun _ => b) (pushReply bs q)

/-- Each inspected cell is physically saved, including cells used only to
distinguish a branch. It will be transferred back before the callee. -/
def readSaveBranch (zero one : TM2.Stmt (fun _ : Slot => Bool) Label Local) :
    TM2.Stmt (fun _ : Slot => Bool) Label Local :=
  .pop (.bank .reader) (fun v b => putIO v b)
    (.push .savedPrefix (fun v => (getIO v).getD false)
      (.branch (fun v => (getIO v).getD false) one zero))
def readSaveExpect (bit : Bool) (next : TM2.Stmt (fun _ : Slot => Bool) Label Local) :
    TM2.Stmt (fun _ : Slot => Bool) Label Local :=
  if bit then readSaveBranch .halt next else readSaveBranch next .halt
def leaf (route : Route) : TM2.Stmt (fun _ : Slot => Bool) Label Local :=
  .goto (fun _ => .restore route 0)

/-- The six canonical tag fields are distinguished in tag position only. -/
def wordProbe : TM2.Stmt (fun _ : Slot => Bool) Label Local :=
  readSaveBranch (leaf .gate)
    (readSaveBranch (readSaveExpect true (leaf .gate))
      (readSaveBranch
        (readSaveBranch (readSaveExpect true (leaf .gate)) (readSaveExpect true (leaf .gate)))
        (readSaveExpect false
          (readSaveBranch
            (readSaveExpect false (readSaveExpect true (leaf .gate)))
            (readSaveExpect false (readSaveExpect true (leaf .trivial)))))))

def probeStmt : TM2.Stmt (fun _ : Slot => Bool) Label Local :=
  readSaveExpect false (readSaveBranch (leaf .trivial)
    (readSaveBranch wordProbe
      (readSaveBranch (readSaveBranch (leaf .trivial) (leaf .measure))
        (readSaveBranch (leaf .trivial) (leaf .repeat)))))

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .probe => probeStmt
  | .restore route l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt restoreCode (Label.restore route) (calleeEntry route)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .gate l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt gateCode Label.gate (.seedAction .gate) getGate putGate
      (RegisteredScanGatePacketMachine.program l)
  | .measure l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt measureCode Label.measure (.seedAction .measure) getMeasure putMeasure
      (RegisteredScanMeasureMachine.program l)
  | .trivial l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt trivialCode Label.trivial .done getIO putIO
      (RegisteredScanTrivialMachine.program l)
  | .repeat l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt repeatCode Label.repeat .seedSilent getRepeat putRepeat
      (RegisteredScanConfiguredInitialRepeat.program l)
  | .seedAction kind => pushReply [true,false] (.goto (fun _ => .move (.actionOut kind) 0))
  | .seedSilent => pushReply [false] (.goto (fun _ => .move .silentReply 0))
  | .move job l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (moveCode job) (Label.move job) (moveNext job)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .halt

theorem init_eq (payload : Bits) :
    (TM2.init (.bank .reader : Slot) payload : TM2.Cfg (fun _ : Slot => Bool) Label Local)=
      ⟨some .probe,default,readerOnly payload⟩ := rfl
theorem replyOnly_eq (bits : Bits) : replyOnly bits=Function.update (fun _ : Slot => []) .reply bits := rfl

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDispatcherCore
