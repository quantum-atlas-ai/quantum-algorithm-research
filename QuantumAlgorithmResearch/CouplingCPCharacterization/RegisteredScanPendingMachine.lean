import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredNatCopy
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A tape-driven pending-measurement feedback transaction. The received bit
is read into finite control by the header; it is not supplied as an initial
local value. The one branch schedules an X word, rather than executing it.
All claims concern canonical legal packets, not malformed-input validation. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPendingMachine
set_option autoImplicit false
open Turing
abbrev Slot := RegisteredScanConfiguredNatCopy.Slot
abbrev CommonLocal := RegisteredScanConfiguredNatCopy.Local
abbrev Local := Bool × CommonLocal
namespace Core
export RegisteredScanConfiguredNatCopy (program store readLast putIO getIO)
end Core

def getCommon (v : Local) : CommonLocal := v.2
def putCommon (v : Local) (w : CommonLocal) : Local := (v.1,w)
def getIO (v : Local) : Option Bool := Core.getIO v.2
def putIO (v : Local) (bit : Option Bool) : Local := (v.1,Core.putIO v.2 bit)
theorem putCommon_get (v : Local) : putCommon v (getCommon v)=v := by cases v; rfl
theorem putIO_get (v : Local) : putIO v (getIO v)=v := by
  cases v with
  | mk bit inner => simp only [putIO,getIO,RegisteredScanConfiguredNatCopy.putIO_getIO]

def gatePrefix : Bits := [false,true,false]++natBits 1

def store (reader value cfg tasks output : Bits) : Slot → Bits
  | .reader => reader | .value => value | .cfg => cfg | .tasks => tasks | .output => output | _ => []

def seed (bit : Bool) : Bits := if bit then gatePrefix.reverse else []
def nextBytes (wire : ℕ) (tail : Bits) (bit : Bool) : Bits :=
  if bit then (gatePrefix++natBits wire++natBits 5++tail).reverse else (false::tail).reverse

inductive Drain where | value | cfg | tasks deriving DecidableEq,Fintype
inductive Label where
  | header | seed | copy (l : RegisteredScanConfiguredNatCopy.Label)
  | drain (job : Drain) (l : Fin 1) | branch | zero
  | toTasks (l : Fin 1) | toOutput (l : Fin 1) | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.header⟩

def drainSlot : Drain → Slot | .value => .value | .cfg => .cfg | .tasks => .tasks
def drainCode (job : Drain) (_ : Fin 1) : Slot := drainSlot job
def drainNext : Drain → Label | .value => .drain .cfg 0 | .cfg => .branch | .tasks => .zero
def toTasksCode : Fin 2 → Slot | 0 => .reader | _ => .tasks
def toOutputCode : Fin 2 → Slot | 0 => .tasks | _ => .output

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .header => .pop .reader (fun v _ => v)
      (.pop .reader (fun v bit => (bit.getD false,v.2))
        (.pop .reader (fun v _ => v) (.pop .reader (fun v _ => v) (.goto (fun _ => .seed)))))
  | .seed => .branch Prod.fst
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .tasks gatePrefix (.goto (fun _ => .copy (.read (.read .unary)))))
      (.goto (fun _ => .copy (.read (.read .unary))))
  | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.copy (.drain .value 0) getCommon putCommon (Core.program l)
  | .drain job l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode job) (Label.drain job) (drainNext job)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .branch => .branch Prod.fst
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .tasks (natBits 5) (.goto (fun _ => .toTasks 0)))
      (.goto (fun _ => .drain .tasks 0))
  | .zero => .push .tasks (fun _ => false) (.goto (fun _ => .toTasks 0))
  | .toTasks l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt toTasksCode Label.toTasks (.toOutput 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .toOutput l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt toOutputCode Label.toOutput .done getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .halt

theorem store_reader (r v c t o : Bits) : store r v c t o .reader=r := rfl
theorem store_tasks (r v c t o : Bits) : store r v c t o .tasks=t := rfl
theorem store_update_reader (r v c t o bs : Bits) :
    Function.update (store r v c t o) .reader bs=store bs v c t o := by funext k; cases k <;> rfl
theorem store_update_tasks (r v c t o bs : Bits) :
    Function.update (store r v c t o) .tasks bs=store r v c bs o := by funext k; cases k <;> rfl

theorem header_call (bit : Bool) (payload : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .header,v,store ([true,bit,true,false]++payload) [] [] [] []⟩
      ⟨some .seed,(bit,v.2),store payload [] [] [] []⟩ (8*payload.length+25) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,TM2.stepAux,store_reader,store_update_reader]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      store_reader,store_update_reader]
    omega

theorem seed_call (bit : Bool) (reader : Bits) (v : CommonLocal) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .seed,(bit,v),store reader [] [] [] []⟩
      ⟨some (.copy (.read (.read .unary))),(bit,v),store reader [] [] (seed bit) []⟩ 49 := by
  refine ⟨1,?_,?_⟩
  · cases bit <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,TM2.stepAux,seed,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,store_tasks,store_update_tasks]
  · cases bit <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,store_tasks,gatePrefix,
      show natBits 1=[true,false,true] by rfl]

theorem core_store (reader value cfg tasks : Bits) : Core.store reader value cfg tasks []=
    store reader value cfg tasks [] := by funext k; cases k <;> rfl

def copyLast (wire : ℕ) (v : Local) : Local :=
  (v.1,Core.putIO (Core.readLast wire v.2) none)

theorem copy_call (wire : ℕ) (tail cfg tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy (.read (.read .unary))),v,store (natBits wire++tail) [] cfg tasks []⟩
      ⟨some (.drain .value 0),copyLast wire v,
        store tail wire.bits ((natBits wire).reverse++cfg) ((natBits wire).reverse++tasks) []⟩
      (1000*(1+(natBits wire).length+tail.length+cfg.length+tasks.length)^2) := by
  obtain ⟨ticks,hr,hc⟩ := RegisteredScanConfiguredNatCopy.complete_exact wire tail cfg tasks [] v.2
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.copy (.drain .value 0) getCommon putCommon
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Core.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    core_store] at hN hNC hc
  exact ⟨ticks,hN,hNC.trans_le hc⟩

def drainData : Drain → Bits → Bits → Bits → Bits
  | .value,v,_,_ => v | .cfg,_,c,_ => c | .tasks,_,_,t => t

def drainFrame (job : Drain) (r v c t o : Bits) (S : Fin 1 → Bits) : Slot → Bits :=
  match job with
  | .value => store r (S 0) c t o
  | .cfg => store r v (S 0) t o
  | .tasks => store r v c (S 0) o

def cleared : Drain → Bits → Bits → Bits → Bits → Bits → (Slot → Bits)
  | .value,r,_,c,t,o => store r [] c t o
  | .cfg,r,v,_,t,o => store r v [] t o
  | .tasks,r,v,c,_,o => store r v c [] o

theorem drainFrame_at (job : Drain) (r v c t o : Bits) (S : Fin 1 → Bits) (k : Fin 1) :
    drainFrame job r v c t o S (drainCode job k)=S k := by cases job <;> fin_cases k <;> rfl
theorem drainFrame_update (job : Drain) (r v c t o : Bits) (S : Fin 1 → Bits)
    (k : Fin 1) (bs : Bits) :
    drainFrame job r v c t o (Function.update S k bs)=
      Function.update (drainFrame job r v c t o S) (drainCode job k) bs := by
  funext j
  cases job <;> fin_cases k <;> cases j <;> rfl

theorem drainFrame_first (job : Drain) (r v c t o : Bits) :
    drainFrame job r v c t o (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (drainData job v c t))=store r v c t o := by
  cases job <;> funext k <;> cases k <;> rfl

theorem drainFrame_last (job : Drain) (r v c t o : Bits) :
    drainFrame job r v c t o (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack [])=cleared job r v c t o := by
  cases job <;> funext k <;> cases k <;> rfl

theorem drain_call (job : Drain) (r v c t o : Bits) (vlocal : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain job 0),vlocal,store r v c t o⟩
      ⟨some (drainNext job),putIO vlocal none,cleared job r v c t o⟩
      ((drainData job v c t).length^2+3*(drainData job v c t).length+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (drainCode job) (Label.drain job) (drainNext job) getIO putIO
    (drainFrame job r v c t o) (drainFrame_at job r v c t o) (drainFrame_update job r v c t o)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl)
    vlocal ((drainData job v c t).length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (drainData job v c t) (getIO vlocal))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    putIO_get,drainFrame_first,drainFrame_last] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock]⟩

theorem branch_true_call (reader tasks : Bits) (v : CommonLocal) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .branch,(true,v),store reader [] [] tasks []⟩
      ⟨some (.toTasks 0),(true,v),store reader [] [] ((natBits 5).reverse++tasks) []⟩
      (14*tasks.length+64) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,
      store_tasks,store_update_tasks]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,store_tasks,
      show (natBits 5).length=7 by rfl]
    omega

theorem branch_false_call (reader tasks : Bits) (v : CommonLocal) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .branch,(false,v),store reader [] [] tasks []⟩
      ⟨some (.drain .tasks 0),(false,v),store reader [] [] tasks []⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩

theorem zero_call (reader : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .zero,v,store reader [] [] [] []⟩
      ⟨some (.toTasks 0),v,store reader [] [] [false] []⟩ 4 := by
  refine ⟨1,?_,?_⟩ <;>
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      store_tasks,store_update_tasks]

def toTasksFrame (S : Fin 2 → Bits) : Slot → Bits := store (S 0) [] [] (S 1) []
def toOutputFrame (S : Fin 2 → Bits) : Slot → Bits := store [] [] [] (S 0) (S 1)
theorem toTasks_at (S : Fin 2 → Bits) (k : Fin 2) : toTasksFrame S (toTasksCode k)=S k := by fin_cases k <;> rfl
theorem toTasks_update (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    toTasksFrame (Function.update S k bs)=Function.update (toTasksFrame S) (toTasksCode k) bs := by
  funext j; fin_cases k <;> cases j <;> rfl
theorem toTasks_pair (a b : Bits) : toTasksFrame (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a b)=store a [] [] b [] := by
  funext k; cases k <;> rfl

theorem toOutput_at (S : Fin 2 → Bits) (k : Fin 2) : toOutputFrame S (toOutputCode k)=S k := by fin_cases k <;> rfl
theorem toOutput_update (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    toOutputFrame (Function.update S k bs)=Function.update (toOutputFrame S) (toOutputCode k) bs := by
  funext j; fin_cases k <;> cases j <;> rfl
theorem toOutput_pair (a b : Bits) : toOutputFrame (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a b)=store [] [] [] a b := by
  funext k; cases k <;> rfl

theorem toTasks_call (reader tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.toTasks 0),v,store reader [] [] tasks []⟩
      ⟨some (.toOutput 0),putIO v none,store [] [] [] (reader.reverse++tasks) []⟩
      (reader.length*(2*(reader.length+tasks.length)+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution toTasksCode Label.toTasks (.toOutput 0) getIO putIO
    toTasksFrame toTasks_at toTasks_update (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (reader.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run reader tasks (getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    putIO_get,toTasks_pair] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]⟩

theorem toOutput_call (tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.toOutput 0),v,store [] [] [] tasks []⟩
      ⟨some .done,putIO v none,store [] [] [] [] tasks.reverse⟩
      (tasks.length*(2*tasks.length+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution toOutputCode Label.toOutput .done getIO putIO
    toOutputFrame toOutput_at toOutput_update (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (tasks.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run tasks [] (getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    putIO_get,toOutput_pair,List.append_nil] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]; simp⟩

theorem done_call (output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,v,store [] [] [] [] output⟩
      ⟨none,v,store [] [] [] [] output⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩



/-- Both feedback cases are tape driven. All read, discarded, and copied data
is charged, and only the final forward output stack remains occupied. -/
theorem complete_poly (wire : ℕ) (tail : Bits) (bit : Bool) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .header,v,store ([true,bit,true,false]++natBits wire++tail) [] [] [] []⟩
      ⟨none,last,store [] [] [] [] (nextBytes wire tail bit).reverse⟩
      (1000000*(1+(natBits wire).length+tail.length)^2) := by
  let F := natBits wire
  let D := 1+F.length+tail.length
  let v₀ : Local := (bit,v.2)
  let v₁ := copyLast wire v₀
  let v₂ := putIO v₁ none
  let v₃ := putIO v₂ none
  have h₀ := header_call bit (F++tail) v
  have h₁ := seed_call bit (F++tail) v.2
  have h₂ := copy_call wire tail [] (seed bit) v₀
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at h₂
  have h₃ := drain_call .value tail wire.bits F.reverse (F.reverse++seed bit) [] v₁
  have h₄ := drain_call .cfg tail [] F.reverse (F.reverse++seed bit) [] v₂
  have hpre := (((h₀.trans h₁).trans h₂).trans h₃).trans h₄
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hD1 : D ≤ D^2 := by nlinarith
  have hF : F.length ≤ D := by dsimp [D]; omega
  have ht : tail.length ≤ D := by dsimp [D]; omega
  have hw : wire.bits.length ≤ D := by
    have hwf : wire.bits.length ≤ F.length := by dsimp [F]; simp [natBits]
    omega
  have hF2 := Nat.pow_le_pow_left hF 2
  have hw2 := Nat.pow_le_pow_left hw 2
  cases bit with
  | false =>
    simp only [seed,Bool.false_eq_true,↓reduceIte,List.append_nil] at hpre
    have h₅ := branch_false_call tail F.reverse v₃.2
    have h₆ := drain_call .tasks tail [] [] F.reverse [] v₃
    have h₇ := zero_call tail (putIO v₃ none)
    have h₈ := toTasks_call tail [false] (putIO v₃ none)
    have h₉ := toOutput_call (tail.reverse++[false]) (putIO (putIO v₃ none) none)
    have h₁₀ := done_call (tail.reverse++[false]).reverse
      (putIO (putIO (putIO v₃ none) none) none)
    have he := (((((hpre.trans h₅).trans h₆).trans h₇).trans h₈).trans h₉).trans h₁₀
    have ha : 1+F.length+tail.length ≤ D := by dsimp [D]; omega
    have ha2 := Nat.pow_le_pow_left ha 2
    have ht2 := Nat.mul_le_mul ht ht
    have hsum : tail.length+1 ≤ 2*D := by omega
    have hsum2 := Nat.pow_le_pow_left hsum 2
    have hc : 8*(F++tail).length+25+49+
        1000*(1+F.length+tail.length+(seed false).length)^2+
        (wire.bits.length^2+3*wire.bits.length+3)+
        (F.reverse.length^2+3*F.reverse.length+3)+1+
        (F.reverse.length^2+3*F.reverse.length+3)+4+
        (tail.length*(2*(tail.length+[false].length)+5)+3)+
        ((tail.reverse++[false]).length*(2*(tail.reverse++[false]).length+5)+3)+1 ≤
        1000000*D^2 := by
      simp only [seed,Bool.false_eq_true,↓reduceIte,List.length_nil,Nat.add_zero,
        List.length_append,List.length_reverse,List.length_cons]
      nlinarith
    refine ⟨putIO (putIO (putIO v₃ none) none) none,?_⟩
    have he' := he.mono hc
    simpa only [F,D,v₀,v₁,v₂,v₃,seed,nextBytes,Bool.false_eq_true,↓reduceIte,List.append_nil,List.nil_append,
      List.reverse_reverse,List.reverse_cons,List.reverse_nil,List.singleton_append,
      List.append_assoc] using he'
  | true =>
    let T := F.reverse++gatePrefix.reverse
    let U := (natBits 5).reverse++T
    have h₅ := branch_true_call tail T v₃.2
    have h₆ := toTasks_call tail U v₃
    have h₇ := toOutput_call (tail.reverse++U) (putIO v₃ none)
    have h₈ := done_call (tail.reverse++U).reverse (putIO (putIO v₃ none) none)
    have he := (((hpre.trans h₅).trans h₆).trans h₇).trans h₈
    have hP : gatePrefix.length=6 := rfl
    have h5 : (natBits 5).length=7 := rfl
    have ha : 1+F.length+tail.length+(seed true).length ≤ 7*D := by
      simp only [seed,↓reduceIte,List.length_reverse,hP]
      omega
    have ha2 := Nat.pow_le_pow_left ha 2
    have hT : T.length ≤ 7*D := by
      dsimp [T]
      simp only [List.length_append,List.length_reverse,hP]
      omega
    have hU : U.length ≤ 14*D := by
      dsimp [U]
      simp only [List.length_append,List.length_reverse,h5]
      omega
    have hQ : (tail.reverse++U).length ≤ 15*D := by
      simp only [List.length_append,List.length_reverse]
      omega
    have ht2 := Nat.mul_le_mul ht ht
    have htU := Nat.mul_le_mul ht hU
    have hQ2 := Nat.pow_le_pow_left hQ 2
    have hc : 8*(F++tail).length+25+49+
        1000*(1+F.length+tail.length+(seed true).length)^2+
        (wire.bits.length^2+3*wire.bits.length+3)+
        (F.reverse.length^2+3*F.reverse.length+3)+
        (14*T.length+64)+(tail.length*(2*(tail.length+U.length)+5)+3)+
        ((tail.reverse++U).length*(2*(tail.reverse++U).length+5)+3)+1 ≤
        1000000*D^2 := by
      simp only [List.length_append,List.length_reverse] at hQ hQ2 ⊢
      nlinarith
    refine ⟨putIO (putIO v₃ none) none,?_⟩
    have he' := he.mono hc
    simpa only [F,D,T,U,v₀,v₁,v₂,v₃,seed,nextBytes,↓reduceIte,List.append_nil,
      List.reverse_append,List.reverse_reverse,List.append_assoc] using he'

theorem init_eq (input : Bits) :
    (TM2.init (.reader : Slot) input : TM2.Cfg (fun _ : Slot => Bool) Label Local)=
      ⟨some .header,default,store input [] [] [] []⟩ := by
  have he : Function.update (fun _ : Slot => ([] : Bits)) .reader input=store input [] [] [] [] := by
    funext k; cases k <;> rfl
  exact congrArg (fun S => (⟨some .header,default,S⟩ :
    TM2.Cfg (fun _ : Slot => Bool) Label Local)) he

theorem output_eq (output : Bits) : store [] [] [] [] output=
    Function.update (fun _ : Slot => []) .output output := by
  funext k; cases k <;> rfl

/-- A single finite raw machine reads both feedback values from its input.
The reversed canonical feedback packet and reversed next request are explicit;
no external reversal or quantum action is included for free. -/
theorem raw_machine :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ (wire : ℕ) (tail : Bits) (bit : Bool), Runs M
        ([true,bit,true,false]++natBits wire++tail).reverse (nextBytes wire tail bit)
        (C*(1+(natBits wire).length+tail.length)^2)
        (C*(1+(natBits wire).length+tail.length)^2) := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program (.reader : Slot) (.output : Slot)
  refine ⟨q,M,2000000*C,Nat.mul_pos (by decide) hC,?_⟩
  intro wire tail bit
  obtain ⟨last,⟨ticks,hr,hc⟩⟩ := complete_poly wire tail bit default
  have hrun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
      (TM2.init (.reader : Slot) ([true,bit,true,false]++natBits wire++tail).reverse.reverse)=
      some ⟨none,last,Function.update (fun _ => []) (.output : Slot) (nextBytes wire tail bit).reverse⟩ := by
    rw [List.reverse_reverse,init_eq,← output_eq]
    exact hr
  have hraw := hM ([true,bit,true,false]++natBits wire++tail).reverse
    (nextBytes wire tail bit) ticks last hrun
  let D := 1+(natBits wire).length+tail.length
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hi : 1+([true,bit,true,false]++natBits wire++tail).reverse.length ≤ 5*D := by
    simp only [List.length_reverse,List.length_append,List.length_cons,List.length_nil]
    dsimp only [D]
    omega
  have ho : 1+(nextBytes wire tail bit).length ≤ 14*D := by
    cases bit with
    | false =>
      simp only [nextBytes,Bool.false_eq_true,↓reduceIte,List.length_reverse,List.length_cons]
      dsimp only [D]
      omega
    | true =>
      simp only [nextBytes,↓reduceIte,List.length_reverse,List.length_append,
        show gatePrefix.length=6 by rfl,show (natBits 5).length=7 by rfl]
      dsimp only [D]
      omega
  have hi2 := Nat.pow_le_pow_left hi 2
  have ho2 := Nat.pow_le_pow_left ho 2
  have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
      (TM2.init (.reader : Slot) ([true,bit,true,false]++natBits wire++tail).reverse.reverse) ≤
        1000000*D^2 := by
    rw [List.reverse_reverse,init_eq]
    exact hc
  have hb : C*((1+([true,bit,true,false]++natBits wire++tail).reverse.length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        (TM2.init (.reader : Slot) ([true,bit,true,false]++natBits wire++tail).reverse.reverse)+
      (1+(nextBytes wire tail bit).length)^2) ≤ (2000000*C)*D^2 := by
    have hs : (1+([true,bit,true,false]++natBits wire++tail).reverse.length)^2+
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
          (TM2.init (.reader : Slot) ([true,bit,true,false]++natBits wire++tail).reverse.reverse)+
        (1+(nextBytes wire tail bit).length)^2 ≤ 2000000*D^2 := by
      nlinarith
    calc
      _ ≤ C*(2000000*D^2) := Nat.mul_le_mul_left C hs
      _ = _ := by ring
  exact runs_mono hraw hb hb

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPendingMachine
