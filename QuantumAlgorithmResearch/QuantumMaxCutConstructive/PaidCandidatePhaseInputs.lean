import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidAngleInput
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual preparation of the three original candidate phase arguments.
Five fields are parsed, the sum is computed by the canonical natural adder,
and every repeated field is physically copied before the three output words
are reversed.  Original fields, the sum and the fixed zero remain as residue. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidatePhaseInputs
inductive Slot where
 | raw | reader | markers | payload | value | readTemp | copyTemp | field (i : Fin 5)
 | zero | sumForward | addition (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot) | wordForward | output (j : Fin 3)
 deriving DecidableEq, Fintype
inductive Label where
 | start (l : Fin 1) | read (i : Fin 5) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | drain (i : Fin 5) (l : Fin 1)
 | reset (i : Fin 5) | seed | sumCopy (i : Fin 2) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label) | sumTransfer (l : Fin 1)
 | addition (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Label) | jobCopy (j : Fin 3) (f : Fin 4) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
 | jobTransfer (j : Fin 3) (l : Fin 1) | done
 deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot (j : Fin 3) : Slot := .output j
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w, v.2)
def getAdd (v : Local) := v.2.1
def putAdd (v : Local) (w : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode (i : Fin 5) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
 | .reader => .reader | .markers => .markers | .payload => .payload | .value => .value
 | .temporary => .readTemp | .output => .field i
def afterField (i : Fin 5) : Label :=
 if h : i.val + 1 < 5 then .read ⟨i.val+1,h⟩ (.read .unary) else .seed
def afterSumCopy (i : Fin 2) : Label := if i = 0 then .sumCopy 1 .emit else .sumTransfer 0
def sumCopyCode (i : Fin 2) : Fin 3 → Slot
 | 0 => .field (if i = 0 then 3 else 1) | 1 => .copyTemp | _ => .sumForward
def sumTransferCode : Fin 2 → Slot | 0 => .sumForward | _ => .addition .raw
def jobSource (j : Fin 3) (f : Fin 4) : Slot :=
 if f = 0 then .field 4 else if f = 3 then .field 0
 else if f = 1 then (if j = 2 then .field 3 else .zero)
 else if j = 0 then .field 2 else if j = 1 then .addition .output else .field 1
def jobCopyCode (j : Fin 3) (f : Fin 4) : Fin 3 → Slot
 | 0 => jobSource j f | 1 => .copyTemp | _ => .wordForward
def afterJobCopy (j : Fin 3) (f : Fin 4) : Label :=
 if h : f.val + 1 < 4 then .jobCopy j ⟨f.val+1,h⟩ .emit else .jobTransfer j 0
def jobTransferCode (j : Fin 3) : Fin 2 → Slot | 0 => .wordForward | _ => .output j
def afterJob (j : Fin 3) : Label :=
 if h : j.val + 1 < 3 then .jobCopy ⟨j.val+1,h⟩ 0 .emit else .done
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
 | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read 0 (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode i) (Label.read i) (.drain i 0) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .value) (Label.drain i) (.reset i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .reset i => .load (fun _ => default) (.goto (fun _ => afterField i))
 | .seed => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .zero (natBits 0) (.goto (fun _ => .sumCopy 0 .emit))
 | .sumCopy i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (sumCopyCode i) (Label.sumCopy i) (afterSumCopy i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
 | .sumTransfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt sumTransferCode Label.sumTransfer (.addition default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .addition l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.addition Label.addition (.jobCopy 0 0 .emit) getAdd putAdd (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program l)
 | .jobCopy j f l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (jobCopyCode j f) (Label.jobCopy j f) (afterJobCopy j f) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
 | .jobTransfer j l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (jobTransferCode j) (Label.jobTransfer j) (afterJob j) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .done => .load (fun _ => default) .halt

structure Store where
 reader : Bits
 value : Bits
 fields : Fin 5 → Bits
 zero : Bits
 sumForward : Bits
 addRaw : Bits
 addOut : Bits
 wordForward : Bits
 outputs : Fin 3 → Bits
def empty : Store := ⟨[],[],fun _ => [],[],[],[],[],[],fun _ => []⟩
def tape (raw : Bits) (S : Store) : Slot → Bits
 | .raw => raw | .reader => S.reader | .value => S.value | .field i => S.fields i
 | .zero => S.zero | .sumForward => S.sumForward | .addition .raw => S.addRaw
 | .addition .output => S.addOut | .wordForward => S.wordForward | .output j => S.outputs j | _ => []
def input (q r s t d : ℕ) : Bits :=
 natBits q ++ (natBits r ++ (natBits s ++ (natBits t ++ natBits d)))
def phaseInput (q r s t d : ℕ) : Fin 3 → Bits
 | 0 => PaidAngleInput.input q s 0 d
 | 1 => PaidAngleInput.input q (r+t) 0 d
 | _ => PaidAngleInput.input q r t d
def initial (q r s t d : ℕ) : Config := TM2.init rawSlot (input q r s t d).reverse
def fields (q r s t d : ℕ) : Fin 5 → Bits
 | 0 => (natBits q).reverse | 1 => (natBits r).reverse | 2 => (natBits s).reverse
 | 3 => (natBits t).reverse | _ => (natBits d).reverse
def finalStore (q r s t d : ℕ) : Store :=
 {empty with fields := fields q r s t d, zero := (natBits 0).reverse, addOut := (natBits (r+t)).reverse, outputs := fun j => (phaseInput q r s t d j).reverse}
def finalState (q r s t d : ℕ) : Slot → Bits := tape [] (finalStore q r s t d)
def budgetCoefficient : ℕ := 1000000
def budget (q r s t d : ℕ) := budgetCoefficient*(1+(input q r s t d).length)^2
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)
def drainBudget (n : ℕ) := n.bits.length^2+3*n.bits.length+3

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ allowance := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc


private theorem startCode_inj : Function.Injective startCode := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [startCode]
private theorem readCode_inj (i : Fin 5) : Function.Injective (readCode i) := by
 intro a b h; cases a <;> cases b <;> simp_all [readCode]
private theorem sumCopyCode_inj (i : Fin 2) : Function.Injective (sumCopyCode i) := by
 intro a b h; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [sumCopyCode]
private theorem sumTransferCode_inj : Function.Injective sumTransferCode := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [sumTransferCode]
private theorem jobCopyCode_inj (j : Fin 3) (f : Fin 4) : Function.Injective (jobCopyCode j f) := by
 intro a b h; fin_cases j <;> fin_cases f <;> fin_cases a <;> fin_cases b <;> simp_all [jobCopyCode,jobSource]
private theorem jobTransferCode_inj (j : Fin 3) : Function.Injective (jobTransferCode j) := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [jobTransferCode]

theorem start_call (bits : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
  ⟨some (.read 0 (.read .unary)),default,tape [] {empty with reader := bits}⟩ (20*(1+bits.length)^2) := by
 have hi : (TM2.init rawSlot bits.reverse : Config) = ⟨some (.start 0),default,tape bits.reverse empty⟩ := by
  change (⟨some (.start 0),default,Function.update (fun _ => []) rawSlot bits.reverse⟩ : Config) = _
  congr 1
  funext k; cases k with
  | addition k => cases k <;> simp [tape,empty,rawSlot]
  | _ => simp [tape,empty,rawSlot]
 rw [hi]
 have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
 have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 refine lift startCode startCode_inj Label.start (.read 0 (.read .unary)) getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
  default _ _ _ _ _ _ _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro j hj
   cases j with
   | raw => exact (hj 0 rfl).elim
   | reader => exact (hj 1 rfl).elim
   | addition k => cases k <;> rfl
   | _ => rfl

theorem field_call (i : Fin 5) (n : ℕ) (tail : Bits) (S : Store) (W : ℕ)
 (hr : S.reader = natBits n ++ tail) (hv : S.value = []) (hf : S.fields i = [])
 (hl : (natBits n ++ tail).length ≤ W) (hn : n.bits.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.read i (.read .unary)),default,tape [] S⟩
  ⟨some (afterField i),default,tape [] {S with reader := tail,value := [],fields := Function.update S.fields i (natBits n).reverse}⟩
  (600*(1+W)^2) := by
 obtain ⟨ticks,hread,hcost⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail [] (getRead default)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hread hcost
 have e0 := lift (readCode i) (readCode_inj i) (Label.read i) (.drain i 0) getRead putRead
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl)
  default (tape [] S) (tape [] {S with reader := tail,value := n.bits,fields := Function.update S.fields i (natBits n).reverse})
  _ _ _ _ _ ⟨ticks,hread,hcost⟩
  (by intro k; cases k <;> simp [readCode,tape,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store,hr,hv,hf])
  (by intro k; cases k <;> simp [readCode,tape,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store])
  (by
   intro j hj
   cases j with
   | reader => exact (hj .reader rfl).elim
   | value => exact (hj .value rfl).elim
   | field j =>
     have hji : j ≠ i := fun h => hj .output (by subst j; rfl)
     simp [tape,hji]
   | addition k => cases k <;> rfl
   | _ => rfl)
 have ed := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run n.bits (getIO (putRead default (readLast n)))
 have ec := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock n.bits (getIO (putRead default (readLast n)))
 have e1 := lift (fun _ : Fin 1 => .value) (fun _ _ _ => Subsingleton.elim _ _)
  (Label.drain i) (.reset i) getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) (putRead default (readLast n))
  (tape [] {S with reader := tail,value := n.bits,fields := Function.update S.fields i (natBits n).reverse})
  (tape [] {S with reader := tail,value := [],fields := Function.update S.fields i (natBits n).reverse})
  _ _ _ _ _ ⟨n.bits.length+1,ed,ec.le⟩
  (by intro k; fin_cases k; rfl) (by intro k; fin_cases k; rfl)
  (by intro j hj; cases j with
    | value => exact (hj 0 rfl).elim
    | addition k => cases k <;> rfl
    | _ => rfl)
 have e2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.reset i),putRead default (readLast n),tape [] {S with reader := tail,value := [],fields := Function.update S.fields i (natBits n).reverse}⟩
  ⟨some (afterField i),default,tape [] {S with reader := tail,value := [],fields := Function.update S.fields i (natBits n).reverse}⟩ 1 := ⟨1,rfl,le_rfl⟩
 apply ((e0.trans e1).trans e2).mono
 have hl2 := Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2
 have hn2 := Nat.pow_le_pow_left hn 2
 change 500*(1+(natBits n++tail).length)^2+(n.bits.length^2+3*n.bits.length+3)+1 ≤ _
 nlinarith only [hl2,hn,hn2,Nat.zero_le W]

theorem seed_call (S : Store) (hz : S.zero = []) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .seed,default,tape [] S⟩
  ⟨some (.sumCopy 0 .emit),default,tape [] {S with zero := (natBits 0).reverse}⟩ 4 := by
 refine ⟨1,?_,?_⟩
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
   simp only [TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
   congr 2
   funext k
   cases k with
   | addition k => cases k <;> simp [tape,hz]
   | _ => simp [tape,hz]
 · change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program .seed) default (tape [] S) ≤ 4
   simp [program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,tape,hz,natBits]

def sumStack (S : Store) (i : Fin 2) := S.fields (if i = 0 then 3 else 1)
def jobStack (S : Store) (j : Fin 3) (f : Fin 4) : Bits :=
 if f = 0 then S.fields 4 else if f = 3 then S.fields 0
 else if f = 1 then (if j = 2 then S.fields 3 else S.zero)
 else if j = 0 then S.fields 2 else if j = 1 then S.addOut else S.fields 1

theorem sum_copy_call (i : Fin 2) (S : Store) (W : ℕ)
 (hs : (sumStack S i).length ≤ W) (ho : S.sumForward.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.sumCopy i .emit),default,tape [] S⟩
  ⟨some (afterSumCopy i),default,tape [] {S with sumForward := (sumStack S i).reverse++S.sumForward}⟩
  (100*(1+W)^2) := by
 have e := lift (sumCopyCode i) (sumCopyCode_inj i) (Label.sumCopy i) (afterSumCopy i)
  getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl)
  default (tape [] S) (tape [] {S with sumForward := (sumStack S i).reverse++S.sumForward})
  _ _ _ _ _ ⟨2*(sumStack S i).length+3,(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete (sumStack S i) S.sumForward (getIO default)).1,
   Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_clock_bound (sumStack S i) S.sumForward (getIO default)⟩
  (by intro k; fin_cases i <;> fin_cases k <;> rfl)
  (by intro k; fin_cases i <;> fin_cases k <;> rfl)
  (by intro j hj; cases j with
   | sumForward => exact (hj 2 rfl).elim
   | addition k => cases k <;> rfl
   | _ => rfl)
 apply e.mono
 have hp := Nat.pow_le_pow_left (show 1+(sumStack S i).length+S.sumForward.length ≤ 2*(1+W) by omega) 2
 nlinarith only [hp]

theorem sum_transfer_call (S : Store) (W : ℕ) (hr : S.addRaw = []) (hl : S.sumForward.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.sumTransfer 0),default,tape [] S⟩
  ⟨some (.addition default),default,tape [] {S with sumForward := [],addRaw := S.sumForward.reverse}⟩
  (20*(1+W)^2) := by
 have eh := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run S.sumForward [] (getIO default)
 have ec := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock S.sumForward [] (getIO default)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at eh ec
 have e := lift sumTransferCode sumTransferCode_inj Label.sumTransfer (.addition default)
  getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
  default (tape [] S) (tape [] {S with sumForward := [],addRaw := S.sumForward.reverse})
  _ _ _ _ (20*(1+S.sumForward.length)^2) ⟨S.sumForward.length+1,eh,ec.le.trans (by nlinarith)⟩
  (by intro k; fin_cases k <;> simp [sumTransferCode,tape,hr])
  (by intro k; fin_cases k <;> rfl)
  (by intro j hj; cases j with
   | sumForward => exact (hj 0 rfl).elim
   | addition k => cases k <;> first | rfl | exact (hj 1 rfl).elim
   | _ => rfl)
 exact e.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2))



theorem addition_call (r t : ℕ) (S : Store)
 (hr : S.addRaw = (natBits r++natBits t).reverse) (ho : S.addOut = []) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.addition default),default,tape [] S⟩
  ⟨some (.jobCopy 0 0 .emit),default,tape [] {S with addRaw := [],addOut := (natBits (r+t)).reverse}⟩
  (10000*(1+(natBits r++natBits t).length)^2) := by
 refine lift Slot.addition (fun _ _ h => Slot.addition.inj h) Label.addition (.jobCopy 0 0 .emit)
  getAdd putAdd (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program (fun _ => rfl) default _ _ _ _ _ _ _ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.source_exec r t) ?_ ?_ ?_
 · intro k; cases k <;> simp [tape,hr,ho]
 · intro k; cases k <;> rfl
 · intro j hj; cases j with
   | addition k => exact (hj k rfl).elim
   | _ => rfl

theorem job_copy_call (j : Fin 3) (f : Fin 4) (S : Store) (W : ℕ)
 (hs : (jobStack S j f).length ≤ W) (ho : S.wordForward.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.jobCopy j f .emit),default,tape [] S⟩
  ⟨some (afterJobCopy j f),default,tape [] {S with wordForward := (jobStack S j f).reverse++S.wordForward}⟩
  (100*(1+W)^2) := by
 have e := lift (jobCopyCode j f) (jobCopyCode_inj j f) (Label.jobCopy j f) (afterJobCopy j f)
  getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl)
  default (tape [] S) (tape [] {S with wordForward := (jobStack S j f).reverse++S.wordForward})
  _ _ _ _ _ ⟨2*(jobStack S j f).length+3,(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete (jobStack S j f) S.wordForward (getIO default)).1,
   Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_clock_bound (jobStack S j f) S.wordForward (getIO default)⟩
  (by intro k; fin_cases j <;> fin_cases f <;> fin_cases k <;> rfl)
  (by intro k; fin_cases j <;> fin_cases f <;> fin_cases k <;> rfl)
  (by intro k hk; cases k with
   | wordForward => exact (hk 2 rfl).elim
   | addition k => cases k <;> rfl
   | _ => rfl)
 apply e.mono
 have hp := Nat.pow_le_pow_left (show 1+(jobStack S j f).length+S.wordForward.length ≤ 2*(1+W) by omega) 2
 nlinarith only [hp]

theorem job_transfer_call (j : Fin 3) (S : Store) (W : ℕ)
 (hj : S.outputs j = []) (hl : S.wordForward.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.jobTransfer j 0),default,tape [] S⟩
  ⟨some (afterJob j),default,tape [] {S with wordForward := [],outputs := Function.update S.outputs j S.wordForward.reverse}⟩
  (20*(1+W)^2) := by
 have eh := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run S.wordForward [] (getIO default)
 have ec := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock S.wordForward [] (getIO default)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at eh ec
 have e := lift (jobTransferCode j) (jobTransferCode_inj j) (Label.jobTransfer j) (afterJob j)
  getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
  default (tape [] S) (tape [] {S with wordForward := [],outputs := Function.update S.outputs j S.wordForward.reverse})
  _ _ _ _ (20*(1+S.wordForward.length)^2) ⟨S.wordForward.length+1,eh,ec.le.trans (by nlinarith)⟩
  (by intro k; fin_cases k <;> simp [jobTransferCode,tape,hj])
  (by intro k; fin_cases k <;> simp [jobTransferCode,tape])
  (by
   intro k hk
   cases k with
   | wordForward => exact (hk 0 rfl).elim
   | output i =>
     have hij : i ≠ j := fun h => hk 1 (by subst i; rfl)
     simp [tape,hij]
   | addition k => cases k <;> rfl
   | _ => rfl)
 exact e.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2))




attribute [local simp] empty fields input sumStack jobStack phaseInput PaidAngleInput.input

theorem source_exec (q r s t d : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial q r s t d) ⟨none,default,finalState q r s t d⟩ (budget q r s t d) := by
 let N := (input q r s t d).length
 let P := (1+N)^2
 let W := 4*(1+N)
 let Q := (1+W)^2
 have hsum : (natBits (r+t)).length ≤ N+1 := by
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.sum_bits_length r t
  simp only [N,input,List.length_append,natBits_length]
  omega
 simp only [N,input,List.length_append] at hsum
 have hzero : (natBits 0).length = 1 := rfl
 let T5 : Bits := []
 let T4 := natBits d ++ T5
 let T3 := natBits t ++ T4
 let T2 := natBits s ++ T3
 let T1 := natBits r ++ T2
 let S0 : Store := {empty with reader := input q r s t d}
 let S1 : Store := {S0 with reader := T1,value := [],fields := Function.update S0.fields 0 (natBits q).reverse}
 let S2 : Store := {S1 with reader := T2,value := [],fields := Function.update S1.fields 1 (natBits r).reverse}
 let S3 : Store := {S2 with reader := T3,value := [],fields := Function.update S2.fields 2 (natBits s).reverse}
 let S4 : Store := {S3 with reader := T4,value := [],fields := Function.update S3.fields 3 (natBits t).reverse}
 let S5 : Store := {S4 with reader := T5,value := [],fields := Function.update S4.fields 4 (natBits d).reverse}
 let S6 : Store := {S5 with zero := (natBits 0).reverse}
 let S7 : Store := {S6 with sumForward := (sumStack S6 0).reverse++S6.sumForward}
 let S8 : Store := {S7 with sumForward := (sumStack S7 1).reverse++S7.sumForward}
 let S9 : Store := {S8 with sumForward := [],addRaw := S8.sumForward.reverse}
 let S10 : Store := {S9 with addRaw := [],addOut := (natBits (r+t)).reverse}
 let S11 : Store := {S10 with wordForward := (jobStack S10 0 0).reverse++S10.wordForward}
 let S12 : Store := {S11 with wordForward := (jobStack S11 0 1).reverse++S11.wordForward}
 let S13 : Store := {S12 with wordForward := (jobStack S12 0 2).reverse++S12.wordForward}
 let S14 : Store := {S13 with wordForward := (jobStack S13 0 3).reverse++S13.wordForward}
 let S15 : Store := {S14 with wordForward := [],outputs := Function.update S14.outputs 0 S14.wordForward.reverse}
 let S16 : Store := {S15 with wordForward := (jobStack S15 1 0).reverse++S15.wordForward}
 let S17 : Store := {S16 with wordForward := (jobStack S16 1 1).reverse++S16.wordForward}
 let S18 : Store := {S17 with wordForward := (jobStack S17 1 2).reverse++S17.wordForward}
 let S19 : Store := {S18 with wordForward := (jobStack S18 1 3).reverse++S18.wordForward}
 let S20 : Store := {S19 with wordForward := [],outputs := Function.update S19.outputs 1 S19.wordForward.reverse}
 let S21 : Store := {S20 with wordForward := (jobStack S20 2 0).reverse++S20.wordForward}
 let S22 : Store := {S21 with wordForward := (jobStack S21 2 1).reverse++S21.wordForward}
 let S23 : Store := {S22 with wordForward := (jobStack S22 2 2).reverse++S22.wordForward}
 let S24 : Store := {S23 with wordForward := (jobStack S23 2 3).reverse++S23.wordForward}
 let S25 : Store := {S24 with wordForward := [],outputs := Function.update S24.outputs 2 S24.wordForward.reverse}
 have e0 := start_call (input q r s t d)
 have e1 := field_call 0 q T1 S0 N
  (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta)
  (by simp +zetaDelta)
  (by simp only [N,input,List.length_append,natBits_length]; omega)
 have e2 := field_call 1 r T2 S1 N
  (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta)
  (by simp +zetaDelta)
  (by simp only [N,input,List.length_append,natBits_length]; omega)
 have e3 := field_call 2 s T3 S2 N
  (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta)
  (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
  (by simp only [N,input,List.length_append,natBits_length]; omega)
 have e4 := field_call 3 t T4 S3 N
  (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta)
  (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
  (by simp only [N,input,List.length_append,natBits_length]; omega)
 have e5 := field_call 4 d T5 S4 N
  (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta)
  (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
  (by simp only [N,input,List.length_append,natBits_length]; omega)
 have e6 := seed_call S5 (by simp +zetaDelta)
 have e7 := sum_copy_call 0 S6 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by simp +zetaDelta)
 have e8 := sum_copy_call 1 S7 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have e9 := sum_transfer_call S8 W (by simp +zetaDelta) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have e10 := (addition_call r t S9 (by simp +zetaDelta) (by simp +zetaDelta)).mono
  (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left
   (show 1+(natBits r++natBits t).length ≤ 1+N by simp only [N,input,List.length_append]; omega) 2))
 have e11 := job_copy_call 0 0 S10 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by simp +zetaDelta)
 have e12 := job_copy_call 0 1 S11 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have e13 := job_copy_call 0 2 S12 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have e14 := job_copy_call 0 3 S13 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have e15 := job_transfer_call 0 S14 W (by simp +zetaDelta) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have e16 := job_copy_call 1 0 S15 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by simp +zetaDelta)
 have e17 := job_copy_call 1 1 S16 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have e18 := job_copy_call 1 2 S17 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have e19 := job_copy_call 1 3 S18 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have e20 := job_transfer_call 1 S19 W (by simp +zetaDelta) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have e21 := job_copy_call 2 0 S20 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by simp +zetaDelta)
 have e22 := job_copy_call 2 1 S21 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have e23 := job_copy_call 2 2 S22 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have e24 := job_copy_call 2 3 S23 W (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega)) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have e25 := job_transfer_call 2 S24 W (by simp +zetaDelta) (by first | (solve | simp +zetaDelta) | (simp +zetaDelta; omega))
 have hfields : S25.fields = fields q r s t d := by
  funext i
  fin_cases i <;> simp +zetaDelta
 have hout : S25.outputs = fun j => (phaseInput q r s t d j).reverse := by
  funext j
  fin_cases j <;> simp +zetaDelta [List.append_assoc]
 have hfinal : S25 = finalStore q r s t d := by
  change Store.mk [] [] S25.fields (natBits 0).reverse [] [] (natBits (r+t)).reverse [] S25.outputs = _
  rw [hfields,hout]
  rfl
 have e26 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,tape [] S25⟩ ⟨none,default,tape [] S25⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee := ((((((((((((((((((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11).trans e12).trans e13).trans e14).trans e15).trans e16).trans e17).trans e18).trans e19).trans e20).trans e21).trans e22).trans e23).trans e24).trans e25).trans e26)
 rw [hfinal] at ee
 apply ee.mono
 have hQ : Q ≤ 25*P := by
  have hh : 1+W ≤ 5*(1+N) := by dsimp [W]; omega
  calc
   Q ≤ (5*(1+N))^2 := Nat.pow_le_pow_left hh 2
   _ = 25*P := by dsimp [P]; ring
 have hP : 1 ≤ P := Nat.one_le_pow 2 _ (by omega)
 change 20*P+600*P+600*P+600*P+600*P+600*P+4+100*Q+100*Q+20*Q+10000*P+
  100*Q+100*Q+100*Q+100*Q+20*Q+100*Q+100*Q+100*Q+100*Q+20*Q+
  100*Q+100*Q+100*Q+100*Q+20*Q+1 ≤ 1000000*P
 omega

theorem output (q r s t d : ℕ) (j : Fin 3) :
 finalState q r s t d (outputSlot j) = (phaseInput q r s t d j).reverse := rfl
theorem budget_bound (q r s t d : ℕ) :
 budget q r s t d ≤ 1000000*(1+(input q r s t d).length)^2 := le_rfl
theorem initial_state (q r s t d : ℕ) : (initial q r s t d).stk =
 Function.update (fun _ => []) rawSlot (input q r s t d).reverse := rfl
theorem fields_preserved (q r s t d : ℕ) (i : Fin 5) :
 finalState q r s t d (.field i) = fields q r s t d i := rfl
theorem sum_output (q r s t d : ℕ) :
 finalState q r s t d (.addition .output) = (natBits (r+t)).reverse := rfl
theorem zero_output (q r s t d : ℕ) :
 finalState q r s t d .zero = (natBits 0).reverse := rfl

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidatePhaseInputs
