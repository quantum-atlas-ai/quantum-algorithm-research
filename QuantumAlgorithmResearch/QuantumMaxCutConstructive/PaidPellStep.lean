import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellRuntimeData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
set_option backward.isDefEq.respectTransparency false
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

/-! A physical Pell step from two original canonical natural fields.
Readonly copies feed two actual natural adders.  The original a/b tapes remain
as honest residue until the paid residual compiler erases all source banks. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellStep
inductive Slot where
 | raw | reader | markers | payload | value | readTemp | copyTemp | field (which : Bool)
 | buffer | addition (round : Bool) (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot)
 | hand (k : PaidFractionMultiplicationAdditionHandoff.Slot) | output
 deriving DecidableEq,Fintype
inductive Label where
 | start (l : Fin 1) | read (which : Bool) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
 | drain (which : Bool) (l : Fin 1) | reset (which : Bool)
 | copy (round which : Bool) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label) | transfer (round : Bool) (l : Fin 1)
 | addition (round : Bool) (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Label)
 | hand (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w,v.2)
def getAdd (v : Local) := v.2.1
def putAdd (v : Local) (w : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode (w : Bool) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
 | .reader => .reader | .markers => .markers | .payload => .payload | .value => .value
 | .temporary => .readTemp | .output => .field w
def afterField (w : Bool) : Label := if w then .copy false false .emit else .read true (.read .unary)
def copySource (round which : Bool) : Slot :=
 if which then (if round then .addition false .output else .field false) else .field true
def copyCode (round which : Bool) : Fin 3 → Slot
 | 0 => copySource round which | 1 => .copyTemp | _ => .buffer
def afterCopy (round which : Bool) : Label := if which then .transfer round 0 else .copy round true .emit
def transferCode (round : Bool) : Fin 2 → Slot | 0 => .buffer | _ => .addition round .raw
def afterAddition (round : Bool) : Label := if round then .hand default else .copy true false .emit
def handCode : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
 | .first => .addition true .output | .second => .addition false .output | .input => .output | k => .hand k
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
 | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read false (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read w l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode w) (Label.read w) (.drain w 0) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .drain w l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .value) (Label.drain w) (.reset w) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .reset w => .load (fun _ => default) (.goto (fun _ => afterField w))
 | .copy round which l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode round which) (Label.copy round which) (afterCopy round which) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
 | .transfer round l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (transferCode round) (Label.transfer round) (.addition round default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .addition round l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (Slot.addition round) (Label.addition round) (afterAddition round) getAdd putAdd (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program l)
 | .hand l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handCode Label.hand .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done => .load (fun _ => default) .halt
structure Store where
 reader : Bits
 value : Bits
 fields : Bool → Bits
 buffer : Bits
 addRaw : Bool → Bits
 addOut : Bool → Bits
 output : Bits
def empty : Store := ⟨[],[],fun _ => [],[],fun _ => [],fun _ => [],[]⟩
def tape (raw : Bits) (S : Store) : Slot → Bits
 | .raw => raw | .reader => S.reader | .value => S.value | .field w => S.fields w
 | .buffer => S.buffer | .addition w .raw => S.addRaw w
 | .addition w .output => S.addOut w | .output => S.output | _ => []
def input (a b : ℕ) := PellRuntimeData.encode (a,b)
def target (a b : ℕ) := PellRuntimeData.encode (PellRuntimeData.step (a,b))
def initial (a b : ℕ) : Config := TM2.init rawSlot (input a b).reverse
def finalStore (a b : ℕ) : Store :=
 {empty with fields := fun w => (natBits (if w then b else a)).reverse, output := (target a b).reverse}
def finalState (a b : ℕ) : Slot → Bits := tape [] (finalStore a b)
def budgetCoefficient : ℕ := 1000000
def budget (a b : ℕ) := budgetCoefficient*(1+(input a b).length)^2
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)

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
private theorem readCode_inj (w : Bool) : Function.Injective (readCode w) := by
 intro a b h; cases a <;> cases b <;> simp_all [readCode]
private theorem copyCode_inj (r w : Bool) : Function.Injective (copyCode r w) := by
 intro a b h; cases r <;> cases w <;> fin_cases a <;> fin_cases b <;> simp_all [copyCode,copySource]
private theorem transferCode_inj (r : Bool) : Function.Injective (transferCode r) := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [transferCode]
private theorem handCode_inj : Function.Injective handCode := by
 intro a b h; cases a <;> cases b <;> simp_all [handCode]
theorem start_call (bits : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
  ⟨some (.read false (.read .unary)),default,tape [] {empty with reader := bits}⟩ (20*(1+bits.length)^2) := by
 have hi : (TM2.init rawSlot bits.reverse : Config) = ⟨some (.start 0),default,tape bits.reverse empty⟩ := by
  change (⟨some (.start 0),default,Function.update (fun _ => []) rawSlot bits.reverse⟩ : Config) = _
  congr 1
  funext k; cases k with
  | addition w k => cases k <;> simp [tape,empty,rawSlot]
  | _ => simp [tape,empty,rawSlot]
 rw [hi]
 have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
 have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 refine lift startCode startCode_inj Label.start (.read false (.read .unary)) getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
  default _ _ _ _ _ _ _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro j hj
   cases j with
   | raw => exact (hj 0 rfl).elim
   | reader => exact (hj 1 rfl).elim
   | addition w k => cases k <;> rfl
   | _ => rfl

theorem field_call (i : Bool) (n : ℕ) (tail : Bits) (S : Store) (W : ℕ)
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
   | addition w k => cases k <;> rfl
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
    | addition w k => cases k <;> rfl
    | _ => rfl)
 have e2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.reset i),putRead default (readLast n),tape [] {S with reader := tail,value := [],fields := Function.update S.fields i (natBits n).reverse}⟩
  ⟨some (afterField i),default,tape [] {S with reader := tail,value := [],fields := Function.update S.fields i (natBits n).reverse}⟩ 1 := ⟨1,rfl,le_rfl⟩
 apply ((e0.trans e1).trans e2).mono
 have hl2 := Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2
 have hn2 := Nat.pow_le_pow_left hn 2
 change 500*(1+(natBits n++tail).length)^2+(n.bits.length^2+3*n.bits.length+3)+1 ≤ _
 nlinarith only [hl2,hn,hn2,Nat.zero_le W]

def copyStack (S : Store) (r w : Bool) : Bits :=
 if w then (if r then S.addOut false else S.fields false) else S.fields true

theorem copy_call (r w : Bool) (S : Store) (W : ℕ)
 (hs : (copyStack S r w).length ≤ W) (ho : S.buffer.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.copy r w .emit),default,tape [] S⟩
  ⟨some (afterCopy r w),default,tape [] {S with buffer := (copyStack S r w).reverse++S.buffer}⟩ (100*(1+W)^2) := by
 have e := lift (copyCode r w) (copyCode_inj r w) (Label.copy r w) (afterCopy r w)
  getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl)
  default (tape [] S) (tape [] {S with buffer := (copyStack S r w).reverse++S.buffer})
  _ _ _ _ _ ⟨2*(copyStack S r w).length+3,(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete (copyStack S r w) S.buffer (getIO default)).1,
   Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_clock_bound (copyStack S r w) S.buffer (getIO default)⟩
  (by intro k; cases r <;> cases w <;> fin_cases k <;> rfl)
  (by intro k; cases r <;> cases w <;> fin_cases k <;> rfl)
  (by intro j hj; cases j with
    | buffer => exact (hj 2 rfl).elim
    | addition v k => cases k <;> rfl
    | _ => rfl)
 apply e.mono
 have hp := Nat.pow_le_pow_left (show 1+(copyStack S r w).length+S.buffer.length ≤ 2*(1+W) by omega) 2
 nlinarith only [hp]

theorem transfer_call (r : Bool) (S : Store) (W : ℕ)
 (hr : S.addRaw r = []) (hl : S.buffer.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer r 0),default,tape [] S⟩
  ⟨some (.addition r default),default,tape [] {S with buffer := [],addRaw := Function.update S.addRaw r S.buffer.reverse}⟩
  (20*(1+W)^2) := by
 have eh := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run S.buffer [] (getIO default)
 have ec := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock S.buffer [] (getIO default)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at eh ec
 have e := lift (transferCode r) (transferCode_inj r) (Label.transfer r) (.addition r default)
  getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
  default (tape [] S) (tape [] {S with buffer := [],addRaw := Function.update S.addRaw r S.buffer.reverse})
  _ _ _ _ (20*(1+S.buffer.length)^2) ⟨S.buffer.length+1,eh,ec.le.trans (by nlinarith)⟩
  (by intro k; fin_cases k <;> simp [transferCode,tape,hr])
  (by intro k; fin_cases k <;> simp [transferCode,tape])
  (by intro j hj; cases j with
   | buffer => exact (hj 0 rfl).elim
   | addition w k =>
     by_cases hw : w=r
     · subst w; cases k <;> first | rfl | exact (hj 1 rfl).elim
     · cases k <;> simp [tape,hw]
   | _ => rfl)
 exact e.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2))

theorem addition_call (round : Bool) (a b : ℕ) (S : Store)
 (hr : S.addRaw round = (natBits a++natBits b).reverse) (ho : S.addOut round = []) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.addition round default),default,tape [] S⟩
  ⟨some (afterAddition round),default,tape [] {S with addRaw := Function.update S.addRaw round [], addOut := Function.update S.addOut round (natBits (a+b)).reverse}⟩
  (10000*(1+(natBits a++natBits b).length)^2) := by
 refine lift (Slot.addition round) (fun _ _ h => (Slot.addition.inj h).2) (Label.addition round) (afterAddition round)
  getAdd putAdd (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program (fun _ => rfl) default _ _ _ _ _ _ _ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.source_exec a b) ?_ ?_ ?_
 · intro k; cases k <;> simp [tape,hr,ho]
 · intro k; cases k <;> simp [tape,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.state]
 · intro j hj; cases j with
   | addition w k =>
     by_cases hw : w=round
     · subst w; exact (hj k rfl).elim
     · cases k <;> simp [tape,hw]
   | _ => rfl

theorem hand_call (S : Store) (W : ℕ)
 (ho : S.output = []) (h0 : (S.addOut false).length ≤ W) (h1 : (S.addOut true).length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.hand default),default,tape [] S⟩
  ⟨some .done,default,tape [] {S with addOut := fun _ => [],output := S.addOut false++S.addOut true}⟩
  (100*(1+W)^2) := by
 have e := lift handCode handCode_inj Label.hand .done getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
  PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl) default (tape [] S)
  (tape [] {S with addOut := fun _ => [],output := S.addOut false++S.addOut true})
  _ _ _ _ _ (PaidFractionMultiplicationAdditionHandoff.source_exec (S.addOut true) (S.addOut false))
  (by intro k; cases k <;> simp [handCode,tape,PaidFractionMultiplicationAdditionHandoff.state,ho])
  (by intro k; cases k <;> rfl)
  (by intro j hj; cases j with
   | addition w k => cases w <;> cases k <;> first | rfl | exact (hj .first rfl).elim | exact (hj .second rfl).elim
   | output => exact (hj .input rfl).elim
   | _ => rfl)
 exact e.mono (PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths _ _ h1 h0)

theorem nat_sum_length (a b : ℕ) : (natBits (a+b)).length ≤ (natBits a).length+(natBits b).length+1 := by
 have h := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.sum_bits_length a b
 simp only [natBits_length]
 omega

attribute [local simp] empty input copyStack PellRuntimeData.encode

theorem source_exec (a b : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial a b) ⟨none,default,finalState a b⟩ (budget a b) := by
 let N := (input a b).length
 let P := (1+N)^2
 let W := 4*(1+N)
 let Q := (1+W)^2
 have hsum := nat_sum_length a b
 have hnext := nat_sum_length (a+b) b
 have hnat : a+b+b = a+2*b := by omega
 let S0 : Store := {empty with reader := input a b}
 let S1 : Store := {S0 with reader := natBits b,value := [],fields := Function.update S0.fields false (natBits a).reverse}
 let S2 : Store := {S1 with reader := [],value := [],fields := Function.update S1.fields true (natBits b).reverse}
 let S3 : Store := {S2 with buffer := (copyStack S2 false false).reverse++S2.buffer}
 let S4 : Store := {S3 with buffer := (copyStack S3 false true).reverse++S3.buffer}
 let S5 : Store := {S4 with buffer := [],addRaw := Function.update S4.addRaw false S4.buffer.reverse}
 let S6 : Store := {S5 with addRaw := Function.update S5.addRaw false [],addOut := Function.update S5.addOut false (natBits (a+b)).reverse}
 let S7 : Store := {S6 with buffer := (copyStack S6 true false).reverse++S6.buffer}
 let S8 : Store := {S7 with buffer := (copyStack S7 true true).reverse++S7.buffer}
 let S9 : Store := {S8 with buffer := [],addRaw := Function.update S8.addRaw true S8.buffer.reverse}
 let S10 : Store := {S9 with addRaw := Function.update S9.addRaw true [],addOut := Function.update S9.addOut true (natBits (a+b+b)).reverse}
 let S11 : Store := {S10 with addOut := fun _ => [],output := S10.addOut false++S10.addOut true}
 have e0 := start_call (input a b)
 have e1 := field_call false a (natBits b) S0 N
  (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta)
  (by simp +zetaDelta)
  (by simp only [N,input,PellRuntimeData.encode,List.length_append,natBits_length]; omega)
 have e2 := field_call true b [] S1 N
  (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta)
  (by simp +zetaDelta)
  (by simp only [N,input,PellRuntimeData.encode,List.length_append,natBits_length]; omega)
 have e3 := copy_call false false S2 W (by simp +zetaDelta; omega) (by simp +zetaDelta)
 have e4 := copy_call false true S3 W (by simp +zetaDelta; omega) (by simp +zetaDelta; omega)
 have e5 := transfer_call false S4 W (by simp +zetaDelta) (by simp +zetaDelta; omega)
 have e6 := (addition_call false a b S5 (by simp +zetaDelta) (by simp +zetaDelta)).mono (by
  change 10000*(1+(input a b).length)^2 ≤ 10000*P
  rfl)
 have e7 := copy_call true false S6 W (by simp +zetaDelta; omega) (by simp +zetaDelta)
 have e8 := copy_call true true S7 W (by simp +zetaDelta; omega) (by simp +zetaDelta; omega)
 have e9 := transfer_call true S8 W (by simp +zetaDelta) (by simp +zetaDelta; omega)
 have e10 := (addition_call true (a+b) b S9 (by simp +zetaDelta) (by simp +zetaDelta)).mono (by
  change 10000*(1+(natBits (a+b)++natBits b).length)^2 ≤ 40000*P
  have hh : 1+(natBits (a+b)++natBits b).length ≤ 2*(1+N) := by
   simp only [List.length_append]
   dsimp [N,input,PellRuntimeData.encode]
   simp only [List.length_append]
   omega
  have hp := Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left hh 2)
  exact hp.trans_eq (by dsimp [P]; ring))
 have e11 := hand_call S10 W (by simp +zetaDelta) (by simp +zetaDelta; omega) (by simp +zetaDelta; omega)
 have hfields : S11.fields = fun w => (natBits (if w then b else a)).reverse := by funext w; cases w <;> simp +zetaDelta
 have hout : S11.output = (target a b).reverse := by simp +zetaDelta [target,PellRuntimeData.step,List.reverse_append,hnat]
 have hraw : S11.addRaw = fun _ => [] := by funext w; cases w <;> simp +zetaDelta
 have hfinal : S11 = finalStore a b := by
  change Store.mk [] [] S11.fields [] S11.addRaw (fun _ => []) S11.output = _
  rw [hfields,hout,hraw]
  rfl
 have e12 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,tape [] S11⟩ ⟨none,default,tape [] S11⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee := (((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11).trans e12
 rw [hfinal] at ee
 apply ee.mono
 have hQ : Q ≤ 25*P := by
  have hh : 1+W ≤ 5*(1+N) := by dsimp [W]; omega
  calc
   Q ≤ (5*(1+N))^2 := Nat.pow_le_pow_left hh 2
   _ = 25*P := by dsimp [P]; ring
 have hP : 1 ≤ P := Nat.one_le_pow 2 _ (by omega)
 change 20*P+600*P+600*P+100*Q+100*Q+20*Q+10000*P+
  100*Q+100*Q+20*Q+40000*P+100*Q+1 ≤ 1000000*P
 omega

theorem output (a b : ℕ) : finalState a b outputSlot = (PellRuntimeData.encode (PellRuntimeData.step (a,b))).reverse := rfl
theorem input_length (a b : ℕ) : (input a b).length = (natBits a).length+(natBits b).length := by
 simp only [input,PellRuntimeData.encode,List.length_append]
theorem output_length_bound (a b : ℕ) : (target a b).length ≤ 3*(1+(input a b).length) := by
 have hs := nat_sum_length a b
 have hn := nat_sum_length (a+b) b
 have he : a+2*b = a+b+b := by omega
 simp only [target,PellRuntimeData.step,PellRuntimeData.encode,List.length_append,input,he]
 omega
theorem budget_bound (a b : ℕ) : budget a b ≤ 1000000*(1+(input a b).length)^2 := le_rfl

theorem initial_state (a b : ℕ) : (initial a b).stk =
 Function.update (fun _ => []) rawSlot (input a b).reverse := rfl
theorem field_preserved (a b : ℕ) (w : Bool) :
 finalState a b (.field w) = (natBits (if w then b else a)).reverse := rfl

def rawCoefficient (R : ℕ) : ℕ :=
 1+1000000+41*16+R*((1000000+1)^2+3*(1000000+1)+3)+2

private theorem raw_budget_bound (a b : ℕ) :
 PaidResidualCompiler.rawBudget (K := Slot) (input a b) (target a b) (budget a b) ≤
 rawCoefficient (Fintype.card Slot)*(1+(input a b).length)^4 := by
 let u := 1+(input a b).length
 have hu : 1 ≤ u := by dsimp [u]; omega
 have h24 : u^2 ≤ u^4 := Nat.pow_le_pow_right hu (by decide : 2 ≤ 4)
 have h14 : 1 ≤ u^4 := Nat.one_le_pow 4 _ hu
 have h12 : u ≤ u^2 := Nat.le_pow (by decide)
 have hn : (input a b).length ≤ u^2 := by
  have hh : (input a b).length ≤ u := by dsimp only [u]; omega
  exact hh.trans h12
 have hs : (input a b).length+budget a b ≤ (1000000+1)*u^2 := by
  change (input a b).length+1000000*u^2 ≤ _
  omega
 have hs2 : ((input a b).length+budget a b)^2 ≤ (1000000+1)^2*u^4 := by
  have hh := Nat.mul_le_mul hs hs
  nlinarith only [hh]
 have hs4 := hs.trans (Nat.mul_le_mul_left (1000000+1) h24)
 have ho : 1+(target a b).length ≤ 4*u := by
  have h := output_length_bound a b
  change (target a b).length ≤ 3*u at h
  omega
 have ho2 : (1+(target a b).length)^2 ≤ 16*u^4 := by
  have hh := Nat.pow_le_pow_left ho 2
  have he : (4*u)^2 = 16*u^2 := by ring
  rw [he] at hh
  exact hh.trans (Nat.mul_le_mul_left 16 h24)
 have hc : ((input a b).length+budget a b)^2+3*((input a b).length+budget a b)+3 ≤
  ((1000000+1)^2+3*(1000000+1)+3)*u^4 := by
  nlinarith only [hs2,hs4,h14]
 have hcm := Nat.mul_le_mul_left (Fintype.card Slot) hc
 have hb : budget a b ≤ 1000000*u^4 := Nat.mul_le_mul_left 1000000 h24
 unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget rawCoefficient
 change u^2+(1000000*u^2+40*(1+(target a b).length)^2+
  Fintype.card Slot*(((input a b).length+budget a b)^2+3*((input a b).length+budget a b)+3)+2)+
  (1+(target a b).length)^2 ≤
  (1+1000000+41*16+Fintype.card Slot*((1000000+1)^2+3*(1000000+1)+3)+2)*u^4
 nlinarith only [h24,ho2,hcm,hb,h14]

/-- The machine and positive coefficient are fixed before both original
natural inputs.  Parsing, all readonly copies, both additions and erasure
belong to this same raw execution. -/
theorem raw_step :
 ∃ (q H : ℕ) (M : TM0.Machine Symbol (Fin (q+1))), 0 < H ∧
  ∀ a b : ℕ, Runs M (PellRuntimeData.encode (a,b))
   (PellRuntimeData.encode (PellRuntimeData.step (a,b)))
   (H*(1+(PellRuntimeData.encode (a,b)).length)^4)
   (H*(1+(PellRuntimeData.encode (a,b)).length)^4) := by
 obtain ⟨q,M,C,hC,hM⟩ := PaidResidualCompiler.raw_residual_compiler program rawSlot outputSlot
 refine ⟨q,C*rawCoefficient (Fintype.card Slot),M,Nat.mul_pos hC (by unfold rawCoefficient; omega),?_⟩
 intro a b
 have h := hM (input a b) (target a b) (budget a b) default (finalState a b) (source_exec a b) (output a b)
 have hf := Nat.mul_le_mul_left C (raw_budget_bound a b)
 have he : C*(rawCoefficient (Fintype.card Slot)*(1+(input a b).length)^4) =
  C*rawCoefficient (Fintype.card Slot)*(1+(input a b).length)^4 := by ring
 exact runs_mono h (hf.trans_eq he) (hf.trans_eq he)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellStep
