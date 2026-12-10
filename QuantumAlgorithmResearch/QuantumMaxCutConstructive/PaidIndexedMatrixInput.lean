import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellGridParameters
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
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

/-! Actual indexed matrix input preparation. The original index is parsed and
fed to the fixed Pell parameter machine. Its q field is parsed physically;
the untouched r/s/t and precision suffixes are transferred and copied to form
the five original matrix fields. Retained banks are honestly reported. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedMatrixInput
inductive Slot where
 | raw | reader | markers | payload | value | readTemp | index | quotient | tail | precision
 | copyTemp | buffer | output | call (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 deriving DecidableEq, Fintype
inductive Label (q : ℕ) where
 | transfer (i : Fin 5) (l : Fin 1) | read (quotient : Bool) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
 | drain (quotient : Bool) (l : Fin 1) | reset (quotient : Bool)
 | call (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q) | copy (i : Fin 3) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label) | done
 deriving DecidableEq, Fintype
instance (q : ℕ) : Inhabited (Label q) := ⟨.transfer 0 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × Symbol
abbrev Config (q : ℕ) := TM2.Cfg (fun _ : Slot => Bool) (Label q) Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w,v.2)
def getCall (v : Local) := v.2.1
def putCall (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def transferSource : Fin 5 → Slot | 0 => .raw | 1 => .reader | 2 => .call .output | 3 => .reader | _ => .buffer
def transferTarget : Fin 5 → Slot | 0 => .reader | 1 => .tail | 2 => .reader | 3 => .precision | _ => .output
def transferCode (i : Fin 5) : Fin 2 → Slot | 0 => transferSource i | _ => transferTarget i
def afterTransfer {q : ℕ} : Fin 5 → Label q
 | 0 => .read false (.read .unary) | 1 => .call default | 2 => .read true (.read .unary)
 | 3 => .copy 0 .emit | _ => .done
def readTarget (b : Bool) : Slot := if b then .quotient else .index
def readCode (b : Bool) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
 | .reader => .reader | .markers => .markers | .payload => .payload | .value => .value
 | .temporary => .readTemp | .output => readTarget b
def afterRead {q : ℕ} (b : Bool) : Label q := .transfer (if b then 3 else 1) 0
def callCode (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) : Slot := if k = .raw then .index else .call k
def copySource : Fin 3 → Slot | 0 => .precision | 1 => .tail | _ => .quotient
def copyCode (i : Fin 3) : Fin 3 → Slot | 0 => copySource i | 1 => .copyTemp | _ => .buffer
def afterCopy {q : ℕ} (i : Fin 3) : Label q :=
 if h : i.val + 1 < 3 then .copy ⟨i.val+1,h⟩ .emit else .transfer 4 0

def program {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) : Label q → TM2.Stmt (fun _ : Slot => Bool) (Label q) Local
 | .transfer i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (transferCode i) (Label.transfer i) (afterTransfer i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read b l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode b) (Label.read b) (.drain b 0) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .drain b l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .value) (Label.drain b) (.reset b) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .reset b => .load (fun _ => default) (.goto (fun _ => afterRead b))
 | .call l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt callCode Label.call (.transfer 2 0) getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l)
 | .copy i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode i) (Label.copy i) (afterCopy i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
 | .done => .load (fun _ => default) .halt

structure Store where
 raw : Bits
 reader : Bits
 value : Bits
 index : Bits
 quotient : Bits
 tail : Bits
 precision : Bits
 buffer : Bits
 output : Bits
 params : Bits
def empty : Store := ⟨[],[],[],[],[],[],[],[],[],[]⟩
def tape (S : Store) : Slot → Bits
 | .raw => S.raw | .reader => S.reader | .value => S.value | .index => S.index
 | .quotient => S.quotient | .tail => S.tail | .precision => S.precision | .buffer => S.buffer
 | .output => S.output | .call .output => S.params | _ => []
def tailWord (r s t : ℕ) : Bits := natBits r ++ (natBits s ++ natBits t)
def input (k r s t : ℕ) : Bits := natBits k ++ tailWord r s t
def paramsWord (k : ℕ) : Bits := natBits (PellGateParameters.denominator k) ++ natBits (PellGridTable.tablePrecision k)
def prepared (k r s t : ℕ) : Bits := natBits (PellGateParameters.denominator k) ++
 (natBits r ++ (natBits s ++ (natBits t ++ natBits (PellGridTable.tablePrecision k))))
def initial {q : ℕ} (k r s t : ℕ) : Config q := TM2.init rawSlot (input k r s t).reverse
def finalStore (k r s t : ℕ) : Store :=
 {empty with quotient := (natBits (PellGateParameters.denominator k)).reverse, tail := (tailWord r s t).reverse, precision := (natBits (PellGridTable.tablePrecision k)).reverse, output := (prepared k r s t).reverse}
def finalState (k r s t : ℕ) := tape (finalStore k r s t)
def width (k r s t : ℕ) := 100*(k+1)+(input k r s t).length+200
def paramTime (H c Cpar k : ℕ) := Cpar*PaidPellGridParameters.sizeBudget H c k
def budget (H c Cpar k r s t : ℕ) := 1000000*(1+width k r s t)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width k r s t) (paramTime H c Cpar k)+1
abbrev sourceSize := budget
def sizeBudget (H c Cpar k r s t : ℕ) :=
 let W := width k r s t
 let S := sourceSize H c Cpar k r s t
 42*(1+W)^2+S+Fintype.card Slot*((W+S)^2+3*(W+S)+3)+2
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)
def readUpdate (S : Store) (b : Bool) (bits : Bits) : Store :=
 if b then {S with quotient := bits} else {S with index := bits}
def moved (i : Fin 5) (S : Store) : Store :=
 match i with
 | 0 => {S with raw := [], reader := S.raw.reverse}
 | 1 => {S with reader := [], tail := S.reader.reverse}
 | 2 => {S with params := [], reader := S.params.reverse}
 | 3 => {S with reader := [], precision := S.reader.reverse}
 | _ => {S with buffer := [], output := S.buffer.reverse}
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

private theorem lift {q : ℕ} {K Λ σ : Type} [DecidableEq K]
    (R : TM0.Machine Symbol (Fin (q+1)))
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label q) (ret : Label q)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program R (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R) ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ allowance := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M (program R) hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc



private theorem transferCode_inj (i : Fin 5) : Function.Injective (transferCode i) := by
 intro a b h; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [transferCode,transferSource,transferTarget]
private theorem readCode_inj (b : Bool) : Function.Injective (readCode b) := by
 intro a c h; cases b <;> cases a <;> cases c <;> simp_all [readCode,readTarget]
private theorem callCode_inj : Function.Injective callCode := by
 intro a b h; simp only [callCode] at h; split_ifs at h <;> simp_all
private theorem copyCode_inj (i : Fin 3) : Function.Injective (copyCode i) := by
 intro a b h; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [copyCode,copySource]

section Execution
variable {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))

theorem transfer_call (i : Fin 5) (S : Store) (W : ℕ)
 (ht : tape S (transferTarget i) = []) (hl : (tape S (transferSource i)).length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.transfer i 0),default,tape S⟩
  ⟨some (afterTransfer i),default,tape (moved i S)⟩ (20*(1+W)^2) := by
 let bits := tape S (transferSource i)
 have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits [] (getIO default)
 have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits [] (getIO default)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 have e := lift M (transferCode i) (transferCode_inj i) (Label.transfer i) (afterTransfer i)
  getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
  default (tape S) (tape (moved i S)) _ _ _ _ (20*(1+bits.length)^2)
  ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩
  (by intro k; fin_cases k <;> simp [transferCode,bits,ht])
  (by intro k; fin_cases i <;> fin_cases k <;> rfl)
  (by
   intro j hj
   fin_cases i <;> cases j with
   | call k => cases k <;> first | rfl | exact (hj 0 rfl).elim
   | _ => first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim)
 exact e.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2))

theorem read_call (b : Bool) (n : ℕ) (tail : Bits) (S : Store) (W : ℕ)
 (hr : S.reader = natBits n ++ tail) (hv : S.value = []) (hf : tape S (readTarget b) = [])
 (hl : (natBits n ++ tail).length ≤ W) (hn : n.bits.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.read b (.read .unary)),default,tape S⟩
  ⟨some (afterRead b),default,tape (readUpdate {S with reader := tail,value := []} b (natBits n).reverse)⟩
  (600*(1+W)^2) := by
 obtain ⟨ticks,hread,hcost⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail [] (getRead default)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hread hcost
 let S1 := readUpdate {S with reader := tail,value := n.bits} b (natBits n).reverse
 let S2 := readUpdate {S with reader := tail,value := []} b (natBits n).reverse
 have e0 := lift M (readCode b) (readCode_inj b) (Label.read b) (.drain b 0) getRead putRead
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl)
  default (tape S) (tape S1) _ _ _ _ _ ⟨ticks,hread,hcost⟩
  (by intro k; cases b <;> cases k <;> simp_all [readCode,readTarget,tape,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store])
  (by intro k; cases b <;> cases k <;> simp [S1,readUpdate,readCode,readTarget,tape,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store])
  (by intro j hj; cases b <;> cases j with
   | call k => cases k <;> rfl
   | _ => first | rfl | exact (hj .reader rfl).elim | exact (hj .value rfl).elim | exact (hj .output rfl).elim)
 have ed := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run n.bits (getIO (putRead default (readLast n)))
 have ec := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock n.bits (getIO (putRead default (readLast n)))
 have e1 := lift M (fun _ : Fin 1 => .value) (fun _ _ _ => Subsingleton.elim _ _)
  (Label.drain b) (.reset b) getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) (putRead default (readLast n)) (tape S1) (tape S2)
  _ _ _ _ _ ⟨n.bits.length+1,ed,ec.le⟩
  (by intro k; fin_cases k; cases b <;> rfl) (by intro k; fin_cases k; cases b <;> rfl)
  (by intro j hj; cases b <;> cases j with
   | call k => cases k <;> rfl
   | _ => first | rfl | exact (hj 0 rfl).elim)
 have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.reset b),putRead default (readLast n),tape S2⟩
  ⟨some (afterRead b),default,tape S2⟩ 1 := ⟨1,rfl,le_rfl⟩
 apply ((e0.trans e1).trans er).mono
 have hl2 := Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2
 have hn2 := Nat.pow_le_pow_left hn 2
 change 500*(1+(natBits n++tail).length)^2+(n.bits.length^2+3*n.bits.length+3)+1 ≤ _
 nlinarith only [hl2,hn,hn2,Nat.zero_le W]

theorem params_call (k H c Cpar : ℕ)
 (hParams : ∀ j, Runs M (natBits j) (paramsWord j) (paramTime H c Cpar j) (paramTime H c Cpar j))
 (S : Store) (hi : S.index = (natBits k).reverse) (ho : S.params = []) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.call default),default,tape S⟩
  ⟨some (.transfer 2 0),default,tape {S with index := [],params := (paramsWord k).reverse}⟩
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits k).length (paramTime H c Cpar k)) := by
 refine lift M callCode callCode_inj Label.call (.transfer 2 0) getCall putCall
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M)
  (fun _ => rfl) default _ _ _ _ _ _ _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M _ _ _ _ (hParams k)) ?_ ?_ ?_
 · intro k; cases k <;> simp [callCode,tape,hi,ho]
 · intro k; cases k <;> simp [callCode,tape]
 · intro j hj
   cases j with
   | index => exact (hj .raw rfl).elim
   | call k => cases k <;> first | rfl | exact (hj .output rfl).elim
   | _ => rfl

theorem copy_call (i : Fin 3) (S : Store) (W : ℕ)
 (hs : (tape S (copySource i)).length ≤ W) (hb : S.buffer.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.copy i .emit),default,tape S⟩
  ⟨some (afterCopy i),default,tape {S with buffer := (tape S (copySource i)).reverse++S.buffer}⟩
  (100*(1+W)^2) := by
 let bits := tape S (copySource i)
 have e := lift M (copyCode i) (copyCode_inj i) (Label.copy i) (afterCopy i) getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl)
  default (tape S) (tape {S with buffer := bits.reverse++S.buffer}) _ _ _ _ _
  ⟨2*bits.length+3,(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete bits S.buffer (getIO default)).1,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_clock_bound bits S.buffer (getIO default)⟩
  (by intro k; fin_cases i <;> fin_cases k <;> rfl)
  (by intro k; fin_cases i <;> fin_cases k <;> rfl)
  (by intro j hj; cases j with
   | buffer => exact (hj 2 rfl).elim
   | call k => cases k <;> rfl
   | _ => rfl)
 apply e.mono
 have hp := Nat.pow_le_pow_left (show 1+bits.length+S.buffer.length ≤ 2*(1+W) by dsimp [bits]; omega) 2
 nlinarith only [hp]
end Execution

theorem lengths (k r s t : ℕ) :
 (input k r s t).length ≤ width k r s t ∧ (paramsWord k).length ≤ width k r s t ∧
 (prepared k r s t).length ≤ width k r s t := by
 have hq : (natBits (PellGateParameters.denominator k)).length ≤ 8*k+6 := by
  have h := PellRuntimeData.encode_pair_length k
  simp only [PellRuntimeData.encode,List.length_append] at h
  exact (Nat.le_add_left _ _).trans h
 have hp := PaidPellPrecision.output_length (PellGateParameters.denominator k) (PellGateParameters.positive_and_range k).1
 change (paramsWord k).length ≤ 2*PaidPellPrecision.width (natBits (PellGateParameters.denominator k)).length at hp
 simp only [paramsWord,List.length_append,PaidPellPrecision.width] at hp
 simp only [width,input,tailWord,prepared,List.length_append,paramsWord]
 omega

attribute [local simp] empty input tailWord paramsWord prepared

theorem source_exec {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) (H c Cpar : ℕ)
 (hParams : ∀ j, Runs M (natBits j) (paramsWord j) (paramTime H c Cpar j) (paramTime H c Cpar j))
 (k r s t : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial k r s t)
 ⟨none,default,finalState k r s t⟩ (budget H c Cpar k r s t) := by
 let W := width k r s t
 obtain ⟨hi,hp,ho⟩ := lengths k r s t
 have hq : (natBits (PellGateParameters.denominator k)).length ≤ 8*k+6 := by
  have h := PellRuntimeData.encode_pair_length k
  simp only [PellRuntimeData.encode,List.length_append] at h
  exact (Nat.le_add_left _ _).trans h
 have hp' := PaidPellPrecision.output_length (PellGateParameters.denominator k) (PellGateParameters.positive_and_range k).1
 change (paramsWord k).length ≤ 2*PaidPellPrecision.width (natBits (PellGateParameters.denominator k)).length at hp'
 have hpar : (paramsWord k).length ≤ 64*k+176 := by
  dsimp only [PaidPellPrecision.width] at hp'
  omega
 have hAll : (natBits k).length+(tailWord r s t).length+(paramsWord k).length ≤ W := by
  have hW : W = 100*(k+1)+((natBits k).length+(tailWord r s t).length)+200 := by
   simp only [W,width,input,List.length_append]
  rw [hW]
  omega
 let S0 : Store := {empty with raw := (input k r s t).reverse}
 let S1 := moved 0 S0
 let S2 := readUpdate {S1 with reader := tailWord r s t,value := []} false (natBits k).reverse
 let S3 := moved 1 S2
 let S4 : Store := {S3 with index := [],params := (paramsWord k).reverse}
 let S5 := moved 2 S4
 let S6 := readUpdate {S5 with reader := natBits (PellGridTable.tablePrecision k),value := []} true (natBits (PellGateParameters.denominator k)).reverse
 let S7 := moved 3 S6
 let S8 : Store := {S7 with buffer := (tape S7 (copySource 0)).reverse++S7.buffer}
 let S9 : Store := {S8 with buffer := (tape S8 (copySource 1)).reverse++S8.buffer}
 let S10 : Store := {S9 with buffer := (tape S9 (copySource 2)).reverse++S9.buffer}
 let S11 := moved 4 S10
 have hAll' := hAll
 simp only [paramsWord,tailWord,List.length_append] at hAll'
 have e0 := transfer_call M 0 S0 W (by rfl) (by simp +zetaDelta [tape,transferSource]; simp only [input,tailWord,List.length_append] at hi; omega)
 have e1 := read_call M false k (tailWord r s t) S1 W
  (by simp +zetaDelta [moved]) (by rfl) (by rfl)
  hi (by simp only [input,tailWord,List.length_append,natBits_length] at hi ⊢; omega)
 have e2 := transfer_call M 1 S2 W (by rfl)
  (by simp +zetaDelta [tape,moved,readUpdate,transferSource]; omega)
 have e3 := params_call M k H c Cpar hParams S3 (by simp +zetaDelta [moved,readUpdate]) (by rfl)
 have e4 := transfer_call M 2 S4 W (by rfl)
  (by simp +zetaDelta [tape,transferSource]; simp only [paramsWord,List.length_append] at hp; omega)
 have e5 := read_call M true (PellGateParameters.denominator k) (natBits (PellGridTable.tablePrecision k)) S5 W
  (by simp +zetaDelta [moved]) (by rfl) (by rfl)
  hp (by simp only [paramsWord,List.length_append,natBits_length] at hp ⊢; omega)
 have e6 := transfer_call M 3 S6 W (by rfl)
  (by simp +zetaDelta [tape,moved,readUpdate,transferSource]; omega)
 have e7 := copy_call M 0 S7 W
  (by simp +zetaDelta [tape,moved,readUpdate,copySource]; omega) (by simp +zetaDelta [moved,readUpdate])
 have e8 := copy_call M 1 S8 W
  (by simp +zetaDelta [tape,moved,readUpdate,copySource]; omega)
  (by simp +zetaDelta [tape,moved,readUpdate,copySource]; omega)
 have e9 := copy_call M 2 S9 W
  (by simp +zetaDelta [tape,moved,readUpdate,copySource]; omega)
  (by simp +zetaDelta [tape,moved,readUpdate,copySource]; omega)
 have e10 := transfer_call M 4 S10 W (by rfl)
  (by simp +zetaDelta [tape,moved,readUpdate,copySource,transferSource]; omega)
 have hfinal : S11 = finalStore k r s t := by
  simp +zetaDelta [moved,readUpdate,tape,copySource,finalStore,List.append_assoc]
 have hi0 : initial (q:=q) k r s t = ⟨some (.transfer 0 0),default,tape S0⟩ := by
  change (⟨some (.transfer 0 0),default,Function.update (fun _ => []) rawSlot (input k r s t).reverse⟩ : Config q)=_
  congr 1
  funext j
  cases j with
  | call j => cases j <;> simp +zetaDelta [tape,rawSlot]
  | _ => simp +zetaDelta [tape,rawSlot]
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,default,tape S11⟩
  ⟨none,default,tape S11⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee := ((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans ed
 rw [hfinal] at ee
 rw [hi0]
 apply ee.mono
 have hc : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits k).length (paramTime H c Cpar k) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (paramTime H c Cpar k) := by
  have hk : (natBits k).length ≤ W := by simp only [input,List.length_append] at hi; omega
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 change 20*(1+W)^2+600*(1+W)^2+20*(1+W)^2+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits k).length (paramTime H c Cpar k)+20*(1+W)^2+
  600*(1+W)^2+20*(1+W)^2+100*(1+W)^2+100*(1+W)^2+100*(1+W)^2+20*(1+W)^2+1 ≤
  1000000*(1+W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (paramTime H c Cpar k)+1
 omega

theorem output (k r s t : ℕ) : finalState k r s t outputSlot = (prepared k r s t).reverse := rfl
theorem initial_state {q : ℕ} (k r s t : ℕ) : (initial (q:=q) k r s t).stk =
 Function.update (fun _ => []) rawSlot (input k r s t).reverse := rfl

theorem rawBudget_bound (H c Cpar k r s t : ℕ) :
 PaidResidualCompiler.rawBudget (K:=Slot) (input k r s t) (prepared k r s t) (budget H c Cpar k r s t) ≤
 sizeBudget H c Cpar k r s t := by
 obtain ⟨hi,_,ho⟩ := lengths k r s t
 let W := width k r s t
 let S := budget H c Cpar k r s t
 have hi2 := Nat.pow_le_pow_left (Nat.add_le_add_left hi 1) 2
 have ho2 := Nat.pow_le_pow_left (Nat.add_le_add_left ho 1) 2
 have hclean : Fintype.card Slot*((input k r s t).length+S)^2+
     Fintype.card Slot*(3*((input k r s t).length+S)+3) ≤
     Fintype.card Slot*(W+S)^2+Fintype.card Slot*(3*(W+S)+3) := by
  gcongr
 unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget sizeBudget sourceSize
 dsimp only [W,S] at hclean
 nlinarith only [hi2,ho2,hclean]

/-- The sole original four-field word feeds the actual Pell parameter producer.
No denominator, precision, initialized tape or subroutine run is supplied. -/
theorem raw_input :
 ∃ (states H c Cpar coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),
 0<H ∧ 0<c ∧ 0<Cpar ∧ 0<coef ∧ ∀ k r s t : ℕ,
 Runs M (input k r s t) (prepared k r s t)
  (coef*sizeBudget H c Cpar k r s t) (coef*sizeBudget H c Cpar k r s t) := by
 obtain ⟨qP,H,c,Cpar,P,hH,hc,hCpar,hP⟩ := PaidPellGridParameters.raw_parameters
 obtain ⟨states,M,coef,hcoef,hM⟩ := PaidResidualCompiler.raw_residual_compiler (program P) rawSlot outputSlot
 refine ⟨states,H,c,Cpar,coef,M,hH,hc,hCpar,hcoef,?_⟩
 intro k r s t
 have he := source_exec P H c Cpar hP k r s t
 have hr := hM (input k r s t) (prepared k r s t) (budget H c Cpar k r s t) default
  (finalState k r s t) he (output k r s t)
 have hb := Nat.mul_le_mul_left coef (rawBudget_bound H c Cpar k r s t)
 exact runs_mono hr hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedMatrixInput
