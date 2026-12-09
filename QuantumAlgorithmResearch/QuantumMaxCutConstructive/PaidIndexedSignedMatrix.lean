import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedCandidateMatrix
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSignedMatrix
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual unsigned production followed by runtime global-sign selection.
The leading sign is physically popped and saved in finite control through the
unsigned call, then pushed onto that call's real output before the signed call.
Both calls and every bridge are charged; the final state has only output. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedSignedMatrix
inductive Slot where
 | raw | reader | buffer | unsigned (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | signed (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 deriving DecidableEq,Fintype
inductive Label (qU qS : ℕ) where
 | transfer (i : Fin 4) (l : Fin 1) | inspect | seed
 | unsigned (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qU) | signed (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qS) | done
 deriving DecidableEq,Fintype
instance (qU qS : ℕ) : Inhabited (Label qU qS) := ⟨.transfer 0 0⟩
abbrev Local := Bool × Symbol × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (qU qS : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qU qS) Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .signed .output
def getIO (v : Local) := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,w,v.2.2)
def getCall (v : Local) := v.2.2
def putCall (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w)
def transferSource : Fin 4→Slot | 0=>.raw | 1=>.reader | 2=>.unsigned .output | _=>.buffer
def transferTarget : Fin 4→Slot | 0=>.reader | 1=>.unsigned .raw | 2=>.buffer | _=>.signed .raw
def transferCode (i : Fin 4) : Fin 2→Slot | 0=>transferSource i | _=>transferTarget i
def afterTransfer {qU qS : ℕ} : Fin 4→Label qU qS
 | 0=>.inspect | 1=>.unsigned default | 2=>.seed | _=>.signed default

def program {qU qS : ℕ} (U : TM0.Machine Symbol (Fin (qU+1))) (S : TM0.Machine Symbol (Fin (qS+1))) :
 Label qU qS→TM2.Stmt (fun _ : Slot=>Bool) (Label qU qS) Local
 | .transfer i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (transferCode i) (Label.transfer i) (afterTransfer i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .inspect=>.pop .reader putIO (.load (fun v=>((getIO v).getD false,none,default)) (.goto (fun _=>.transfer 1 0)))
 | .unsigned l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.unsigned Label.unsigned (.transfer 2 0) getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program U l)
 | .seed=>.push .buffer (fun v=>v.1) (.goto (fun _=>.transfer 3 0))
 | .signed l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.signed Label.signed .done getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program S l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 raw : Bits
 reader : Bits
 unsignedRaw : Bits
 unsignedOut : Bits
 buffer : Bits
 signedRaw : Bits
 signedOut : Bits
def empty : Store := ⟨[],[],[],[],[],[],[]⟩
def state (X : Store) : Slot→Bits
 | .raw=>X.raw | .reader=>X.reader | .buffer=>X.buffer
 | .unsigned .raw=>X.unsignedRaw | .unsigned .output=>X.unsignedOut
 | .signed .raw=>X.signedRaw | .signed .output=>X.signedOut | _=>[]
def moved (i : Fin 4) (X : Store) : Store := match i with
 | 0=>{X with raw:=[],reader:=X.raw.reverse}
 | 1=>{X with reader:=[],unsignedRaw:=X.reader.reverse}
 | 2=>{X with unsignedOut:=[],buffer:=X.unsignedOut.reverse}
 | _=>{X with buffer:=[],signedRaw:=X.buffer.reverse}
def input (b : Bool) (k r s t : ℕ) : Bits := [b]++PaidIndexedMatrixInput.input k r s t
def matrix (k : ℕ) (i : PellRationalSelection.Triple k) := RedundantGridTable.certifiedTable k i
def target (b : Bool) (k : ℕ) (i : PellRationalSelection.Triple k) : Bits :=
 MatrixCodec.encode (RedundantPellSelection.signed b (matrix k i))
def initial {qU qS : ℕ} (b : Bool) (k r s t : ℕ) : Config qU qS := TM2.init rawSlot (input b k r s t).reverse
def finalState (b : Bool) (k : ℕ) (i : PellRationalSelection.Triple k) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (target b k i).reverse
def width (q : ℕ) := 8*q+5+64*RedundantGridTable.gridPolynomial q+97
def unsignedTime (HP c Cpar D K HM J G C CM q : ℕ) :=
 CM*PaidIndexedCandidateMatrix.qBudget HP c Cpar D K HM J G C q
def sourceSize (HP c Cpar D K HM J G C CM CS q : ℕ) :=
 let W:=width q
 1000*(1+W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (unsignedTime HP c Cpar D K HM J G C CM q)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (CS*(1+W)^2)+1
def sizeBudget (HP c Cpar D K HM J G C CM CS q : ℕ) :=
 2*(1+width q)^2+sourceSize HP c Cpar D K HM J G C CM CS q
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

private theorem lift {qU qS : ℕ} {K Λ σ : Type} [DecidableEq K]
    (U : TM0.Machine Symbol (Fin (qU+1))) (V : TM0.Machine Symbol (Fin (qS+1)))
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label qU qS) (ret : Label qU qS)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program U V (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U V) ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ allowance := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M (program U V) hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc



private theorem transferCode_inj (i : Fin 4) : Function.Injective (transferCode i) := by
 intro a b h; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [transferCode,transferSource,transferTarget]

section Execution
variable {qU qS : ℕ} (U : TM0.Machine Symbol (Fin (qU+1))) (S : TM0.Machine Symbol (Fin (qS+1)))

theorem transfer_call (i : Fin 4) (X : Store) (b : Bool) (W : ℕ)
 (ht : state X (transferTarget i)=[]) (hl : (state X (transferSource i)).length≤W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U S) ⟨some (.transfer i 0),(b,none,default),state X⟩
 ⟨some (afterTransfer i),(b,none,default),state (moved i X)⟩ (20*(1+W)^2) := by
 let bits:=state X (transferSource i)
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits [] (getIO (b,none,default))
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits [] (getIO (b,none,default))
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 have e:=lift U S (transferCode i) (transferCode_inj i) (Label.transfer i) (afterTransfer i) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  (b,none,default) (state X) (state (moved i X)) _ _ _ _ (20*(1+bits.length)^2)
  ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩
  (by intro k; fin_cases k <;> simp [transferCode,bits,ht])
  (by intro k; fin_cases i <;> fin_cases k <;> rfl)
  (by intro j hj; fin_cases i <;> cases j with
   | unsigned k=>cases k <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim
   | signed k=>cases k <;> first | rfl | exact (hj 1 rfl).elim
   | _=>first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim)
 exact e.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2))

theorem inspect_call (b : Bool) (word : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U S) ⟨some .inspect,default,state {empty with reader:=b::word}⟩
 ⟨some (.transfer 1 0),(b,none,default),state {empty with reader:=word}⟩ (20*(1+(b::word).length)^2) := by
 refine ⟨1,?_,?_⟩
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
   simp only [TM2.step,program,TM2.stepAux,state,empty,putIO,getIO]
   congr 2
   funext j
   cases j with
   | unsigned k=>cases k <;> rfl
   | signed k=>cases k <;> rfl
   | _=>rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,empty,putIO,getIO]
   nlinarith only [Nat.zero_le word.length,Nat.zero_le (word.length^2)]

theorem seed_call (b : Bool) (word : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U S) ⟨some .seed,(b,none,default),state {empty with buffer:=word}⟩
 ⟨some (.transfer 3 0),(b,none,default),state {empty with buffer:=b::word}⟩ (20*(1+word.length)^2) := by
 refine ⟨1,?_,?_⟩
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
   simp only [TM2.step,program,TM2.stepAux,state,empty]
   congr 2
   funext j
   cases j with
   | unsigned k=>cases k <;> rfl
   | signed k=>cases k <;> rfl
   | _=>rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,empty]
   nlinarith only [Nat.zero_le word.length,Nat.zero_le (word.length^2)]

theorem unsigned_call (b : Bool) (a z : Bits) (time : ℕ) (h : Runs U a z time time) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U S) ⟨some (.unsigned default),(b,none,default),state {empty with unsignedRaw:=a.reverse}⟩
 ⟨some (.transfer 2 0),(b,none,default),state {empty with unsignedOut:=z.reverse}⟩
 (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget a.length time) := by
 refine lift U S Slot.unsigned (fun _ _ h=>Slot.unsigned.inj h) Label.unsigned (.transfer 2 0) getCall putCall
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program U) (fun _=>rfl)
  (b,none,default) _ _ _ _ _ _ _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec U a z time time h) ?_ ?_ ?_
 · intro k; cases k <;> simp [state,empty]
 · intro k; cases k <;> simp [state,empty]
 · intro j hj; cases j with
   | unsigned k=>exact (hj k rfl).elim
   | signed k=>cases k <;> rfl
   | _=>rfl

theorem signed_call (b : Bool) (a z : Bits) (time : ℕ) (h : Runs S a z time time) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U S) ⟨some (.signed default),(b,none,default),state {empty with signedRaw:=a.reverse}⟩
 ⟨some .done,(b,none,default),state {empty with signedOut:=z.reverse}⟩
 (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget a.length time) := by
 refine lift U S Slot.signed (fun _ _ h=>Slot.signed.inj h) Label.signed .done getCall putCall
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program S) (fun _=>rfl)
  (b,none,default) _ _ _ _ _ _ _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec S a z time time h) ?_ ?_ ?_
 · intro k; cases k <;> simp [state,empty]
 · intro k; cases k <;> simp [state,empty]
 · intro j hj; cases j with
   | signed k=>exact (hj k rfl).elim
   | unsigned k=>cases k <;> rfl
   | _=>rfl
end Execution

structure Constants where
 HP : ℕ
 c : ℕ
 Cpar : ℕ
 D : ℕ
 K : ℕ
 HM : ℕ
 J : ℕ
 G : ℕ
 C : ℕ
 CM : ℕ
 CS : ℕ

def qBudget (P : Constants) (q : ℕ) : ℕ :=
 sizeBudget P.HP P.c P.Cpar P.D P.K P.HM P.J P.G P.C P.CM P.CS q

theorem source_exec {qU qS : ℕ} (U : TM0.Machine Symbol (Fin (qU+1))) (S : TM0.Machine Symbol (Fin (qS+1)))
 (b : Bool) (a z out : Bits) (tu ts W : ℕ)
 (ha : (b::a).length≤W) (hz : (b::z).length≤W)
 (hU : Runs U a z tu tu) (hS : Runs S (b::z) out ts ts) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U S) (TM2.init rawSlot (b::a).reverse)
 ⟨none,default,Function.update (fun _=>[]) outputSlot out.reverse⟩
 (1000*(1+W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W tu+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W ts+1) := by
 let X0 : Store := {empty with raw:=(b::a).reverse}
 let X1 := moved 0 X0
 let X2 : Store := {empty with reader:=a}
 let X3 := moved 1 X2
 let X4 : Store := {empty with unsignedOut:=z.reverse}
 let X5 := moved 2 X4
 let X6 : Store := {empty with buffer:=b::z}
 let X7 := moved 3 X6
 let X8 : Store := {empty with signedOut:=out.reverse}
 have e0 := transfer_call U S 0 X0 false W (by rfl)
  (by simpa only [X0,state,transferSource,List.length_reverse] using ha)
 simp only [moved,X0,List.reverse_reverse] at e0
 have e1 := (inspect_call U S b a).mono
  (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left ha 1) 2))
 have e2 := transfer_call U S 1 X2 b W (by rfl)
  (by simp only [X2,state,transferSource,List.length_cons] at ha ⊢; omega)
 have e3 := unsigned_call U S b a z tu hU
 have e4 := transfer_call U S 2 X4 b W (by rfl)
  (by simp only [X4,state,transferSource,List.length_reverse,List.length_cons] at hz ⊢; omega)
 simp only [moved,X4,List.reverse_reverse] at e4
 have e5 := (seed_call U S b z).mono
  (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (show 1+z.length≤1+W by simp only [List.length_cons] at hz; omega) 2))
 have e6 := transfer_call U S 3 X6 b W (by rfl)
  (by simpa only [X6,state,transferSource] using hz)
 have e7 := signed_call U S b (b::z) out ts hS
 have hf : state X8=Function.update (fun _=>[]) outputSlot out.reverse := by
  funext j
  cases j with
  | unsigned k=>cases k <;> simp [X8,state,empty,outputSlot]
  | signed k=>cases k <;> simp [X8,state,empty,outputSlot]
  | _=>simp [X8,state,empty,outputSlot]
 have hi : (TM2.init rawSlot (b::a).reverse : Config qU qS)=
  ⟨some (.transfer 0 0),default,state X0⟩ := by
  change (⟨some (.transfer 0 0),default,Function.update (fun _=>[]) rawSlot (b::a).reverse⟩ : Config qU qS)=_
  congr 1
  funext j
  cases j with
  | unsigned k=>cases k <;> simp [X0,state,empty,rawSlot]
  | signed k=>cases k <;> simp [X0,state,empty,rawSlot]
  | _=>simp [X0,state,empty,rawSlot]
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program U S) ⟨some .done,(b,none,default),state X8⟩
  ⟨none,default,state X8⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee := (((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans ed
 rw [hf] at ee
 rw [hi]
 apply ee.mono
 have htu : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget a.length tu ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W tu := by
  have hh : a.length≤W := by simp only [List.length_cons] at ha; omega
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 have hts : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (b::z).length ts ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W ts := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 omega

theorem codec_lengths (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) :
 (input b k i.1 i.2.1 i.2.2).length≤width (PellGateParameters.denominator k) ∧
 (b::MatrixCodec.encode (matrix k i)).length≤width (PellGateParameters.denominator k) ∧
 (target b k i).length≤width (PellGateParameters.denominator k) := by
 let q := PellGateParameters.denominator k
 have hk : k≤q := (Nat.le_succ k).trans (PellGateParameters.denominator_ge_index k)
 have hr := i.1.isLt.le
 have hs := i.2.1.isLt.le
 have ht := i.2.2.isLt.le
 have nat_length (n : ℕ) : (natBits n).length≤2*n+1 := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
  rw [natBits_length]
  omega
 have hkl:=nat_length k
 have hrl:=nat_length i.1
 have hsl:=nat_length i.2.1
 have htl:=nat_length i.2.2
 have hm : (MatrixCodec.encode (matrix k i)).length≤64*RedundantGridTable.gridPolynomial q+96 :=
  MatrixCodec.encode_length (fun u v=>RedundantGridTable.certified_bound k i u v)
 have ho := PaidSignedMatrix.signed_length b (matrix k i)
 have hi : (input b k i.1 i.2.1 i.2.2).length≤8*q+5 := by
  simp only [input,PaidIndexedMatrixInput.input,PaidIndexedMatrixInput.tailWord,List.length_append,List.length_singleton]
  omega
 have hz : (b::MatrixCodec.encode (matrix k i)).length≤64*RedundantGridTable.gridPolynomial q+97 := by
  simp only [List.length_cons]
  omega
 have ho' : (target b k i).length≤64*RedundantGridTable.gridPolynomial q+96 := by
  unfold target
  rw [ho]
  exact hm
 change _≤width q ∧ _≤width q ∧ _≤width q
 unfold width
 exact ⟨by omega,by omega,by omega⟩

private theorem signed_bounded {qS : ℕ} (S : TM0.Machine Symbol (Fin (qS+1))) (CS : ℕ)
 (hS : ∀ (b : Bool) (A : MatrixCodec.Matrix), Runs S ([b]++MatrixCodec.encode A)
  (MatrixCodec.encode (RedundantPellSelection.signed b A))
  (CS*(1+([b]++MatrixCodec.encode A).length)^2) (CS*(1+([b]++MatrixCodec.encode A).length)^2))
 (b : Bool) (A : MatrixCodec.Matrix) (W : ℕ) (hz : (b::MatrixCodec.encode A).length≤W) :
 Runs S (b::MatrixCodec.encode A) (MatrixCodec.encode (RedundantPellSelection.signed b A))
  (CS*(1+W)^2) (CS*(1+W)^2) := by
 have hfee : CS*(1+([b]++MatrixCodec.encode A).length)^2≤CS*(1+W)^2 := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add_left hz 1
 exact runs_mono (hS b A) hfee hfee

/-- A fixed machine produces both global-sign branches from the actual index
and three coordinates; no unsigned matrix or subroutine execution is supplied. -/
theorem raw_signed_matrix :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),
 0<coef ∧ ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool),
 Runs M (input b k i.1 i.2.1 i.2.2) (target b k i)
  (coef*qBudget P (PellGateParameters.denominator k))
  (coef*qBudget P (PellGateParameters.denominator k)) := by
 obtain ⟨qU,HP,c,Cpar,D,K,HM,J,G,C,CM,U,hHP,hc,hCpar,hD,hK,hHM,hJ,hG,hC,hCM,hU⟩ :=
  PaidIndexedCandidateMatrix.raw_certified_matrix
 obtain ⟨qS,CS,S,hCS,hS⟩ := PaidSignedMatrix.raw_signed
 obtain ⟨states,M,coef,hcoef,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (program U S) rawSlot outputSlot
 let P : Constants := ⟨HP,c,Cpar,D,K,HM,J,G,C,CM,CS⟩
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro k i b
 let q:=PellGateParameters.denominator k
 let W:=width q
 let tu:=unsignedTime HP c Cpar D K HM J G C CM q
 let ts:=CS*(1+W)^2
 obtain ⟨ha,hz,ho⟩:=codec_lengths k i b
 have hu : Runs U (PaidIndexedMatrixInput.input k i.1 i.2.1 i.2.2)
  (MatrixCodec.encode (matrix k i)) tu tu := by
  simpa only [tu,unsignedTime,matrix,MatrixCodec.encode,List.append_assoc] using hU k i
 have hs := signed_bounded S CS hS b (matrix k i) W hz
 have hh := source_exec U S b (PaidIndexedMatrixInput.input k i.1 i.2.1 i.2.2)
  (MatrixCodec.encode (matrix k i)) (target b k i) tu ts W ha hz hu hs
 obtain ⟨ticks,hr,hcost⟩ := hh
 have he := hM (input b k i.1 i.2.1 i.2.2) (target b k i) ticks default hr
 have hi2:=Nat.pow_le_pow_left (Nat.add_le_add_left ha 1) 2
 have ho2:=Nat.pow_le_pow_left (Nat.add_le_add_left ho 1) 2
 change (1+(input b k i.1 i.2.1 i.2.2).length)^2≤(1+W)^2 at hi2
 change (1+(target b k i).length)^2≤(1+W)^2 at ho2
 have hb : (1+(input b k i.1 i.2.1 i.2.2).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program U S) ticks (TM2.init rawSlot (input b k i.1 i.2.1 i.2.2).reverse)+
  (1+(target b k i).length)^2≤qBudget P q := by
  change _≤2*(1+W)^2+(1000*(1+W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W tu+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W ts+1)
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program U S) ticks (TM2.init rawSlot (input b k i.1 i.2.1 i.2.2).reverse)≤
   1000*(1+W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W tu+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W ts+1 at hcost
  omega
 exact runs_mono he (Nat.mul_le_mul_left coef hb) (Nat.mul_le_mul_left coef hb)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedSignedMatrix
