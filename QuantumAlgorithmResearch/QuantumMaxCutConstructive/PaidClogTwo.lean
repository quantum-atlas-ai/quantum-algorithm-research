import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import Mathlib.Data.Nat.Log
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Compute ceil(log₂ N) from one actual canonical natural word, for N>0.
The predecessor is physically decremented, normalized and scanned for its
length. The residual compiler actually clears the original codec and markers. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogTwo

theorem clog_eq_bits_length (N : ℕ) (hN : 0<N) : Nat.clog 2 N=(N-1).bits.length := by
 rw [Nat.size_eq_bits_len]
 apply Nat.le_antisymm
 · apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).2
   have h := Nat.lt_size_self (N-1)
   omega
 · apply Nat.size_le.2
   have h : N ≤ 2^(Nat.clog 2 N) := (Nat.clog_le_iff_le_pow (by decide : 1<2)).1 le_rfl
   omega

inductive Slot where
 | raw | reader | payload | value | temp | normalized | lengthValue | markers | junk | output
 deriving DecidableEq,Fintype
inductive Label where
 | start (l : Fin 1) | read (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | decrement (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Label)
 | transfer (l : Fin 1) | normalize (l : Fin 1) | length (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.Label)
 | emit (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w,v.2)
def getCounter (v : Local) := v.2.1
def putCounter (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
 | .reader => .reader | .markers => .markers | .payload => .payload
 | .value => .value | .temporary => .temp | .output => .junk
def counterCode : Fin 2 → Slot | 0 => .value | _ => .temp
def transferCode : Fin 2 → Slot | 0 => .value | _ => .normalized
def lengthCode : Fin 4 → Slot | 0 => .lengthValue | 1 => .temp | 2 => .markers | _ => .normalized
def emitCode : Fin 3 → Slot | 0 => .lengthValue | 1 => .temp | _ => .output
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
 | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode Label.read (.decrement .borrow) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .decrement l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt counterCode Label.decrement (.transfer 0) getCounter putCounter (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.program l)
 | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.normalize 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .normalize l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .normalized) Label.normalize (.length .count) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.program l)
 | .length l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt lengthCode Label.length (.emit .count) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.program l)
 | .emit l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt emitCode Label.emit .done getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
 | .done => .load (fun _ => default) .halt
def state (raw reader value normalized lengthValue markers junk output : Bits) : Slot → Bits
 | .raw => raw | .reader => reader | .value => value | .normalized => normalized
 | .lengthValue => lengthValue | .markers => markers | .junk => junk | .output => output | _ => []
def initial (N : ℕ) : Config := TM2.init rawSlot (natBits N).reverse
def finalState (N : ℕ) : Slot → Bits :=
 state [] [] [] [] (Nat.clog 2 N).bits (List.replicate (Nat.clog 2 N) true)
  (natBits N).reverse (natBits (Nat.clog 2 N)).reverse
def budget (N : ℕ) : ℕ := 10000*(1+(natBits N).length)^3
def readLast (N : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField N.bits none),none)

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
private theorem readCode_inj : Function.Injective readCode := by
 intro a b h; cases a <;> cases b <;> simp_all [readCode]
private theorem counterCode_inj : Function.Injective counterCode := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [counterCode]
private theorem transferCode_inj : Function.Injective transferCode := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [transferCode]
private theorem lengthCode_inj : Function.Injective lengthCode := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [lengthCode]
private theorem emitCode_inj : Function.Injective emitCode := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [emitCode]

theorem start_call (N : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial N)
 ⟨some (.read (.read .unary)),default,state [] (natBits N) [] [] [] [] [] []⟩
 (20*(1+(natBits N).length)^2) := by
 have hi : initial N=⟨some (.start 0),default,state (natBits N).reverse [] [] [] [] [] [] []⟩ := by
  unfold initial TM2.init; congr 1; funext k; cases k <;> simp [state,rawSlot]
 rw [hi]
 have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run (natBits N).reverse [] (getIO default)
 have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock (natBits N).reverse [] (getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 refine lift startCode startCode_inj Label.start (.read (.read .unary)) getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
  default _ _ _ _ _ _ _ ⟨(natBits N).length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

theorem read_call (N : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.read (.read .unary)),default,state [] (natBits N) [] [] [] [] [] []⟩
 ⟨some (.decrement .borrow),putRead default (readLast N),state [] [] N.bits [] [] [] (natBits N).reverse []⟩
 (500*(1+(natBits N).length)^2) := by
 obtain ⟨ticks,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete N [] [] (getRead default)
 simp only [List.append_nil,List.length_nil] at hr hc
 refine lift readCode readCode_inj Label.read (.decrement .borrow) getRead putRead
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl)
  default _ _ _ _ _ _ _ ⟨ticks,hr,hc⟩ ?_ ?_ ?_
 · intro k; cases k <;> rfl
 · intro k; cases k <;> rfl
 · intro j hj; cases j <;> first | rfl | exact (hj .reader rfl).elim | exact (hj .value rfl).elim | exact (hj .output rfl).elim

theorem decrement_call (bits junk : Bits) (v : Local) (hp : 0<binaryValue bits) :
 ∃ out : Bits, out.length=bits.length ∧ binaryValue out+1=binaryValue bits ∧
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.decrement .borrow),v,state [] [] bits [] [] [] junk []⟩
 ⟨some (.transfer 0),putCounter v (true,none),state [] [] out [] [] [] junk []⟩
 (10*(1+bits.length)^2) := by
 obtain ⟨ticks,out,_,hl,hval,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.decrement_positive bits (getCounter v) hp
 refine ⟨out,hl,hval,?_⟩
 refine lift counterCode counterCode_inj Label.decrement (.transfer 0) getCounter putCounter
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.program (fun _ => rfl)
  v _ _ _ _ _ _ _ ⟨ticks,hr,hc⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim

theorem transfer_call (bits junk : Bits) (v : Local) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer 0),v,state [] [] bits [] [] [] junk []⟩
 ⟨some (.normalize 0),putIO v none,state [] [] [] bits.reverse [] [] junk []⟩
 (20*(1+bits.length)^2) := by
 have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits [] (getIO v)
 have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits [] (getIO v)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 refine lift transferCode transferCode_inj Label.transfer (.normalize 0) getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
  v _ _ _ _ _ _ _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

theorem normalize_call (bits junk : Bits) (v : Local) : ∃ last,
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.normalize 0),v,state [] [] [] bits [] [] junk []⟩
 ⟨some (.length .count),putIO v last,state [] [] [] (binaryValue bits.reverse).bits.reverse [] [] junk []⟩
 (20*(1+bits.length)^2) := by
 obtain ⟨ticks,last,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.complete bits (getIO v)
 refine ⟨last,?_⟩
 refine lift (fun _ : Fin 1 => .normalized) (fun _ _ _ => Subsingleton.elim _ _)
  Label.normalize (.length .count) getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.program (fun _ => rfl)
  v _ _ _ _ _ _ _ ⟨ticks,hr,hc⟩ ?_ ?_ ?_
 · intro k; fin_cases k; rfl
 · intro k; fin_cases k; rfl
 · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim

theorem length_call (bits junk : Bits) (v : Local) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.length .count),v,state [] [] [] bits [] [] junk []⟩
 ⟨some (.emit .count),putIO v none,state [] [] [] [] bits.length.bits (List.replicate bits.length true) junk []⟩
 (100*(bits.length+1)*(1+2*bits.length)^2) := by
 obtain ⟨ticks,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.complete 0 bits [] (getIO v)
 simp only [Nat.zero_add,List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 refine lift lengthCode lengthCode_inj Label.length (.emit .count) getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.program (fun _ => rfl)
  v _ _ _ _ _ _ _ ⟨ticks,hr,hc⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 2 rfl).elim | exact (hj 3 rfl).elim

theorem emit_call (m : ℕ) (junk : Bits) (v : Local) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
 ⟨some (.emit .count),v,state [] [] [] [] m.bits (List.replicate m true) junk []⟩
 ⟨some .done,putIO v none,state [] [] [] [] m.bits (List.replicate m true) junk (natBits m).reverse⟩
 (100*(1+m.bits.length)^2) := by
 obtain ⟨hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.complete m [] (getIO v)
 simp only [List.append_nil,List.length_nil] at hr hc
 refine lift emitCode emitCode_inj Label.emit .done getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl)
  v _ _ _ _ _ _ _ ⟨4*m.bits.length+5,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 2 rfl).elim


theorem predecessor_width (N : ℕ) : (N-1).bits.length ≤ N.bits.length := by
 rw [Nat.size_eq_bits_len,Nat.size_eq_bits_len]
 exact Nat.size_le_size (Nat.sub_le N 1)

theorem source_exec (N : ℕ) (hN : 0<N) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial N) ⟨none,default,finalState N⟩ (budget N) := by
 let m := (N-1).bits.length
 let v1 := putRead default (readLast N)
 let v2 := putCounter v1 (true,none)
 let v3 := putIO v2 none
 have e0 := start_call N
 have e1 := read_call N
 obtain ⟨word,hl,hv,e2⟩ := decrement_call N.bits (natBits N).reverse v1 (by simpa only [binaryValue_bits] using hN)
 have hw : binaryValue word=N-1 := by rw [binaryValue_bits] at hv; omega
 have e3 := transfer_call word (natBits N).reverse v2
 obtain ⟨last,e4⟩ := normalize_call word.reverse (natBits N).reverse v3
 simp only [List.reverse_reverse,hw,List.length_reverse,hl] at e4
 let v4 := putIO v3 last
 let v5 := putIO v4 none
 let v6 := putIO v5 none
 have e5 := length_call (N-1).bits.reverse (natBits N).reverse v4
 simp only [List.length_reverse] at e5
 have e6 := emit_call m (natBits N).reverse v5
 have hf : state [] [] [] [] m.bits (List.replicate m true) (natBits N).reverse (natBits m).reverse=finalState N := by
  unfold finalState
  rw [clog_eq_bits_length N hN]
 have e7 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some .done,v6,state [] [] [] [] m.bits (List.replicate m true) (natBits N).reverse (natBits m).reverse⟩
  ⟨none,default,state [] [] [] [] m.bits (List.replicate m true) (natBits N).reverse (natBits m).reverse⟩ 1 :=
  ⟨1,rfl,le_rfl⟩
 have ee := ((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7
 rw [hf] at ee
 apply ee.mono
 let u := 1+(natBits N).length
 have hu : 1≤u := by dsimp [u]; omega
 have hk : N.bits.length≤(natBits N).length := by rw [natBits_length]; omega
 have hm : m≤(natBits N).length := (predecessor_width N).trans hk
 have hmb : m.bits.length≤(natBits N).length := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le m).trans hm
 have hks := Nat.pow_le_pow_left (Nat.add_le_add_left hk 1) 2
 have hms := Nat.pow_le_pow_left (Nat.add_le_add_left hmb 1) 2
 have hlength : 100*(m+1)*(1+2*m)^2≤400*u^3 := by
  calc
   _ ≤ 100*u*(2*u)^2 := Nat.mul_le_mul
    (Nat.mul_le_mul_left 100 (by dsimp [u]; omega))
    (Nat.pow_le_pow_left (by dsimp [u]; omega) 2)
   _ = _ := by ring
 have h23 : u^2≤u^3 := Nat.pow_le_pow_right hu (by decide : 2≤3)
 have h1 : 1≤u^3 := Nat.one_le_pow 3 u hu
 simp only [hl] at *
 change 20*u^2+500*u^2+10*(1+N.bits.length)^2+
  20*(1+N.bits.length)^2+20*(1+N.bits.length)^2+
  100*(m+1)*(1+2*m)^2+100*(1+m.bits.length)^2+1≤10000*u^3
 change (1+N.bits.length)^2≤u^2 at hks
 change (1+m.bits.length)^2≤u^2 at hms
 nlinarith only [hks,hms,hlength,h23,h1]

theorem output (N : ℕ) : finalState N outputSlot=(natBits (Nat.clog 2 N)).reverse := rfl

theorem initial_state (N : ℕ) : (initial N).stk =
 Function.update (fun _ => []) rawSlot (natBits N).reverse := rfl
theorem budget_bound (N : ℕ) : budget N≤10000*(1+(natBits N).length)^3 := le_rfl

theorem output_length (N : ℕ) (hN : 0<N) :
 (natBits (Nat.clog 2 N)).length ≤ (natBits N).length := by
 rw [clog_eq_bits_length N hN]
 have h := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (N-1).bits.length).trans (predecessor_width N)
 simp only [natBits_length]
 omega

def rawCoefficient : ℕ := 1+10000+41+
 Fintype.card Slot*((10000+1)^2+3*(10000+1)+3)+2

private theorem raw_budget_bound (N : ℕ) (hN : 0<N) :
 PaidResidualCompiler.rawBudget (K:=Slot) (natBits N) (natBits (Nat.clog 2 N)) (budget N) ≤
 rawCoefficient*(1+(natBits N).length)^6 := by
 let u := 1+(natBits N).length
 have hu : 1≤u := by dsimp [u]; omega
 have h13 : u≤u^3 := by simpa using (Nat.pow_le_pow_right hu (by decide : 1≤3))
 have h26 : u^2≤u^6 := Nat.pow_le_pow_right hu (by decide : 2≤6)
 have h36 : u^3≤u^6 := Nat.pow_le_pow_right hu (by decide : 3≤6)
 have h16 : 1≤u^6 := Nat.one_le_pow 6 u hu
 have hw : (natBits N).length+budget N≤(10000+1)*u^3 := by
  unfold budget; dsimp [u] at *; nlinarith only [h13]
 have hws := Nat.mul_le_mul hw hw
 have hws' : ((natBits N).length+budget N)^2≤(10000+1)^2*u^6 := by nlinarith only [hws]
 have hw' : (natBits N).length+budget N≤(10000+1)*u^6 :=
  hw.trans (Nat.mul_le_mul_left _ h36)
 have ho := Nat.pow_le_pow_left (Nat.add_le_add_left (output_length N hN) 1) 2
 have ho' : (1+(natBits (Nat.clog 2 N)).length)^2≤u^6 := ho.trans h26
 have hb : budget N≤10000*u^6 := Nat.mul_le_mul_left _ h36
 have hc : ((natBits N).length+budget N)^2+3*((natBits N).length+budget N)+3≤
  ((10000+1)^2+3*(10000+1)+3)*u^6 := by nlinarith only [hws',hw',h16]
 have hcm := Nat.mul_le_mul_left (Fintype.card Slot) hc
 unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget rawCoefficient
 change u^2+(budget N+40*(1+(natBits (Nat.clog 2 N)).length)^2+
  Fintype.card Slot*(((natBits N).length+budget N)^2+3*((natBits N).length+budget N)+3)+2)+
  (1+(natBits (Nat.clog 2 N)).length)^2≤
  (1+10000+41+Fintype.card Slot*((10000+1)^2+3*(10000+1)+3)+2)*u^6
 nlinarith only [h26,hb,ho',hcm,h16]

/-- One fixed machine, with no supplied predecessor, bit length or execution. -/
theorem raw_clog :
 ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q+1))), 0<c ∧
 ∀ N : ℕ,0<N → Runs M (natBits N) (natBits (Nat.clog 2 N))
 (c*(1+(natBits N).length)^6) (c*(1+(natBits N).length)^6) := by
 obtain ⟨q,M,C,hC,hM⟩ := PaidResidualCompiler.raw_residual_compiler program rawSlot outputSlot
 refine ⟨q,C*rawCoefficient,M,Nat.mul_pos hC (by unfold rawCoefficient; omega),?_⟩
 intro N hN
 have hr := hM (natBits N) (natBits (Nat.clog 2 N)) (budget N) default (finalState N)
  (source_exec N hN) (output N)
 have hb := Nat.mul_le_mul_left C (raw_budget_bound N hN)
 have he : C*(rawCoefficient*(1+(natBits N).length)^6)=
  C*rawCoefficient*(1+(natBits N).length)^6 := by ring
 exact runs_mono hr (hb.trans_eq he) (hb.trans_eq he)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogTwo
