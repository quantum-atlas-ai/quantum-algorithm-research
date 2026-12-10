import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual parsing of three original canonical natural fields into three
separate reversed banks. Every retained binary value is physically drained;
all other stacks and the local state are empty/default at the end. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalTripleInput
inductive Slot where
 | raw | reader | markers | payload | value | temporary | field (i : Fin 3)
 deriving DecidableEq, Fintype
inductive Label where
 | start (l : Fin 1) | read (i : Fin 3) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
 | drain (i : Fin 3) (l : Fin 1) | done
 deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev fieldSlot (i : Fin 3) : Slot := .field i
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode (i : Fin 3) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
 | .reader => .reader | .markers => .markers | .payload => .payload
 | .value => .value | .temporary => .temporary | .output => .field i
def afterDrain (i : Fin 3) : Label :=
 if h : i.val+1<3 then .read ⟨i.val+1,h⟩ (.read .unary) else .done
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
 | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read 0 (.read .unary))
     getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode i) (Label.read i) (.drain i 0)
     getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => Slot.value) (Label.drain i) (afterDrain i)
     getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .done => .load (fun _ => default) .halt

def state (raw reader value : Bits) (fields : Fin 3 → Bits) : Slot → Bits
 | .raw => raw | .reader => reader | .value => value | .field i => fields i | _ => []
def words (a b c : ℕ) : Fin 3 → Bits | 0 => natBits a | 1 => natBits b | _ => natBits c
def input (a b c : ℕ) := natBits a ++ (natBits b ++ natBits c)
def initial (a b c : ℕ) : Config := TM2.init rawSlot (input a b c).reverse
def finalState (a b c : ℕ) : Slot → Bits := state [] [] [] (fun i => (words a b c i).reverse)
def drainBudget (n : ℕ) := n.bits.length^2+3*n.bits.length+3
def budget (a b c : ℕ) := 1520*(1+(input a b c).length)^2+
 drainBudget a+drainBudget b+drainBudget c+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj; rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm
private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local) (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get v, a⟩ ⟨none, last, b⟩ B)
    (hS : ∀ k, S (code k) = a k) (hT : ∀ k, T (code k) = b k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  have hf := frame_eq code hinj S T b hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc


private theorem startCode_inj : Function.Injective startCode := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [startCode]
private theorem readCode_inj (i : Fin 3) : Function.Injective (readCode i) := by
 intro a b h; cases a <;> cases b <;> simp_all [readCode]
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)

theorem start_call (bits : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
 ⟨some (.read 0 (.read .unary)),default,state [] bits [] (fun _ => [])⟩
 (20*(1+bits.length)^2) := by
 have hi : (TM2.init rawSlot bits.reverse : Config)=
  ⟨some (.start 0),default,state bits.reverse [] [] (fun _ => [])⟩ := by
  unfold TM2.init
  congr 1
  funext k; cases k <;> simp [state,rawSlot]
 rw [hi]
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 refine lift startCode startCode_inj Label.start (.read 0 (.read .unary)) getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
  default _ _ _ _ _ _ _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim

theorem read_call (i : Fin 3) (n : ℕ) (tail : Bits) (fields : Fin 3 → Bits)
 (he:fields i=[]) (v : Local) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
 ⟨some (.read i (.read .unary)),v,state [] (natBits n++tail) [] fields⟩
 ⟨some (.drain i 0),putRead v (readLast n),
  state [] tail n.bits (Function.update fields i (natBits n).reverse)⟩
 (500*(1+(natBits n++tail).length)^2) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail [] (getRead v)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 refine lift (readCode i) (readCode_inj i) (Label.read i) (.drain i 0) getRead putRead
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl)
  v _ _ _ _ _ _ _ ⟨ticks,hr,hc⟩ ?_ ?_ ?_
 · intro k; cases k <;> simp [readCode,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store,he]
 · intro k; cases k <;> simp [readCode,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store]
 · intro j hj
   cases j with
   | reader => exact (hj .reader rfl).elim
   | value => exact (hj .value rfl).elim
   | field j =>
     have hne:i≠j:=fun h => hj .output (by simp [readCode,h])
     simp [state,Function.update_of_ne hne.symm]
   | _ => rfl

theorem drain_call (i : Fin 3) (n : ℕ) (tail : Bits) (fields : Fin 3 → Bits) (v : Local) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain i 0),v,state [] tail n.bits fields⟩
 ⟨some (afterDrain i),putIO v none,state [] tail [] fields⟩ (drainBudget n) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run n.bits (getIO v)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock n.bits (getIO v)
 refine lift (fun _ : Fin 1 => Slot.value) (fun _ _ _ => Subsingleton.elim _ _)
  (Label.drain i) (afterDrain i) getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl)
  v _ _ _ _ _ _ _ ⟨n.bits.length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro k; fin_cases k; rfl
 · intro k; fin_cases k; rfl
 · intro j hj; cases j <;> first | rfl | exact (hj 0 rfl).elim

theorem source_exec (a b c : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial a b c)
 ⟨none,default,finalState a b c⟩ (budget a b c) := by
 let F0 : Fin 3 → Bits:=fun _ => []
 let F1:=Function.update F0 0 (natBits a).reverse
 let F2:=Function.update F1 1 (natBits b).reverse
 let F3:=Function.update F2 2 (natBits c).reverse
 let v1:=putRead default (readLast a)
 let v2:=putRead v1 (readLast b)
 let v3:=putRead v2 (readLast c)
 let P:=(1+(input a b c).length)^2
 have hb:1+(natBits b++natBits c).length ≤ 1+(input a b c).length := by
  simp only [input,List.length_append]; omega
 have hc:1+(natBits c).length ≤ 1+(input a b c).length := by
  simp only [input,List.length_append]; omega
 have e0:=start_call (input a b c)
 have e1:=read_call 0 a (natBits b++natBits c) F0 rfl default
 have e2:=drain_call 0 a (natBits b++natBits c) F1 v1
 have e3:=(read_call 1 b (natBits c) F1 (by simp [F1,F0]) v1).mono
  (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hb 2))
 have e4:=drain_call 1 b (natBits c) F2 v2
 have e5:=(read_call 2 c [] F2 (by simp [F2,F1,F0]) v2).mono
  (by simpa only [List.append_nil] using Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hc 2))
 have e6:=drain_call 2 c [] F3 v3
 have hf : state [] [] [] F3=finalState a b c := by
  funext j; cases j <;> try rfl
  case field i => fin_cases i <;> simp [F3,F2,F1,F0,state,finalState,words]
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,v3,state [] [] [] F3⟩
  ⟨none,default,state [] [] [] F3⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee:=((((((e0.trans e1).trans e2).trans e3).trans e4).trans
  (by simpa [List.append_nil, afterDrain, v1, v2, v3, putIO, putRead, F3] using! e5)).trans e6).trans ed
 rw [hf] at ee
 apply ee.mono
 change 20*P+500*P+drainBudget a+500*P+drainBudget b+500*P+drainBudget c+1 ≤
  1520*P+drainBudget a+drainBudget b+drainBudget c+1
 omega

theorem field_output (a b c : ℕ) (i : Fin 3) :
 finalState a b c (fieldSlot i)=(words a b c i).reverse := rfl

theorem scratch_clear (a b c : ℕ) (j : Slot) (h:∀ i,fieldSlot i≠j) :
 finalState a b c j=[] := by
 cases j <;> try rfl
 case field i => exact (h i rfl).elim

theorem budget_bound (a b c : ℕ) : budget a b c ≤ 2000*(1+(input a b c).length)^2 := by
 let N:=(input a b c).length
 have ha:a.bits.length ≤ N:=by simp only [N,input,List.length_append,natBits_length]; omega
 have hb:b.bits.length ≤ N:=by simp only [N,input,List.length_append,natBits_length]; omega
 have hc:c.bits.length ≤ N:=by simp only [N,input,List.length_append,natBits_length]; omega
 have ha2:=Nat.pow_le_pow_left ha 2
 have hb2:=Nat.pow_le_pow_left hb 2
 have hc2:=Nat.pow_le_pow_left hc 2
 change 1520*(1+N)^2+(a.bits.length^2+3*a.bits.length+3)+
  (b.bits.length^2+3*b.bits.length+3)+(c.bits.length^2+3*c.bits.length+3)+1 ≤ 2000*(1+N)^2
 nlinarith only [ha,hb,hc,ha2,hb2,hc2,Nat.zero_le N]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalTripleInput
