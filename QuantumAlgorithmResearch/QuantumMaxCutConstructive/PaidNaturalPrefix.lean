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

/-! Extract the first canonical natural field from one original word. The
remaining arbitrary reader tail and binary parser byproduct are actually
cleared; only the physically re-emitted first field remains. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPrefix
set_option backward.isDefEq.respectTransparency false in
inductive Slot where
  | raw | reader | markers | payload | value | temporary | output
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | read (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | drain (tail : Bool) (l : Fin 1) | reset | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1,w)
def startCode : Fin 2→Slot | 0=>.raw | _=>.reader
def readCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot→Slot
  | .reader=>.reader | .markers=>.markers | .payload=>.payload
  | .value=>.value | .temporary=>.temporary | .output=>.output
def drainSlot (tail : Bool) : Slot := if tail then .reader else .value
def afterDrain (tail : Bool) : Label := if tail then .reset else .drain true 0
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
  | .start l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .read l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode Label.read (.drain false 0) id (fun _ w=>w) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .drain tail l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>drainSlot tail) (Label.drain tail) (afterDrain tail)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .reset=>.load (fun _=>default) (.goto (fun _=>.done))
  | .done=>.load (fun _=>default) .halt
def state (raw reader value output : Bits) : Slot→Bits
  | .raw=>raw | .reader=>reader | .value=>value | .output=>output | _=>[]
def input (n : ℕ) (tail : Bits) : Bits:=natBits n++tail
def initial (n : ℕ) (tail : Bits) : Config:=TM2.init rawSlot (input n tail).reverse
def finalState (n : ℕ) : Slot→Bits:=Function.update (fun _=>[]) outputSlot (natBits n).reverse
def readLast (n : ℕ) : Local:=((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)
def drainFee (bits : Bits) : ℕ:=bits.length^2+3*bits.length+3
def budget (n : ℕ) (tail : Bits) := 520*(1+(input n tail).length)^2+drainFee n.bits+drainFee tail+2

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

private theorem start_call (n : ℕ) (tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial n tail)
      ⟨some (.read (.read .unary)),default,state [] (input n tail) [] []⟩
      (20*(1+(input n tail).length)^2) := by
  have hi : initial n tail=⟨some (.start 0),default,state (input n tail).reverse [] [] []⟩ := by
    unfold initial TM2.init
    congr 1
    funext j;cases j <;> simp [state,rawSlot]
  rw [hi]
  have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run (input n tail).reverse [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock (input n tail).reverse [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
  refine lift startCode (by intro a b h;fin_cases a <;> fin_cases b <;> simp_all [startCode])
    Label.start (.read (.read .unary)) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl) default _ _ _ _ _ _ _
    ⟨(input n tail).length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro j;fin_cases j <;> rfl
  · intro j;fin_cases j <;> rfl
  · intro j hj;cases j <;> first | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim | rfl
private theorem read_call (n : ℕ) (tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read (.read .unary)),default,state [] (input n tail) [] []⟩
      ⟨some (.drain false 0),readLast n,state [] tail n.bits (natBits n).reverse⟩
      (500*(1+(input n tail).length)^2) := by
  obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail [] (default : Local)
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  refine lift readCode (by intro a b h;cases a <;> cases b <;> simp_all [readCode])
    Label.read (.drain false 0) id (fun _ w=>w) (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _=>rfl) default _ _ _ _ _ _ _ ⟨ticks,hr,hc⟩ ?_ ?_ ?_
  · intro j;cases j <;> rfl
  · intro j;cases j <;> rfl
  · intro j hj;cases j <;> first
    | exact (hj .reader rfl).elim
    | exact (hj .value rfl).elim
    | exact (hj .output rfl).elim
    | rfl
private theorem drain_call (isTail : Bool) (reader value output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain isTail 0),v,state [] reader value output⟩
      ⟨some (afterDrain isTail),putIO v none,
        state [] (if isTail then [] else reader) (if isTail then value else []) output⟩
      (drainFee (if isTail then reader else value)) := by
  have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (if isTail then reader else value) (getIO v)
  have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (if isTail then reader else value) (getIO v)
  refine lift (fun _ : Fin 1=>drainSlot isTail) (fun _ _ _=>Subsingleton.elim _ _)
    (Label.drain isTail) (afterDrain isTail) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl)
    v _ _ _ _ _ _ _ ⟨(if isTail then reader else value).length+1,hr,hc.le⟩ ?_ ?_ ?_
  · intro j;fin_cases j;cases isTail <;> rfl
  · intro j;fin_cases j;cases isTail <;> rfl
  · intro j hj;cases isTail <;> cases j <;> first | exact (hj 0 rfl).elim | rfl

theorem source_exec (n : ℕ) (tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial n tail) ⟨none,default,finalState n⟩ (budget n tail) := by
  have e0:=start_call n tail
  have e1:=read_call n tail
  have e2:=drain_call false tail n.bits (natBits n).reverse (readLast n)
  have e3:=drain_call true tail [] (natBits n).reverse (readLast n)
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .reset,readLast n,state [] [] [] (natBits n).reverse⟩
      ⟨some .done,default,state [] [] [] (natBits n).reverse⟩ 1:=⟨1,rfl,le_rfl⟩
  have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,state [] [] [] (natBits n).reverse⟩
      ⟨none,default,state [] [] [] (natBits n).reverse⟩ 1:=⟨1,rfl,le_rfl⟩
  have hf : state [] [] [] (natBits n).reverse=finalState n := by
    funext j;cases j <;> simp [state,finalState,outputSlot]
  have ee:=((((e0.trans e1).trans e2).trans e3).trans er).trans ed
  rw [hf] at ee
  apply ee.mono
  unfold budget
  simp only [Bool.false_eq_true,ite_false,ite_true]
  omega

theorem output (n : ℕ) : finalState n outputSlot=(natBits n).reverse:=by simp [finalState]
theorem budget_bound (n : ℕ) (tail : Bits) : budget n tail≤1000*(1+(input n tail).length)^2 := by
  let N:=(input n tail).length
  have hn:n.bits.length≤N:=by simp only [N,input,List.length_append,natBits_length];omega
  have ht:tail.length≤N:=by simp only [N,input,List.length_append];omega
  have hn2:=Nat.pow_le_pow_left hn 2
  have ht2:=Nat.pow_le_pow_left ht 2
  unfold budget drainFee
  change 520*(1+N)^2+(n.bits.length^2+3*n.bits.length+3)+(tail.length^2+3*tail.length+3)+2≤1000*(1+N)^2
  nlinarith only [hn,ht,hn2,ht2,Nat.zero_le N]

theorem raw_prefix :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<coef ∧
      ∀ (n : ℕ) (tail : Bits),Runs M (natBits n++tail) (natBits n)
        (coef*(1+(natBits n++tail).length)^2) (coef*(1+(natBits n++tail).length)^2) := by
  obtain ⟨q,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
  refine ⟨q,1002*C,M,Nat.mul_pos (by decide) hC,?_⟩
  intro n tail
  obtain ⟨ticks,hr,hc⟩:=source_exec n tail
  have h:=hM (input n tail) (natBits n) ticks default hr
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input n tail).reverse)≤budget n tail at hc
  have hs:=budget_bound n tail
  have ho:1+(natBits n).length≤1+(input n tail).length:=by simp only [input,List.length_append];omega
  have ho2:=Nat.pow_le_pow_left ho 2
  have hf:(1+(input n tail).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init rawSlot (input n tail).reverse)+
      (1+(natBits n).length)^2≤1002*(1+(input n tail).length)^2:=by omega
  have he:C*(1002*(1+(input n tail).length)^2)=1002*C*(1+(input n tail).length)^2:=by ring
  exact runs_mono h ((Nat.mul_le_mul_left C hf).trans_eq he) ((Nat.mul_le_mul_left C hf).trans_eq he)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPrefix
