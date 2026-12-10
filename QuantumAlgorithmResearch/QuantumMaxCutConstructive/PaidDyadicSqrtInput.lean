import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Parse six original canonical natural fields, then physically concatenate
its first four fields into the original fraction codec. The remaining two
natural words are retained separately; all binary byproducts are drained. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtInput
inductive Slot where
 | raw | reader | markers | payload | value | temporary | field (i : Fin 6) | pack (j : PaidIndexedScoreInputPack.Slot)
 deriving DecidableEq, Fintype
inductive Label where
 | start (l : Fin 1) | read (i : Fin 6) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
 | drain (i : Fin 6) (l : Fin 1) | reset (i : Fin 6)
 | pack (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev fieldSlot (i : Fin 6) : Slot := .field i
abbrev qSlot : Slot := .pack PaidIndexedScoreInputPack.outputSlot
abbrev lowerSlot : Slot := .field 4
abbrev denominatorSlot : Slot := .field 5
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode (i : Fin 6) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
 | .reader => .reader | .markers => .markers | .payload => .payload
 | .value => .value | .temporary => .temporary | .output => .field i
def afterField (i : Fin 6) : Label :=
 if h : i.val+1<6 then .read ⟨i.val+1,h⟩ (.read .unary) else .pack default
def packCode : PaidIndexedScoreInputPack.Slot → Slot
 | .target=>.field 0 | .sign=>.field 1 | .precision=>.field 2 | .coordinates=>.field 3 | j=>.pack j
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
 | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read 0 (.read .unary))
     getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode i) (Label.read i) (.drain i 0)
     getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => Slot.value) (Label.drain i) (.reset i)
     getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .reset i => .load (fun _=>default) (.goto (fun _=>afterField i))
 | .pack l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done => .load (fun _ => default) .halt

def state (raw reader value : Bits) (fields : Fin 6 → Bits) (qword : Bits := []) : Slot → Bits
 | .raw => raw | .reader => reader | .value => value | .field i => fields i
 | .pack .output => qword | _ => []
def fieldsInput (a b c d e f : ℕ) : Bits := natBits a++(natBits b++(natBits c++(natBits d++(natBits e++(natBits f++[])))))
def quad (a b c d : ℕ) := natBits a++(natBits b++(natBits c++natBits d))
def input (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) := RedundantGridTable.encode q++(natBits a++natBits b)
def initial (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) : Config := TM2.init rawSlot (input q a b).reverse
def lastFields (a b : ℕ) : Fin 6 → Bits | 4=>(natBits a).reverse | 5=>(natBits b).reverse | _=>[]
def finalState (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) : Slot → Bits :=
 state [] [] [] (lastFields a b) (RedundantGridTable.encode q).reverse
def drainBudget (n : ℕ) := n.bits.length^2+3*n.bits.length+3
def budgetCoefficient : ℕ := 10000
def budget (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) := budgetCoefficient*(1+(input q a b).length)^2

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
private theorem readCode_inj (i : Fin 6) : Function.Injective (readCode i) := by
 intro a b h; cases a <;> cases b <;> simp_all [readCode]
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)

theorem start_call (bits : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
 ⟨some (.read 0 (.read .unary)),default,state [] bits [] (fun _ => [])⟩
 (20*(1+bits.length)^2) := by
 have hi : (TM2.init rawSlot bits.reverse : Config)=
  ⟨some (.start 0),default,state bits.reverse [] [] (fun _ => [])⟩ := by
  unfold TM2.init
  congr 1
  funext k; cases k with
  | pack j=>cases j <;> simp [state,rawSlot]
  | _=>simp [state,rawSlot]
 rw [hi]
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 refine lift startCode startCode_inj Label.start (.read 0 (.read .unary)) getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl)
  default _ _ _ _ _ _ _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro j hj; cases j with
   | raw=>exact (hj 0 rfl).elim
   | reader=>exact (hj 1 rfl).elim
   | pack j=>cases j <;> rfl
   | _=>rfl

theorem read_call (i : Fin 6) (n : ℕ) (tail : Bits) (fields : Fin 6 → Bits)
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
   | pack j=>cases j <;> rfl
   | _ => rfl

theorem drain_call (i : Fin 6) (n : ℕ) (tail : Bits) (fields : Fin 6 → Bits) (v : Local) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain i 0),v,state [] tail n.bits fields⟩
 ⟨some (.reset i),putIO v none,state [] tail [] fields⟩ (drainBudget n) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run n.bits (getIO v)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock n.bits (getIO v)
 refine lift (fun _ : Fin 1 => Slot.value) (fun _ _ _ => Subsingleton.elim _ _)
  (Label.drain i) (.reset i) getIO putIO
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl)
  v _ _ _ _ _ _ _ ⟨n.bits.length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro k; fin_cases k; rfl
 · intro k; fin_cases k; rfl
 · intro j hj; cases j with
   | value=>exact (hj 0 rfl).elim
   | pack j=>cases j <;> rfl
   | _=>rfl


theorem field_call (i : Fin 6) (n : ℕ) (tail : Bits) (fields : Fin 6 → Bits) (W : ℕ)
 (he:fields i=[]) (hl:(natBits n++tail).length ≤ W) (hn:n.bits.length ≤ W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.read i (.read .unary)),default,state [] (natBits n++tail) [] fields⟩
  ⟨some (afterField i),default,state [] tail [] (Function.update fields i (natBits n).reverse)⟩
  (600*(1+W)^2) := by
 let F:=Function.update fields i (natBits n).reverse
 let v:=putRead default (readLast n)
 have e0:=read_call i n tail fields he default
 have e1:=drain_call i n tail F v
 have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.reset i),putIO v none,state [] tail [] F⟩
  ⟨some (afterField i),default,state [] tail [] F⟩ 1:=⟨1,rfl,le_rfl⟩
 apply ((e0.trans e1).trans er).mono
 have h2:=Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2
 have hn2:=Nat.pow_le_pow_left hn 2
 unfold drainBudget
 nlinarith only [h2,hn,hn2,Nat.zero_le W]

private theorem packCode_inj : Function.Injective packCode := by
 intro a b h;cases a <;> cases b <;> simp_all [packCode]

def sixFields (a b c d e f : ℕ) : Fin 6 → Bits
 | 0=>(natBits a).reverse | 1=>(natBits b).reverse | 2=>(natBits c).reverse
 | 3=>(natBits d).reverse | 4=>(natBits e).reverse | _=>(natBits f).reverse

theorem pack_call (a b c d e f : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.pack default),default,state [] [] [] (sixFields a b c d e f)⟩
  ⟨some .done,default,state [] [] [] (lastFields e f) (quad a b c d).reverse⟩
  (PaidIndexedScoreInputPack.budget (natBits a) (natBits c) (natBits d) (natBits b)) := by
 have e:=lift packCode packCode_inj Label.pack .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  default (state [] [] [] (sixFields a b c d e f))
  (state [] [] [] (lastFields e f) (quad a b c d).reverse)
  _ _ default default _ (PaidIndexedScoreInputPack.source_exec (natBits a) (natBits c) (natBits d) (natBits b))
  (by intro j;cases j <;> rfl)
  (by intro j;cases j <;> simp [packCode,state,lastFields,quad,PaidIndexedScoreInputPack.finalState,
      PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord])
  (by intro j hj;cases j with
      | field j=>fin_cases j <;> first | rfl | exact (hj .target rfl).elim | exact (hj .sign rfl).elim | exact (hj .precision rfl).elim | exact (hj .coordinates rfl).elim
      | pack j=>cases j <;> first | rfl | exact (hj .output rfl).elim
      | _=>rfl)
 have hdefault : putIO (default : Local) default = default := rfl
 simpa only [hdefault] using e

theorem source_exec_fields (a b c d e f : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot (fieldsInput a b c d e f).reverse)
  ⟨none,default,state [] [] [] (lastFields e f) (quad a b c d).reverse⟩
  (10000*(1+(fieldsInput a b c d e f).length)^2) := by
 let W:=(fieldsInput a b c d e f).length
 let P:=(1+W)^2
 let T6:Bits:=[]
 let T5:=natBits f++T6
 let T4:=natBits e++T5
 let T3:=natBits d++T4
 let T2:=natBits c++T3
 let T1:=natBits b++T2
 let F0:Fin 6→Bits:=fun _=>[]
 let F1:=Function.update F0 0 (natBits a).reverse
 let F2:=Function.update F1 1 (natBits b).reverse
 let F3:=Function.update F2 2 (natBits c).reverse
 let F4:=Function.update F3 3 (natBits d).reverse
 let F5:=Function.update F4 4 (natBits e).reverse
 let F6:=Function.update F5 5 (natBits f).reverse
 have e0:=start_call (fieldsInput a b c d e f)
 have e1:=field_call 0 a T1 F0 W (rfl)
  (by simp only [W,fieldsInput,T1,T2,T3,T4,T5,T6,List.length_append,List.length_nil];omega)
  (by simp only [W,fieldsInput,List.length_append,List.length_nil,natBits_length];omega)
 have e2:=field_call 1 b T2 F1 W (by simp [F1,F0])
  (by simp only [W,fieldsInput,T2,T3,T4,T5,T6,List.length_append,List.length_nil];omega)
  (by simp only [W,fieldsInput,List.length_append,List.length_nil,natBits_length];omega)
 have e3:=field_call 2 c T3 F2 W (by simp [F2,F1,F0])
  (by simp only [W,fieldsInput,T3,T4,T5,T6,List.length_append,List.length_nil];omega)
  (by simp only [W,fieldsInput,List.length_append,List.length_nil,natBits_length];omega)
 have e4:=field_call 3 d T4 F3 W (by simp [F3,F2,F1,F0])
  (by simp only [W,fieldsInput,T4,T5,T6,List.length_append,List.length_nil];omega)
  (by simp only [W,fieldsInput,List.length_append,List.length_nil,natBits_length];omega)
 have e5:=field_call 4 e T5 F4 W (by simp [F4,F3,F2,F1,F0])
  (by simp only [W,fieldsInput,T5,T6,List.length_append,List.length_nil];omega)
  (by simp only [W,fieldsInput,List.length_append,List.length_nil,natBits_length];omega)
 have e6:=field_call 5 f T6 F5 W (by simp [F5,F4,F3,F2,F1,F0])
  (by simp only [W,fieldsInput,T6,List.length_append,List.length_nil];omega)
  (by simp only [W,fieldsInput,List.length_append,List.length_nil,natBits_length];omega)
 have hf:F6=sixFields a b c d e f:=by
  funext i;fin_cases i <;> simp [F6,F5,F4,F3,F2,F1,F0,sixFields]
 change Function.update F5 5 (natBits f).reverse=sixFields a b c d e f at hf
 rw [hf] at e6
 have hp:PaidIndexedScoreInputPack.budget (natBits a) (natBits c) (natBits d) (natBits b) ≤ 200*P := by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  apply Nat.mul_le_mul_left 200
  apply Nat.pow_le_pow_left _ 2
  simp only [W,fieldsInput,List.length_append,List.length_nil]
  omega
 have e7:=(pack_call a b c d e f).mono hp
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some .done,default,state [] [] [] (lastFields e f) (quad a b c d).reverse⟩
  ⟨none,default,state [] [] [] (lastFields e f) (quad a b c d).reverse⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans ed
 apply ee.mono
 change 20*P+600*P+600*P+600*P+600*P+600*P+600*P+200*P+1 ≤ 10000*P
 have hP:1 ≤ P:=Nat.one_le_pow 2 _ (by omega)
 omega

theorem source_exec (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial q a b) ⟨none,default,finalState q a b⟩ (budget q a b) := by
 simpa only [initial,input,finalState,budget,budgetCoefficient,fieldsInput,quad,RedundantGridTable.encode,
  List.append_assoc,List.append_nil] using source_exec_fields q.num.1 q.num.2 q.den.1 q.den.2 a b

theorem q_output (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 finalState q a b qSlot=(RedundantGridTable.encode q).reverse:=rfl

theorem lower_output (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 finalState q a b lowerSlot=(natBits a).reverse:=rfl

theorem denominator_output (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 finalState q a b denominatorSlot=(natBits b).reverse:=rfl

theorem initial_state (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 (initial q a b).stk=Function.update (fun _=>[]) rawSlot (input q a b).reverse:=rfl

theorem finalState_eq_updates (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) : finalState q a b=
 Function.update (Function.update (Function.update (fun _=>[]) qSlot (RedundantGridTable.encode q).reverse)
  lowerSlot (natBits a).reverse) denominatorSlot (natBits b).reverse := by
 funext j
 cases j with
 | field i=>fin_cases i <;> simp [finalState,state,lastFields,qSlot,lowerSlot,denominatorSlot]
 | pack i=>cases i <;> simp [finalState,state,qSlot,lowerSlot,denominatorSlot,PaidIndexedScoreInputPack.outputSlot]
 | _=>simp [finalState,state,qSlot,lowerSlot,denominatorSlot]

theorem outside (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) (j : Slot)
 (hq:j≠qSlot) (ha:j≠lowerSlot) (hb:j≠denominatorSlot) : finalState q a b j=[] := by
 rw [finalState_eq_updates]
 simp [hq,ha,hb]

theorem budget_bound (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 budget q a b ≤ 10000*(1+(input q a b).length)^2:=le_rfl
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtInput
