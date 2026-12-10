import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanState
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanStateInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixPrefixInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidStackCleanup
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Physically project the original precision and three coordinates from a
completed scored state. Context, cached score, sign, duplicate precision and
all matrix/parser banks are actually consumed or drained. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSelectedPellIndices
inductive Slot where
 | front (j : PaidPellScanStateInput.Slot) | matrix (j : PaidMatrixPrefixInput.Slot) | read (j : NatReadEmit.Slot)
 | pack (j : PaidIndexedScoreInputPack.Slot) | bridgeBuffer | coordinates | output
 deriving DecidableEq,Fintype
abbrev Trash := {j : Slot // j ≠ .output}
noncomputable def trash : Fin (Fintype.card Trash) → Slot := fun i => ((Fintype.equivFin Trash).symm i).val
inductive Label where
 | front (l : PaidPellScanStateInput.Label) | bridge (l : Fin 1) | bridge2 (l : Fin 1) | matrix (l : PaidMatrixPrefixInput.Label) | sign
 | read (l : NatReadEmit.Label) | reset | transfer (l : Fin 1) | pack (l : PaidIndexedScoreInputPack.Label)
 | clean (l : PaidStackCleanup.Label (Fintype.card Trash)) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.front default⟩
abbrev Local := PaidPellScanStateInput.Local × PaidMatrixPrefixInput.Local × NatReadEmit.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .front PaidPellScanStateInput.rawSlot
abbrev outputSlot : Slot := .output
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidPellScanStateInput.Local) : Local := (w,v.2)
def getMatrix (v : Local) := v.2.1
def putMatrix (v : Local) (w : PaidMatrixPrefixInput.Local) : Local := (v.1,w,v.2.2)
def getRead (v : Local) := v.2.2.1
def putRead (v : Local) (w : NatReadEmit.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getIO (v : Local) := v.2.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,v.2.2.1,w)
def bridgeCode : Fin 2 → Slot | 0 => .front PaidPellScanStateInput.incPayloadSlot | _ => .bridgeBuffer
def bridge2Code : Fin 2 → Slot | 0 => .bridgeBuffer | _ => .matrix PaidMatrixPrefixInput.rawSlot
def readCode : NatReadEmit.Slot → Slot | .reader => .matrix PaidMatrixPrefixInput.readerSlot | j => .read j
def transferCode : Fin 2 → Slot | 0 => .matrix PaidMatrixPrefixInput.readerSlot | _ => .coordinates
def packCode : PaidIndexedScoreInputPack.Slot → Slot
 | .target => .front PaidPellScanStateInput.precisionSlot | .precision => .coordinates | .output => .output | j => .pack j
noncomputable def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
 | .front l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.bridge 0) getFront putFront (PaidPellScanStateInput.program l)
 | .bridge l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt bridgeCode Label.bridge (.bridge2 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .bridge2 l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt bridge2Code Label.bridge2 (.matrix default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .matrix l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.matrix Label.matrix .sign getMatrix putMatrix (PaidMatrixPrefixInput.program l)
 | .sign => .pop (.matrix PaidMatrixPrefixInput.readerSlot) putIO (.load (fun v => putIO v default) (.goto (fun _ => .read (.read .unary))))
 | .read l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode Label.read .reset getRead putRead (NatReadEmit.program l)
 | .reset => .load (fun _ => default) (.goto (fun _ => .transfer 0))
 | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.pack default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .pack l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack (.clean 0) getIO putIO (PaidIndexedScoreInputPack.program l)
 | .clean l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.clean .done getIO putIO (PaidStackCleanup.program trash l)
 | .done => .load (fun _ => default) .halt

def state (front : PaidPellScanStateInput.Slot → Bits) (matrix : PaidMatrixPrefixInput.Slot → Bits) (read : NatReadEmit.Slot → Bits)
 (coordinates output : Bits) (buffer : Bits := []) : Slot → Bits
 | .front j => front j | .matrix j => matrix j | .read j => read j
 | .coordinates => coordinates | .output => output | .pack _ => [] | .bridgeBuffer => buffer
def rst (r s t : ℕ) := natBits r++(natBits s++natBits t)
def payload (A : MatrixCodec.Matrix) (b : Bool) (k r s t : ℕ) :=
 MatrixCodec.encode A++(b::(natBits k++rst r s t))
def input (context : Bits) (A : MatrixCodec.Matrix) (k duplicateK r s t : ℕ) (b : Bool) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :=
 PaidPellScanStateInput.input context k (payload A b duplicateK r s t) x []
def output (k r s t : ℕ) := natBits k++rst r s t
def initial (context : Bits) (A : MatrixCodec.Matrix) (k duplicateK r s t : ℕ) (b : Bool) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config :=
 TM2.init rawSlot (input context A k duplicateK r s t b x).reverse
def finalState (k r s t : ℕ) : Slot → Bits := Function.update (fun _ => []) outputSlot (output k r s t).reverse
def remaining (context : Bits) (A : MatrixCodec.Matrix) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (duplicateK : ℕ) (out : Bits) : Slot → Bits :=
 state (PaidPellScanStateInput.state [] [] context.reverse [] [] (PaidScoredRecordInput.finalState [] x []))
  (PaidMatrixPrefixInput.finalState A []) (NatReadEmit.store [] [] [] duplicateK.bits [] (natBits duplicateK).reverse) [] out.reverse
-- Every nonoutput bank is drained, including banks already known empty.
def coreBudget (context : Bits) (A : MatrixCodec.Matrix) (k duplicateK r s t : ℕ) (b : Bool) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :=
 PaidPellScanStateInput.budget context k (payload A b duplicateK r s t) x []+
 40*(1+(payload A b duplicateK r s t).length)^2+
 PaidMatrixPrefixInput.budget A (b::(natBits duplicateK++rst r s t))+20*(1+(natBits duplicateK++rst r s t).length)^2+
 500*(1+(natBits duplicateK++rst r s t).length)^2+1+
 20*(1+(rst r s t).length)^2+PaidIndexedScoreInputPack.budget (natBits k) (rst r s t) [] []
noncomputable def budget (context : Bits) (A : MatrixCodec.Matrix) (k duplicateK r s t : ℕ) (b : Bool) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :=
 coreBudget context A k duplicateK r s t b x+
 PaidStackCleanup.cost trash (remaining context A x duplicateK (output k r s t))+2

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


private theorem bridge_inj : Function.Injective bridgeCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [bridgeCode]
private theorem bridge2_inj : Function.Injective bridge2Code := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [bridge2Code]
private theorem transfer_inj : Function.Injective transferCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [transferCode]
private theorem read_inj : Function.Injective readCode := by
 intro a b h;cases a <;> cases b <;> simp_all [readCode]
private theorem pack_inj : Function.Injective packCode := by
 intro a b h;cases a <;> cases b <;> simp_all [packCode]
private theorem trash_inj : Function.Injective trash := by
 intro a b h
 exact (Fintype.equivFin Trash).symm.injective (Subtype.ext h)

def frontState (context precision payload : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :=
 PaidPellScanStateInput.state [] [] context [] precision (PaidScoredRecordInput.finalState payload x [])

private theorem bridge_fee (a z : ℕ) : a+20*z+20*z=a+40*z := by omega
private theorem ending_fee (a z : ℕ) : a+(z+1)+1=a+z+2 := by omega

private theorem front_call (context : Bits) (A : MatrixCodec.Matrix) (k duplicateK r s t : ℕ)
 (b : Bool) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial context A k duplicateK r s t b x)
  ⟨some (.matrix default),default,
   state (frontState context.reverse (natBits k).reverse [] x)
    (PaidMatrixPrefixInput.initial A (b::(natBits duplicateK++rst r s t))).stk (fun _=>[]) [] []⟩
  (PaidPellScanStateInput.budget context k (payload A b duplicateK r s t) x []+
   40*(1+(payload A b duplicateK r s t).length)^2) := by
 let tail:=natBits duplicateK++rst r s t
 let u:=payload A b duplicateK r s t
 let f0:=PaidPellScanStateInput.finalState context k u x []
 let f1:=frontState context.reverse (natBits k).reverse [] x
 let f2:=frontState context.reverse [] [] x
 let m0:=(PaidMatrixPrefixInput.initial A (b::tail)).stk
 let m1:=PaidMatrixPrefixInput.finalState A (b::tail)
 let m2:=PaidMatrixPrefixInput.finalState A tail
 let m3:=PaidMatrixPrefixInput.finalState A (rst r s t)
 let m4:=PaidMatrixPrefixInput.finalState A []
 let rr:=NatReadEmit.store [] [] [] duplicateK.bits [] (natBits duplicateK).reverse
 let S0:=state f0 (fun _=>[]) (fun _=>[]) [] []
 let SX:=state f1 (fun _=>[]) (fun _=>[]) [] [] u
 let S1:=state f1 m0 (fun _=>[]) [] []
 let S2:=state f1 m1 (fun _=>[]) [] []
 let S3:=state f1 m2 (fun _=>[]) [] []
 let S4:=state f1 m3 rr [] []
 let S5:=state f1 m4 rr (rst r s t).reverse []
 let S6:=state f2 m4 rr [] (output k r s t).reverse
 have e0:=lift Slot.front (fun _ _ h=>Slot.front.inj h) Label.front (.bridge 0) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellScanStateInput.program (fun _=>rfl)
  default (initial context A k duplicateK r s t b x).stk S0
  (PaidPellScanStateInput.initial context k u x []).stk f0 default default _
  (PaidPellScanStateInput.source_exec context k u x [])
  (by intro j;by_cases h:j=PaidPellScanStateInput.rawSlot
      · subst j;simp [initial,rawSlot,TM2.init,PaidPellScanStateInput.initial,input,u]
      · simp [initial,rawSlot,TM2.init,PaidPellScanStateInput.initial,h])
  (by intro j;rfl)
  (by intro j hj;cases j with
      | front j=>exact (hj j rfl).elim
      | _=>rfl)
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run u.reverse [] (default:Symbol)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock u.reverse [] (default:Symbol)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 have e1:=lift bridgeCode bridge_inj Label.bridge (.bridge2 0) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default S0 SX _ _ 0 none (20*(1+u.length)^2) ⟨u.length+1,hr,hc.le.trans (by nlinarith only [Nat.zero_le u.length])⟩
  (by intro j;fin_cases j <;> rfl)
  (by intro j;fin_cases j <;> rfl)
  (by intro j hj;cases j with
      | front j=>
        have h:j≠PaidPellScanStateInput.incPayloadSlot:=fun h=>hj 0 (by subst j;rfl)
        cases j with
        | record j=>cases j with
          | frame j=>cases j <;> first | rfl | exact (h rfl).elim
          | _=>rfl
        | _=>rfl
      | bridgeBuffer=>exact (hj 1 rfl).elim
      | _=>rfl)
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run u [] (default:Symbol)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock u [] (default:Symbol)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 have e1b:=lift bridge2Code bridge2_inj Label.bridge2 (.matrix default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default SX S1 _ _ 0 none (20*(1+u.length)^2) ⟨u.length+1,hr,hc.le.trans (by nlinarith only [Nat.zero_le u.length])⟩
  (by intro j;fin_cases j <;> rfl)
  (by intro j;fin_cases j <;> rfl)
  (by intro j hj;cases j with
      | bridgeBuffer=>exact (hj 0 rfl).elim
      | matrix j=>
        have h:j≠PaidMatrixPrefixInput.rawSlot:=fun h=>hj 1 (by subst j;rfl)
        simp [SX,S1,state,m0,PaidMatrixPrefixInput.initial,TM2.init,h]
      | _=>rfl)
 have ee:=(e0.trans e1).trans e1b
 rw [bridge_fee] at ee
 exact ee

private theorem finish_call (context : Bits) (A : MatrixCodec.Matrix) (k duplicateK r s t : ℕ)
 (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.pack default),default,
   state (frontState context.reverse (natBits k).reverse [] x)
    (PaidMatrixPrefixInput.finalState A [])
    (NatReadEmit.store [] [] [] duplicateK.bits [] (natBits duplicateK).reverse) (rst r s t).reverse []⟩
  ⟨none,default,finalState k r s t⟩
  (PaidIndexedScoreInputPack.budget (natBits k) (rst r s t) [] []+
   PaidStackCleanup.cost trash (remaining context A x duplicateK (output k r s t))+2) := by
 let f1:=frontState context.reverse (natBits k).reverse [] x
 let f2:=frontState context.reverse [] [] x
 let m4:=PaidMatrixPrefixInput.finalState A []
 let rr:=NatReadEmit.store [] [] [] duplicateK.bits [] (natBits duplicateK).reverse
 let S5:=state f1 m4 rr (rst r s t).reverse []
 let S6:=state f2 m4 rr [] (output k r s t).reverse
 have e5:=lift packCode pack_inj Label.pack (.clean 0) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  default S5 S6 _ _ default default _ (PaidIndexedScoreInputPack.source_exec (natBits k) (rst r s t) [] [])
  (by intro j;cases j <;> rfl)
  (by intro j;cases j with
      | output=>simp [S6,state,packCode,PaidIndexedScoreInputPack.finalState,PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord,output]
      | _=>rfl)
  (by intro j hj;cases j with
      | front j=>
        have h:j≠PaidPellScanStateInput.precisionSlot:=fun h=>hj .target (by subst j;rfl)
        cases j <;> first | rfl | exact (h rfl).elim
      | coordinates=>exact (hj .precision rfl).elim
      | output=>exact (hj .output rfl).elim
      | pack _=>rfl
      | _=>rfl)
 have hclear:PaidStackCleanup.cleared trash S6=finalState k r s t := by
  funext j
  by_cases h:j=outputSlot
  · subst j
    rw [PaidStackCleanup.cleared_outside trash S6 outputSlot (by intro i;exact ((Fintype.equivFin Trash).symm i).property)]
    simp [S6,state,finalState,outputSlot]
  · have hex:∃i,trash i=j:=⟨(Fintype.equivFin Trash) ⟨j,h⟩,by simp [trash]⟩
    obtain ⟨i,hi⟩:=hex
    rw [←hi,PaidStackCleanup.cleared_at]
    simp [finalState,hi,h]
 have e6:=lift id (fun _ _ h=>h) Label.clean .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidStackCleanup.program trash) (fun _=>rfl)
  default S6 (PaidStackCleanup.cleared trash S6) S6 (PaidStackCleanup.cleared trash S6) 0 none _
  (PaidStackCleanup.source_exec trash trash_inj S6 none)
  (by intro j;rfl) (by intro j;rfl) (by intro j hj;exact (hj j rfl).elim)
 rw [hclear] at e6
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,finalState k r s t⟩
  ⟨none,default,finalState k r s t⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee:=(e5.trans e6).trans ed
 have he:S6=remaining context A x duplicateK (output k r s t):=rfl
 rw [he,ending_fee] at ee
 exact ee

theorem source_exec (context : Bits) (A : MatrixCodec.Matrix) (k duplicateK r s t : ℕ)
 (b : Bool) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial context A k duplicateK r s t b x)
  ⟨none,default,finalState k r s t⟩ (budget context A k duplicateK r s t b x) := by
 let tail:=natBits duplicateK++rst r s t
 let u:=payload A b duplicateK r s t
 let f0:=PaidPellScanStateInput.finalState context k u x []
 let f1:=frontState context.reverse (natBits k).reverse [] x
 let f2:=frontState context.reverse [] [] x
 let m0:=(PaidMatrixPrefixInput.initial A (b::tail)).stk
 let m1:=PaidMatrixPrefixInput.finalState A (b::tail)
 let m2:=PaidMatrixPrefixInput.finalState A tail
 let m3:=PaidMatrixPrefixInput.finalState A (rst r s t)
 let m4:=PaidMatrixPrefixInput.finalState A []
 let rr:=NatReadEmit.store [] [] [] duplicateK.bits [] (natBits duplicateK).reverse
 let S0:=state f0 (fun _=>[]) (fun _=>[]) [] []
 let SX:=state f1 (fun _=>[]) (fun _=>[]) [] [] u
 let S1:=state f1 m0 (fun _=>[]) [] []
 let S2:=state f1 m1 (fun _=>[]) [] []
 let S3:=state f1 m2 (fun _=>[]) [] []
 let S4:=state f1 m3 rr [] []
 let S5:=state f1 m4 rr (rst r s t).reverse []
 let S6:=state f2 m4 rr [] (output k r s t).reverse
 have e01:=front_call context A k duplicateK r s t b x
 have e2:=lift Slot.matrix (fun _ _ h=>Slot.matrix.inj h) Label.matrix .sign getMatrix putMatrix
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidMatrixPrefixInput.program (fun _=>rfl)
  default S1 S2 m0 m1 default default _ (PaidMatrixPrefixInput.source_exec A (b::tail))
  (by intro j;rfl) (by intro j;rfl)
  (by intro j hj;cases j with
      | matrix j=>exact (hj j rfl).elim
      | _=>rfl)
 have ep : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .sign,default,S2⟩
  ⟨some (.read (.read .unary)),default,S3⟩ (20*(1+tail.length)^2) := by
  refine ⟨1,?_,?_⟩
  · change some _=some _
    congr 1
    change (⟨some (.read (.read .unary)),default,Function.update S2 (.matrix PaidMatrixPrefixInput.readerSlot) tail⟩:Config)=_
    congr 1
    funext j
    cases j with
    | matrix j=>cases j <;> simp [S2,S3,state,m1,m2,PaidMatrixPrefixInput.finalState,PaidMatrixPrefixInput.state,PaidMatrixPrefixInput.readerSlot]
    | _=>rfl
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,S2,state,m1,PaidMatrixPrefixInput.finalState,PaidMatrixPrefixInput.state,PaidMatrixPrefixInput.readerSlot]
    nlinarith only [Nat.zero_le tail.length]
 obtain ⟨ticks,hr,hc⟩:=NatReadEmit.complete duplicateK (rst r s t) [] (getRead default)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 have e3:=lift readCode read_inj Label.read .reset getRead putRead
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) NatReadEmit.program (fun _=>rfl)
  default S3 S4 _ _ default (PaidPellScanStateInput.readLast duplicateK) _ ⟨ticks,hr,hc⟩
  (by intro j;cases j <;> rfl) (by intro j;cases j <;> rfl)
  (by intro j hj;cases j with
      | read j=>cases j <;> first | rfl | exact (hj .markers rfl).elim | exact (hj .payload rfl).elim | exact (hj .value rfl).elim | exact (hj .temporary rfl).elim | exact (hj .output rfl).elim
      | matrix j=>cases j <;> first | rfl | exact (hj .reader rfl).elim
      | _=>rfl)
 have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .reset,putRead default (PaidPellScanStateInput.readLast duplicateK),S4⟩
  ⟨some (.transfer 0),default,S4⟩ 1 := ⟨1,rfl,le_rfl⟩
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run (rst r s t) [] (default:Symbol)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock (rst r s t) [] (default:Symbol)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 have e4:=lift transferCode transfer_inj Label.transfer (.pack default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default S4 S5 _ _ 0 none (20*(1+(rst r s t).length)^2) ⟨(rst r s t).length+1,hr,hc.le.trans (by nlinarith only [Nat.zero_le (rst r s t).length])⟩
  (by intro j;fin_cases j <;> rfl) (by intro j;fin_cases j <;> rfl)
  (by intro j hj;cases j with
      | coordinates=>exact (hj 1 rfl).elim
      | matrix j=>cases j <;> first | rfl | exact (hj 0 rfl).elim
      | _=>rfl)
 have ef:=finish_call context A k duplicateK r s t x
 have ee:=((((((e01.trans e2).trans ep).trans e3).trans er).trans e4).trans ef)
 simpa only [budget,coreBudget,u,tail,Nat.add_assoc] using ee

theorem component_lengths (context : Bits) (A : MatrixCodec.Matrix) (k duplicateK r s t : ℕ)
 (b : Bool) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 context.length+(MatrixCodec.encode A).length+(RedundantGridTable.encode x).length+
 (natBits k).length+(natBits duplicateK).length+(rst r s t).length ≤
 (input context A k duplicateK r s t b x).length := by
 simp only [input,PaidPellScanStateInput.input,PaidScoredRecordInput.input,framed,
  payload,List.length_append,List.length_cons]
 omega

private theorem coordinate_length (A : MatrixCodec.Matrix) (j : PaidMatrixPrefixInput.Bank) :
 (RedundantGridTable.encode (PaidMatrixPrefixInput.bankValue A j)).length ≤ (MatrixCodec.encode A).length := by
 rcases j with ⟨row,col,imag⟩
 cases row <;> cases col <;> cases imag <;>
  simp [PaidMatrixPrefixInput.bankValue,MatrixCodec.coordinate,MatrixCodec.idx,MatrixCodec.encode,
   GaussianCodec.encode,List.length_append] <;> omega

theorem remaining_length (context : Bits) (A : MatrixCodec.Matrix) (k duplicateK r s t : ℕ)
 (b : Bool) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : Slot) :
 (remaining context A x duplicateK (output k r s t) j).length ≤
 (input context A k duplicateK r s t b x).length := by
 have h:=component_lengths context A k duplicateK r s t b x
 have hd:duplicateK.bits.length ≤ (natBits duplicateK).length:=by simp only [natBits_length];omega
 cases j with
 | front j=>
   cases j with
   | frame j=>cases j with
     | output=>simp only [remaining,state,PaidPellScanStateInput.state,FramedTake.store,List.length_reverse];omega
     | _=>simp [remaining,state,PaidPellScanStateInput.state,FramedTake.store]
   | record j=>cases j with
     | frame j=>cases j <;> simp [remaining,state,PaidPellScanStateInput.state,PaidScoredRecordInput.finalState,PaidScoredRecordInput.state,FramedTake.store]
     | _=>simp [remaining,state,PaidPellScanStateInput.state,PaidScoredRecordInput.finalState,PaidScoredRecordInput.state] <;> omega
   | _=>simp [remaining,state,PaidPellScanStateInput.state]
 | matrix j=>cases j with
   | bank j=>have hc:=coordinate_length A j
             simpa [remaining,state,PaidMatrixPrefixInput.finalState,PaidMatrixPrefixInput.state] using hc.trans (by omega)
   | _=>simp [remaining,state,PaidMatrixPrefixInput.finalState,PaidMatrixPrefixInput.state]
 | read j=>cases j <;> simp [remaining,state,NatReadEmit.store] <;> omega
 | output=>simp only [remaining,state,List.length_reverse,output,List.length_append];omega
 | _=>simp [remaining,state]

def budgetCoefficient : ℕ := 400000+7*Fintype.card Trash

theorem budget_bound (context : Bits) (A : MatrixCodec.Matrix) (k duplicateK r s t : ℕ)
 (b : Bool) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 budget context A k duplicateK r s t b x ≤
 budgetCoefficient*(1+(input context A k duplicateK r s t b x).length)^3 := by
 let n:=(input context A k duplicateK r s t b x).length
 have h:=component_lengths context A k duplicateK r s t b x
 have hp:(payload A b duplicateK r s t).length≤n:=by
  dsimp only [n]
  simp only [input,PaidPellScanStateInput.input,PaidScoredRecordInput.input,framed,List.length_append,List.length_nil]
  omega
 have ht:(b::(natBits duplicateK++rst r s t)).length≤n:=by
  simp only [payload,List.length_append,List.length_cons] at hp ⊢
  omega
 have hr:(natBits duplicateK++rst r s t).length≤n:=by simp only [List.length_append,List.length_cons] at ht ⊢;omega
 have hs:(rst r s t).length≤n:=by dsimp only [n] at *;omega
 have hk:(natBits k).length+(rst r s t).length≤n:=by dsimp only [n] at *;omega
 have hcleanup:=PaidStackCleanup.cost_bound trash (remaining context A x duplicateK (output k r s t)) n
  (by intro i;exact remaining_length context A k duplicateK r s t b x (trash i))
 have hp2:=Nat.pow_le_pow_left (Nat.add_le_add_left hp 1) 2
 have ht2:=Nat.pow_le_pow_left (Nat.add_le_add_left ht 1) 2
 have hr2:=Nat.pow_le_pow_left (Nat.add_le_add_left hr 1) 2
 have hs2:=Nat.pow_le_pow_left (Nat.add_le_add_left hs 1) 2
 have hk2:=Nat.pow_le_pow_left (Nat.add_le_add_left hk 1) 2
 have h23:(1+n)^2≤(1+n)^3:=Nat.pow_le_pow_right (by omega) (by decide:2≤3)
 have h1:1≤(1+n)^3:=Nat.one_le_pow 3 _ (by omega)
 have hc:n^2+3*n+3≤7*(1+n)^3:=by nlinarith only [h23,h1,Nat.zero_le n]
 have hcm:=Nat.mul_le_mul_left (Fintype.card Trash) hc
 unfold budget coreBudget PaidPellScanStateInput.budget PaidMatrixPrefixInput.budget
  PaidMatrixPrefixInput.budgetCoefficient PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget budgetCoefficient
 simp only [List.length_nil,Nat.add_zero]
 change 200000*(1+n)^3+40*(1+(payload A b duplicateK r s t).length)^2+
 50000*(1+(payload A b duplicateK r s t).length)^2+20*(1+(natBits duplicateK++rst r s t).length)^2+
 500*(1+(natBits duplicateK++rst r s t).length)^2+1+20*(1+(rst r s t).length)^2+
 200*(1+(natBits k).length+(rst r s t).length)^2+_+2≤_
 nlinarith only [hp2,ht2,hr2,hs2,hk2,h23,h1,hcleanup,hcm]

theorem output_length (context : Bits) (A : MatrixCodec.Matrix) (k duplicateK r s t : ℕ)
 (b : Bool) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (output k r s t).length ≤ (input context A k duplicateK r s t b x).length := by
 have h:=component_lengths context A k duplicateK r s t b x
 simp only [output,List.length_append]
 omega

theorem raw_machine :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (context : Bits) (A : MatrixCodec.Matrix) (k duplicateK r s t : ℕ) (b : Bool) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
 Runs M (input context A k duplicateK r s t b x) (output k r s t)
  (coef*(1+(input context A k duplicateK r s t b x).length)^3)
  (coef*(1+(input context A k duplicateK r s t b x).length)^3) := by
 obtain ⟨states,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
 refine ⟨states,C*(budgetCoefficient+2),M,Nat.mul_pos hC (by omega),?_⟩
 intro context A k duplicateK r s t b x
 obtain ⟨ticks,hr,hclock⟩:=source_exec context A k duplicateK r s t b x
 have hh:=hM (input context A k duplicateK r s t b x) (output k r s t) ticks default hr
 have hb:=budget_bound context A k duplicateK r s t b x
 have ho:=output_length context A k duplicateK r s t b x
 have ho2:=Nat.pow_le_pow_left (Nat.add_le_add_left ho 1) 2
 have h23:(1+(input context A k duplicateK r s t b x).length)^2≤
  (1+(input context A k duplicateK r s t b x).length)^3:=Nat.pow_le_pow_right (by omega) (by decide:2≤3)
 have hfee: C*((1+(input context A k duplicateK r s t b x).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (initial context A k duplicateK r s t b x)+
  (1+(output k r s t).length)^2)≤C*(budgetCoefficient+2)*(1+(input context A k duplicateK r s t b x).length)^3:=by
  calc
   _≤C*((budgetCoefficient+2)*(1+(input context A k duplicateK r s t b x).length)^3):=Nat.mul_le_mul_left C (by nlinarith only [hclock,hb,ho2,h23])
   _=_:=by ring
 exact runs_mono hh hfee hfee

theorem input_state (k : ℕ) (A : MatrixCodec.Matrix) (i : PellRationalSelection.Index k) :
 input (MatrixCodec.encode A) A k k i.1.1 i.1.2.1 i.1.2.2 i.2 (RedundantPellSelection.scores k A i)=
 PellScoredScanState.encode k A ⟨i,[]⟩ := by
 rcases i with ⟨triple,b⟩
 simp only [input,payload,PaidPellScanStateInput.input,PaidScoredRecordInput.input,
  PellScoredScanState.encode,PellScoredScanState.record,PellScoredScanState.pendingWord,
  PaidScoredRecordSelection.record,PaidScoredRecordUpdate.indexedInput,
  PaidScoredRecordUpdate.currentInput,IndexedScoreResources.input,PaidIndexedSignedMatrix.input,
  PaidIndexedMatrixInput.input,PaidIndexedMatrixInput.tailWord,rst,List.flatMap_nil,
  List.append_nil,List.singleton_append]

theorem raw_indices :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix) (i : PellRationalSelection.Index k),
 Runs M (PellScoredScanState.encode k A ⟨i,[]⟩)
  (natBits k++(natBits i.1.1++(natBits i.1.2.1++natBits i.1.2.2)))
  (coef*(1+(PellScoredScanState.encode k A ⟨i,[]⟩).length)^3)
  (coef*(1+(PellScoredScanState.encode k A ⟨i,[]⟩).length)^3) := by
 obtain ⟨states,coef,M,hcoef,hM⟩:=raw_machine
 refine ⟨states,coef,M,hcoef,?_⟩
 intro k A i
 have h:=hM (MatrixCodec.encode A) A k k i.1.1 i.1.2.1 i.1.2.2 i.2 (RedundantPellSelection.scores k A i)
 rw [input_state k A i] at h
 exact h
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSelectedPellIndices
