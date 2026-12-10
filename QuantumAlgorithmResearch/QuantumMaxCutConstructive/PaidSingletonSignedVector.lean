import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonSignedVectorData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSignedMatrix
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Runtime singleton sign on the original three fraction codecs. A true
coin bit retains the vector; a false bit physically negates all three fields.
The underlying four-field worker reads real bytes and retains its reader tail. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonSignedVector
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SingletonSignedVectorData

inductive Slot where | raw | work (k : PaidFractionNegation.Slot)
 deriving DecidableEq,Fintype
inductive Label where
 | start (l : Fin 1) | inspect | unchanged (l : Fin 1)
 | neg (i : Fin 3) (l : PaidFractionNegation.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := PaidFractionNegation.Local
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .work .output
def startCode : Fin 2→Slot | 0=>.raw | _=>.work .reader
def unchangedCode : Fin 2→Slot | 0=>.work .reader | _=>.work .output
def afterNeg (i : Fin 3) : Label :=
 if h:i.val+1<3 then .neg ⟨i.val+1,h⟩ (.read 0 (.read .unary)) else .done
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .start l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start .inspect PaidFractionNegation.getIO PaidFractionNegation.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .inspect=>.pop (.work .reader) PaidFractionNegation.putIO
    (.branch (fun v=>(PaidFractionNegation.getIO v).getD false)
      (.load (fun _=>default) (.goto (fun _=>.unchanged 0)))
      (.load (fun _=>default) (.goto (fun _=>.neg 0 (.read 0 (.read .unary))))))
 | .unchanged l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt unchangedCode Label.unchanged .done PaidFractionNegation.getIO PaidFractionNegation.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .neg i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.work (Label.neg i) (afterNeg i) id (fun _ w=>w) (PaidFractionNegation.program l)
 | .done=>.load (fun _=>default) .halt
def state (raw reader value first temp output : Bits) : Slot→Bits
 | .raw=>raw | .work k=>PaidFractionNegation.state [] reader value first temp output k
def initial (b : Bool) (x : Vec) : Config := TM2.init rawSlot (input b x).reverse
def finalState (b : Bool) (x : Vec) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (output b x).reverse
def budget (b : Bool) (x : Vec) := 40000*(1+(input b x).length)^2

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot)
 (hinj : Function.Injective code) (S T : Slot→Bits) (data : K→Bits)
 (hi : ∀ k,T (code k)=data k) (ho : ∀ j,(∀ k,code k≠j)→T j=S j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label)
 (ret : Label) (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v x,get (put v x)=x) (hp : ∀ v x y,put (put v x) y=put v y)
 (hs : ∀ v,put v (get v)=v)
 (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (S T : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ)
 (fee : ℕ) (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ fee)
 (hS : ∀ k,S (code k)=s k) (hT : ∀ k,T (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→T j=S j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l),v,S⟩ ⟨some ret,put v last,T⟩ fee := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
  (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit) hg hp M program hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
 have hf:=frame_eq code hinj S T t hT hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

theorem worker_exec (i : Fin 3) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail out : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
 ⟨some (.neg i (.read 0 (.read .unary))),default,state [] (RedundantGridTable.encode x++tail) [] [] [] out⟩
 ⟨some (afterNeg i),default,state [] tail [] [] [] ((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse++out)⟩
 (10000*(1+(RedundantGridTable.encode x).length+tail.length+out.length)^2) := by
 have e:=PaidSignedMatrix.fields_tail_exec x.num.1 x.num.2 x.den.1 x.den.2 tail out default
 have en:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionNegation.program
  ⟨some (.read 0 (.read .unary)),default,PaidFractionNegation.state [] (RedundantGridTable.encode x++tail) [] [] [] out⟩
  ⟨none,default,PaidFractionNegation.state [] tail [] [] [] ((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse++out)⟩
  (10000*(1+(RedundantGridTable.encode x).length+tail.length+out.length)^2):=by
  simpa only [PaidFractionNegation.input,RedundantGridTable.encode,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.neg,List.append_assoc] using e
 exact lift Slot.work (fun _ _ h=>Slot.work.inj h) (Label.neg i) (afterNeg i)
  id (fun _ w=>w) (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionNegation.program (fun _=>rfl)
  default _ _ _ _ (.read 0 (.read .unary)) default _ en
  (by intro k;rfl) (by intro k;rfl)
  (by intro j hj;cases j with | raw=>rfl | work k=>exact (hj k rfl).elim)

def encodeList (xs : List Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits := xs.flatMap RedundantGridTable.encode
theorem neg_list_exec (xs : List Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (i : Fin 3) (hi:i.val+xs.length=3) (out : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
 ⟨some (.neg i (.read 0 (.read .unary))),default,state [] (encodeList xs) [] [] [] out⟩
 ⟨some .done,default,state [] [] [] [] [] ((encodeList (xs.map Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg)).reverse++out)⟩
 (xs.length*10000*(1+(encodeList xs).length+out.length)^2) := by
 induction xs generalizing i out with
 | nil=>have h:=i.isLt;simp only [List.length_nil,Nat.add_zero] at hi;omega
 | cons x xs ih=>
   have e0:=worker_exec i x (encodeList xs) out
   cases xs with
   | nil=>
     have hil:i.val=2:=by simp only [List.length_cons,List.length_nil] at hi;omega
     simpa only [encodeList,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
      List.append_nil,List.length_cons,List.length_nil,Nat.mul_one,Nat.one_mul,Nat.add_zero,Nat.zero_add,
      afterNeg,show ¬i.val+1<3 by omega,if_neg,dite_false,List.reverse_append,List.reverse_nil,List.nil_append] using e0
   | cons y ys=>
     have hj:i.val+1<3:=by simp only [List.length_cons] at hi;omega
     let j:Fin 3:=⟨i.val+1,hj⟩
     have hnext:j.val+(y::ys).length=3:=by simp only [List.length_cons] at hi ⊢;dsimp [j];omega
     have e1:=ih j hnext ((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse++out)
     have he:(encodeList (y::ys)).length+((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse++out).length=
      (RedundantGridTable.encode x).length+(encodeList (y::ys)).length+out.length:=by
      simp only [List.length_append,List.length_reverse,PaidSignedMatrix.neg_length];omega
     rw [show 1+(encodeList (y::ys)).length+((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse++out).length=
      1+(RedundantGridTable.encode x).length+(encodeList (y::ys)).length+out.length by omega] at e1
     have e0':Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
       ⟨some (.neg i (.read 0 (.read .unary))),default,state [] (RedundantGridTable.encode x++encodeList (y::ys)) [] [] [] out⟩
       ⟨some (.neg j (.read 0 (.read .unary))),default,
       state [] (encodeList (y::ys)) [] [] [] ((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse++out)⟩
       (10000*(1+(RedundantGridTable.encode x).length+(encodeList (y::ys)).length+out.length)^2):=by
      simpa only [afterNeg,dif_pos hj,j] using e0
     have e:=e0'.trans e1
     have hb:10000*(1+(RedundantGridTable.encode x).length+(encodeList (y::ys)).length+out.length)^2+
      (y::ys).length*10000*(1+(RedundantGridTable.encode x).length+(encodeList (y::ys)).length+out.length)^2=
      (x::y::ys).length*10000*(1+(encodeList (x::y::ys)).length+out.length)^2:=by
      simp only [encodeList,List.flatMap_cons,List.length_append,List.length_cons]
      ring
     rw [hb] at e
     simpa only [encodeList,List.flatMap_cons,List.map_cons,List.reverse_append,List.append_assoc] using e

def fractions (x : Vec) : List Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := [x 0,x 1,x 2]
theorem encode_fractions (x : Vec) : encodeList (fractions x)=VectorNormRadiusData.encode x := by
 simp only [fractions,encodeList,List.flatMap_cons,List.flatMap_nil,List.append_nil,VectorNormRadiusData.encode]
theorem encode_negated (x : Vec) : encodeList ((fractions x).map Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg)=output false x := by
 simp only [fractions,encodeList,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
  output,signed,VectorNormRadiusData.encode,Bool.false_eq_true,↓reduceIte]

private theorem startCode_inj : Function.Injective startCode:=by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [startCode]
private theorem unchangedCode_inj : Function.Injective unchangedCode:=by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [unchangedCode]
theorem start_call (word : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot word.reverse)
 ⟨some .inspect,default,state [] word [] [] [] []⟩ (20*(1+word.length)^2):=by
 have hi:(TM2.init rawSlot word.reverse:Config)=⟨some (.start 0),default,state word.reverse [] [] [] [] []⟩:=by
  unfold TM2.init
  congr 1
  funext k;cases k with
  | raw=>simp [state,rawSlot]
  | work k=>cases k <;> simp [state,PaidFractionNegation.state,rawSlot]
 rw [hi]
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word.reverse [] (PaidFractionNegation.getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word.reverse [] (PaidFractionNegation.getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 refine lift startCode startCode_inj Label.start .inspect PaidFractionNegation.getIO PaidFractionNegation.putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default _ _ _ _ 0 none _ ⟨word.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> rfl
 · intro k;fin_cases k <;> rfl
 · intro j hj;cases j with
   | raw=>exact (hj 0 rfl).elim
   | work k=>cases k <;> first | exact (hj 1 rfl).elim | rfl
theorem inspect_call (b : Bool) (word : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .inspect,default,state [] (b::word) [] [] [] []⟩
 ⟨some (if b then .unchanged 0 else .neg 0 (.read 0 (.read .unary))),default,state [] word [] [] [] []⟩
 (20*(1+(b::word).length)^2):=by
 refine ⟨1,?_,?_⟩
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,TM2.stepAux,state,PaidFractionNegation.state,PaidFractionNegation.getIO,PaidFractionNegation.putIO]
   all_goals funext j;cases j with | raw=>rfl | work k=>cases k <;> rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,PaidFractionNegation.state,PaidFractionNegation.getIO,PaidFractionNegation.putIO]
   nlinarith only [Nat.zero_le word.length,Nat.zero_le (word.length^2)]
theorem unchanged_call (word : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.unchanged 0),default,state [] word [] [] [] []⟩
 ⟨some .done,default,state [] [] [] [] [] word.reverse⟩ (20*(1+word.length)^2):=by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] (PaidFractionNegation.getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] (PaidFractionNegation.getIO default)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 refine lift unchangedCode unchangedCode_inj Label.unchanged .done PaidFractionNegation.getIO PaidFractionNegation.putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default _ _ _ _ 0 none _ ⟨word.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> rfl
 · intro k;fin_cases k <;> rfl
 · intro j hj;cases j with
   | raw=>rfl
   | work k=>cases k <;> first | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim | rfl

private theorem clean_state (word : Bits) :
 state [] [] [] [] [] word=Function.update (fun _=>[]) outputSlot word:=by
 funext j
 cases j with
 | raw=>simp [state,outputSlot]
 | work k=>cases k <;> simp [state,PaidFractionNegation.state,outputSlot]

theorem tail_exec (b : Bool) (x : Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
 ⟨some (if b then .unchanged 0 else .neg 0 (.read 0 (.read .unary))),default,state [] (VectorNormRadiusData.encode x) [] [] [] []⟩
 ⟨none,default,finalState b x⟩ (30001*(1+(VectorNormRadiusData.encode x).length)^2):=by
 cases b with
 | true=>
   have e:=unchanged_call (VectorNormRadiusData.encode x)
   have d:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,state [] [] [] [] [] (VectorNormRadiusData.encode x).reverse⟩
    ⟨none,default,state [] [] [] [] [] (VectorNormRadiusData.encode x).reverse⟩ 1:=⟨1,rfl,le_rfl⟩
   have ee:=e.trans d
   rw [clean_state] at ee
   have h1:1≤(1+(VectorNormRadiusData.encode x).length)^2:=Nat.one_le_pow 2 _ (by omega)
   have ef:=ee.mono (show 20*(1+(VectorNormRadiusData.encode x).length)^2+1 ≤
    30001*(1+(VectorNormRadiusData.encode x).length)^2 by omega)
   have hsigned : SingletonSignedVectorData.signed true x = x := by
    funext i
    rfl
   simpa only [finalState,SingletonSignedVectorData.output,hsigned,ite_true] using ef
 | false=>
   have en:=neg_list_exec (fractions x) 0 (by rfl) []
   have hn:(fractions x).length=3:=rfl
   simp only [hn,encode_fractions,encode_negated,List.length_nil,Nat.add_zero,List.append_nil] at en
   have d:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some .done,default,state [] [] [] [] [] (output false x).reverse⟩
    ⟨none,default,state [] [] [] [] [] (output false x).reverse⟩ 1:=⟨1,rfl,le_rfl⟩
   have ee:=en.trans d
   rw [clean_state] at ee
   apply ee.mono
   have h1:1≤(1+(VectorNormRadiusData.encode x).length)^2:=Nat.one_le_pow 2 _ (by omega)
   omega

theorem source_exec (b : Bool) (x : Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial b x) ⟨none,default,finalState b x⟩ (budget b x):=by
 have e0:=start_call (input b x)
 have e1:=inspect_call b (VectorNormRadiusData.encode x)
 have e2:=tail_exec b x
 have e:=(e0.trans e1).trans e2
 apply e.mono
 have hp:=Nat.pow_le_pow_left (show 1+(VectorNormRadiusData.encode x).length≤1+(input b x).length by
  simp only [input,List.length_append,List.length_singleton];omega) 2
 unfold budget
 change 20*(1+(input b x).length)^2+20*(1+(input b x).length)^2+
  30001*(1+(VectorNormRadiusData.encode x).length)^2≤40000*(1+(input b x).length)^2
 omega

theorem output_only (b : Bool) (x : Vec) :
 finalState b x outputSlot=(output b x).reverse:=by simp [finalState]

/-- One fixed raw machine implements both singleton bit branches. -/
theorem raw_signed :
 ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<c ∧
 ∀ (b : Bool) (x : Vec), Runs M (input b x) (output b x)
 (c*(1+(input b x).length)^2) (c*(1+(input b x).length)^2):=by
 obtain ⟨q,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
 refine ⟨q,40002*C,M,Nat.mul_pos (by decide) hC,?_⟩
 intro b x
 obtain ⟨ticks,hr,hcost⟩:=source_exec b x
 have he:=hM (input b x) (output b x) ticks default hr
 have ho:1+(output b x).length≤1+(input b x).length:=by
  rw [SingletonSignedVectorData.output_length]
  simp only [input,List.length_append,List.length_singleton]
  omega
 have ho2:=Nat.pow_le_pow_left ho 2
 have hb:(1+(input b x).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (initial b x)+(1+(output b x).length)^2≤
  40002*(1+(input b x).length)^2:=by
  unfold budget at hcost
  omega
 have hm:=Nat.mul_le_mul_left C hb
 have hc:C*(40002*(1+(input b x).length)^2)=40002*C*(1+(input b x).length)^2:=by ring
 exact runs_mono he (hm.trans_eq hc) (hm.trans_eq hc)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonSignedVector
