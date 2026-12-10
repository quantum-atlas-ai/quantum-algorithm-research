import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixCodec
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionNegation
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Runtime sign selection on the original 32-natural-field matrix codec.
A true bit enters eight fixed four-field controls sharing one reader and one
first/temporary/output workspace. The source-copy entry of fraction negation
is never executed. A false bit physically transfers the original matrix tail. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSignedMatrix
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Matrix := MatrixCodec.Matrix
inductive Slot where | raw | work (k : PaidFractionNegation.Slot)
 deriving DecidableEq,Fintype
inductive Label where
 | start (l : Fin 1) | inspect | unchanged (l : Fin 1)
 | neg (i : Fin 8) (l : PaidFractionNegation.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := PaidFractionNegation.Local
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .work .output
def startCode : Fin 2→Slot | 0=>.raw | _=>.work .reader
def unchangedCode : Fin 2→Slot | 0=>.work .reader | _=>.work .output
def afterNeg (i : Fin 8) : Label :=
 if h:i.val+1<8 then .neg ⟨i.val+1,h⟩ (.read 0 (.read .unary)) else .done
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .start l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start .inspect PaidFractionNegation.getIO PaidFractionNegation.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .inspect=>.pop (.work .reader) PaidFractionNegation.putIO
    (.branch (fun v=>(PaidFractionNegation.getIO v).getD false)
      (.load (fun _=>default) (.goto (fun _=>.neg 0 (.read 0 (.read .unary)))))
      (.load (fun _=>default) (.goto (fun _=>.unchanged 0))))
 | .unchanged l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt unchangedCode Label.unchanged .done PaidFractionNegation.getIO PaidFractionNegation.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .neg i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.work (Label.neg i) (afterNeg i) id (fun _ w=>w) (PaidFractionNegation.program l)
 | .done=>.load (fun _=>default) .halt
def state (raw reader value first temp output : Bits) : Slot→Bits
 | .raw=>raw | .work k=>PaidFractionNegation.state [] reader value first temp output k
def input (b : Bool) (A : Matrix) : Bits := [b]++MatrixCodec.encode A
def initial (b : Bool) (A : Matrix) : Config := TM2.init rawSlot (input b A).reverse
def finalState (b : Bool) (A : Matrix) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (MatrixCodec.encode (RedundantPellSelection.signed b A)).reverse
def budget (b : Bool) (A : Matrix) := 100000*(1+(input b A).length)^2

private theorem read_fee (r a b L : ℕ) (h:r+a+b≤L) :
 500*(1+r+a+b)^2≤500*(1+L)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
private theorem drain_fee {m L : ℕ} (h:m≤L) : m^2+3*m+3≤10*(1+L)^2:=by
 have hs:=Nat.pow_le_pow_left h 2
 nlinarith only [h,hs]
private theorem transfer_fee {m t L : ℕ} (h:m+t≤L) :
 m*(2*(m+t)+5)+3≤20*(1+L)^2:=by
 have hm:m≤L:=by omega
 have hp:=Nat.mul_le_mul hm (show 2*(m+t)+5≤2*L+5 by omega)
 nlinarith only [hp]

/-- Read one actual four-field prefix, leaving the rest of the matrix reader
untouched and adding its original negated fields to the actual output stack. -/
theorem fields_tail_exec (p n r s : ℕ) (tail out : Bits) (v : Local) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionNegation.program
 ⟨some (.read 0 (.read .unary)),v,PaidFractionNegation.state [] (PaidFractionNegation.input p n r s++tail) [] [] [] out⟩
 ⟨none,default,PaidFractionNegation.state [] tail [] [] [] ((PaidFractionNegation.input n p r s).reverse++out)⟩
 (10000*(1+(PaidFractionNegation.input p n r s).length+tail.length+out.length)^2) := by
 let L:=(PaidFractionNegation.input p n r s).length+tail.length+out.length
 have hlen:L=(natBits p).length+(natBits n).length+(natBits r).length+(natBits s).length+tail.length+out.length := by
  simp [L,PaidFractionNegation.input,List.length_append]; omega
 have er0:=(PaidFractionNegation.read_call 0 p [] (natBits n++natBits r++natBits s++tail) [] out v).mono
  (read_fee _ _ _ L (by simp only [List.length_append,List.length_nil]; omega))
 have ed0:=(PaidFractionNegation.drain_call 0 [] (natBits n++natBits r++natBits s++tail) p.bits (natBits p).reverse out (PaidFractionNegation.readLast p)).mono
  (drain_fee (show p.bits.length≤L by simp only [natBits_length] at hlen; omega))
 have er1:=(PaidFractionNegation.read_call 1 n [] (natBits r++natBits s++tail) (natBits p).reverse out (PaidFractionNegation.readLast p)).mono
  (read_fee _ _ _ L (by simp only [List.length_append,List.length_reverse]; omega))
 have ed1:=(PaidFractionNegation.drain_call 1 [] (natBits r++natBits s++tail) n.bits (natBits p).reverse ((natBits n).reverse++out) (PaidFractionNegation.readLast n)).mono
  (drain_fee (show n.bits.length≤L by simp only [natBits_length] at hlen; omega))
 have ej1:=(PaidFractionNegation.join1_call [] (natBits r++natBits s++tail) (natBits p) ((natBits n).reverse++out) (PaidFractionNegation.readLast n)).mono
  (by simpa only [Nat.add_zero] using transfer_fee (show (natBits p).length+0≤L by omega))
 have ej2:=(PaidFractionNegation.join2_call [] (natBits r++natBits s++tail) (natBits p) ((natBits n).reverse++out) (PaidFractionNegation.readLast n)).mono
  (transfer_fee (show (natBits p).length+((natBits n).reverse++out).length≤L by simp only [List.length_reverse,List.length_append]; omega))
 let out2:=(natBits n++natBits p).reverse++out
 have er2:=(PaidFractionNegation.read_call 2 r [] (natBits s++tail) [] out2 (PaidFractionNegation.readLast n)).mono
  (read_fee _ _ _ L (by simp only [out2,List.length_append,List.length_reverse,List.length_nil]; omega))
 let out3:=(natBits n++natBits p++natBits r).reverse++out
 have ed2:=(PaidFractionNegation.drain_call 2 [] (natBits s++tail) r.bits [] out3 (PaidFractionNegation.readLast r)).mono
  (drain_fee (show r.bits.length≤L by simp only [natBits_length] at hlen; omega))
 have er3:=(PaidFractionNegation.read_call 3 s [] tail [] out3 (PaidFractionNegation.readLast r)).mono
  (read_fee _ _ _ L (by simp only [out3,List.length_append,List.length_reverse,List.length_nil]; omega))
 have ed3:=(PaidFractionNegation.drain_call 3 [] tail s.bits [] ((PaidFractionNegation.input n p r s).reverse++out) (PaidFractionNegation.readLast s)).mono
  (drain_fee (show s.bits.length≤L by simp only [natBits_length] at hlen; omega))
 have done:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionNegation.program
  ⟨some .done,PaidFractionNegation.putIO (PaidFractionNegation.readLast s) none,PaidFractionNegation.state [] tail [] [] [] ((PaidFractionNegation.input n p r s).reverse++out)⟩
  ⟨none,default,PaidFractionNegation.state [] tail [] [] [] ((PaidFractionNegation.input n p r s).reverse++out)⟩ 1:=⟨1,rfl,le_rfl⟩
 simp [PaidFractionNegation.input,out2,out3,List.reverse_append,List.append_assoc] at er0 ed0 er1 ed1 ej1 ej2 er2 ed2 er3 ed3 done ⊢
 have e:=(((((((((er0.trans ed0).trans er1).trans ed1).trans ej1).trans ej2).trans er2).trans ed2).trans er3).trans ed3).trans done
 apply e.mono
 have hpos:0<(1+L)^2:=by positivity
 simp only [L,PaidFractionNegation.input,List.length_append,Nat.add_assoc] at hpos ⊢
 omega

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases h : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := h
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label)
    (ret : Label) (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ)
    (fee : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ fee)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ fee := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hC.trans_le hc


theorem worker_exec (i : Fin 8) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail out : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
 ⟨some (.neg i (.read 0 (.read .unary))),default,state [] (RedundantGridTable.encode x++tail) [] [] [] out⟩
 ⟨some (afterNeg i),default,state [] tail [] [] [] ((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse++out)⟩
 (10000*(1+(RedundantGridTable.encode x).length+tail.length+out.length)^2) := by
 have e:=fields_tail_exec x.num.1 x.num.2 x.den.1 x.den.2 tail out default
 have en:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionNegation.program
  ⟨some (.read 0 (.read .unary)),default,PaidFractionNegation.state [] (RedundantGridTable.encode x++tail) [] [] [] out⟩
  ⟨none,default,PaidFractionNegation.state [] tail [] [] [] ((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse++out)⟩
  (10000*(1+(RedundantGridTable.encode x).length+tail.length+out.length)^2):=by
  simpa only [PaidFractionNegation.input,RedundantGridTable.encode,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.neg,List.append_assoc] using e
 exact lift Slot.work (fun _ _ h=>Slot.work.inj h) (Label.neg i) (afterNeg i)
  id (fun _ w=>w) (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionNegation.program (fun _=>rfl)
  default _ _ _ _ (.read 0 (.read .unary)) default _ en
  (by intro k; rfl) (by intro k; rfl)
  (by intro j hj; cases j with
    | raw=>rfl
    | work k=>exact (hj k rfl).elim)

def encodeList (xs : List Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits := xs.flatMap RedundantGridTable.encode
theorem neg_length (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).length=(RedundantGridTable.encode x).length:=by
 simp only [RedundantGridTable.encode,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.neg,List.length_append]
 omega
theorem neg_list_exec (xs : List Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (i : Fin 8) (hi:i.val+xs.length=8) (out : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
 ⟨some (.neg i (.read 0 (.read .unary))),default,state [] (encodeList xs) [] [] [] out⟩
 ⟨some .done,default,state [] [] [] [] [] ((encodeList (xs.map Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg)).reverse++out)⟩
 (xs.length*10000*(1+(encodeList xs).length+out.length)^2) := by
 induction xs generalizing i out with
 | nil=>have h:=i.isLt; simp only [List.length_nil,Nat.add_zero] at hi; omega
 | cons x xs ih=>
   have e0:=worker_exec i x (encodeList xs) out
   cases xs with
   | nil=>
     have hil:i.val=7:=by simp only [List.length_cons,List.length_nil] at hi; omega
     simpa only [encodeList,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
      List.append_nil,List.length_cons,List.length_nil,Nat.mul_one,Nat.one_mul,Nat.add_zero,Nat.zero_add,
      afterNeg,show ¬i.val+1<8 by omega,if_neg,dite_false,List.reverse_append,List.reverse_nil,List.nil_append] using e0
   | cons y ys=>
     have hj:i.val+1<8:=by simp only [List.length_cons] at hi; omega
     let j:Fin 8:=⟨i.val+1,hj⟩
     have hnext:j.val+(y::ys).length=8:=by simp only [List.length_cons] at hi ⊢; dsimp [j]; omega
     have e1:=ih j hnext ((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse++out)
     have he:(encodeList (y::ys)).length+((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse++out).length=
      (RedundantGridTable.encode x).length+(encodeList (y::ys)).length+out.length:=by
      simp only [List.length_append,List.length_reverse,neg_length]; omega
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

def fractions (A : Matrix) : List Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
 [(A 0 0).1,(A 0 0).2,(A 0 1).1,(A 0 1).2,(A 1 0).1,(A 1 0).2,(A 1 1).1,(A 1 1).2]
theorem encode_fractions (A : Matrix) : encodeList (fractions A)=MatrixCodec.encode A:=by
 simp only [fractions,encodeList,List.flatMap_cons,List.flatMap_nil,List.append_nil,
  MatrixCodec.encode,GaussianCodec.encode,List.append_assoc]
theorem encode_signed (A : Matrix) :
 encodeList ((fractions A).map Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg)=MatrixCodec.encode (RedundantPellSelection.signed true A):=by
 simp only [fractions,encodeList,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
  MatrixCodec.encode,GaussianCodec.encode,RedundantPellSelection.signed,RedundantGridTable.negate,ite_true,List.append_assoc]

private theorem startCode_inj : Function.Injective startCode:=by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [startCode]
private theorem unchangedCode_inj : Function.Injective unchangedCode:=by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [unchangedCode]
theorem start_call (word : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot word.reverse)
 ⟨some .inspect,default,state [] word [] [] [] []⟩ (20*(1+word.length)^2):=by
 have hi:(TM2.init rawSlot word.reverse:Config)=⟨some (.start 0),default,state word.reverse [] [] [] [] []⟩:=by
  unfold TM2.init
  congr 1
  funext k; cases k with
  | raw=>simp [state,rawSlot]
  | work k=>cases k <;> simp [state,PaidFractionNegation.state,rawSlot]
 rw [hi]
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word.reverse [] (PaidFractionNegation.getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word.reverse [] (PaidFractionNegation.getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 refine lift startCode startCode_inj Label.start .inspect PaidFractionNegation.getIO PaidFractionNegation.putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default _ _ _ _ 0 none _ ⟨word.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro j hj; cases j with
   | raw=>exact (hj 0 rfl).elim
   | work k=>cases k <;> first | exact (hj 1 rfl).elim | rfl
theorem inspect_call (b : Bool) (word : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .inspect,default,state [] (b::word) [] [] [] []⟩
 ⟨some (if b then .neg 0 (.read 0 (.read .unary)) else .unchanged 0),default,state [] word [] [] [] []⟩
 (20*(1+(b::word).length)^2):=by
 refine ⟨1,?_,?_⟩
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,TM2.stepAux,state,PaidFractionNegation.state,PaidFractionNegation.getIO,PaidFractionNegation.putIO]
   all_goals
    funext j
    cases j with
    | raw=>rfl
    | work k=>cases k <;> rfl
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
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro j hj; cases j with
   | raw=>rfl
   | work k=>cases k <;> first | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim | rfl


theorem encodeList_neg_length (xs : List Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (encodeList (xs.map Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg)).length=(encodeList xs).length:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>simp only [encodeList,List.map_cons,List.flatMap_cons,List.length_append,neg_length] at ih ⊢; omega
theorem signed_length (b : Bool) (A : Matrix) :
 (MatrixCodec.encode (RedundantPellSelection.signed b A)).length=(MatrixCodec.encode A).length:=by
 cases b with
 | false=>rfl
 | true=>rw [←encode_signed,←encode_fractions]; exact encodeList_neg_length (fractions A)

private theorem clean_state (word : Bits) :
 state [] [] [] [] [] word=Function.update (fun _=>[]) outputSlot word:=by
 funext j
 cases j with
 | raw=>simp [state,outputSlot]
 | work k=>cases k <;> simp [state,PaidFractionNegation.state,outputSlot]

theorem tail_exec (b : Bool) (A : Matrix) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
 ⟨some (if b then .neg 0 (.read 0 (.read .unary)) else .unchanged 0),default,state [] (MatrixCodec.encode A) [] [] [] []⟩
 ⟨none,default,finalState b A⟩ (80001*(1+(MatrixCodec.encode A).length)^2):=by
 cases b with
 | false=>
   have e:=unchanged_call (MatrixCodec.encode A)
   have d:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,state [] [] [] [] [] (MatrixCodec.encode A).reverse⟩
    ⟨none,default,state [] [] [] [] [] (MatrixCodec.encode A).reverse⟩ 1:=⟨1,rfl,le_rfl⟩
   have ee:=e.trans d
   rw [clean_state] at ee
   apply ee.mono
   have h1:1≤(1+(MatrixCodec.encode A).length)^2:=Nat.one_le_pow 2 _ (by omega)
   omega
 | true=>
   have en:=neg_list_exec (fractions A) 0 (by rfl) []
   have hn:(fractions A).length=8:=rfl
   simp only [hn,encode_fractions,encode_signed,List.length_nil,Nat.add_zero,List.append_nil] at en
   have d:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some .done,default,state [] [] [] [] [] (MatrixCodec.encode (RedundantPellSelection.signed true A)).reverse⟩
    ⟨none,default,state [] [] [] [] [] (MatrixCodec.encode (RedundantPellSelection.signed true A)).reverse⟩ 1:=⟨1,rfl,le_rfl⟩
   have ee:=en.trans d
   rw [clean_state] at ee
   apply ee.mono
   have h1:1≤(1+(MatrixCodec.encode A).length)^2:=Nat.one_le_pow 2 _ (by omega)
   omega

theorem source_exec (b : Bool) (A : Matrix) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial b A) ⟨none,default,finalState b A⟩ (budget b A):=by
 have e0:=start_call (input b A)
 have e1:=inspect_call b (MatrixCodec.encode A)
 have e2:=tail_exec b A
 have e:= (e0.trans e1).trans e2
 apply e.mono
 have hp:=Nat.pow_le_pow_left (show 1+(MatrixCodec.encode A).length≤1+(input b A).length by
  simp only [input,List.length_append,List.length_singleton]; omega) 2
 unfold budget
 change 20*(1+(input b A).length)^2+20*(1+(input b A).length)^2+
  80001*(1+(MatrixCodec.encode A).length)^2≤100000*(1+(input b A).length)^2
 omega
theorem output (b : Bool) (A : Matrix) :
 finalState b A outputSlot=(MatrixCodec.encode (RedundantPellSelection.signed b A)).reverse:=by simp [finalState]

/-- Both runtime signs use the same fixed clean raw machine. -/
theorem raw_signed :
 ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<c ∧
 ∀ (b : Bool) (A : Matrix),
 Runs M ([b]++MatrixCodec.encode A) (MatrixCodec.encode (RedundantPellSelection.signed b A))
 (c*(1+([b]++MatrixCodec.encode A).length)^2) (c*(1+([b]++MatrixCodec.encode A).length)^2):=by
 obtain ⟨q,M,C,hC,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program rawSlot outputSlot
 refine ⟨q,100002*C,M,Nat.mul_pos (by decide) hC,?_⟩
 intro b A
 obtain ⟨ticks,hr,hcost⟩:=source_exec b A
 have he:=hM (input b A) (MatrixCodec.encode (RedundantPellSelection.signed b A)) ticks default hr
 have ho:1+(MatrixCodec.encode (RedundantPellSelection.signed b A)).length≤1+(input b A).length:=by
  rw [signed_length]
  simp only [input,List.length_append,List.length_singleton]
  omega
 have ho2:=Nat.pow_le_pow_left ho 2
 have hb:(1+(input b A).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (initial b A)+
  (1+(MatrixCodec.encode (RedundantPellSelection.signed b A)).length)^2≤
  100002*(1+(input b A).length)^2:=by
  unfold budget at hcost
  omega
 have hm:=Nat.mul_le_mul_left C hb
 have hc:C*(100002*(1+(input b A).length)^2)=100002*C*(1+(input b A).length)^2:=by ring
 exact runs_mono he (hm.trans_eq hc) (hm.trans_eq hc)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSignedMatrix
