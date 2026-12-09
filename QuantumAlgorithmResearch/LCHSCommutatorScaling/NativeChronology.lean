import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeChronologyModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordResources
import Qatlib.Concepts.QueryComplexity.DegreeMethod.BitWordNaturalExecution
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.QueryComplexity.DegreeMethod.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Complete paid whole-record reversal for the frozen native stream. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeChronology.Parser
open Turing



/-- Only proof-side layout notation; the machine never loads this function. -/
def content (reader header value scratch records output : Bits) : Bank → Bits
  | .reader => reader | .header => header | .value => value
  | .scratch => scratch | .records => records | .output => output
  | _ => []

private theorem frame_eq {K : Type} [DecidableEq K]
    (code : K → Bank) (saved target : Bank → Bits) (data : K → Bits)
    (hinj : Function.Injective code)
    (hat : ∀ k,target (code k)=data k)
    (hout : ∀ bank,(∀ k,code k≠bank) → target bank=saved bank) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code saved data=target := by
  classical
  funext bank
  by_cases hh : ∃ k,code k=bank
  · obtain ⟨k,rfl⟩ := hh
    exact (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code saved data hinj k).trans (hat k).symm
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame,dif_neg hh]
    exact (hout bank (fun k he => hh ⟨k,he⟩)).symm

private theorem call_run {K Δ CalleeLocal : Type} [DecidableEq K]
    (code : K → Bank) (label : Δ → Label) (returnTo : Label)
    (get : Local → CalleeLocal) (put : Local → CalleeLocal → Local)
    (hinj : Function.Injective code)
    (hget : ∀ v s,get (put v s)=s)
    (hput : ∀ v s t,put (put v s) t=put v t)
    (hself : ∀ v,put v (get v)=v)
    (callee : Δ → TM2.Stmt (fun _ : K => Bool) Δ CalleeLocal)
    (hcode : ∀ l,program (label l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code label returnTo get put (callee l))
    (l : Δ) (v : Local) (S : Bank → Bits) (ticks : ℕ)
    (last : TM2.Cfg (fun _ : K => Bool) Δ CalleeLocal)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun callee ticks
      ⟨some l,get v,fun k => S (code k)⟩=some last) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (label l),v,S⟩ =
      some (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg label returnTo put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) v last) := by
  have hs : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S (fun k => S (code k))=S :=
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S _ hinj (fun _ => rfl)
  obtain ⟨hN,_⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code label returnTo get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hget hput callee program hcode v ticks _ _ hr
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hself] using hN

private theorem content_update_value (r h v s b o x : Bits) :
    Function.update (content r h v s b o) .value x=content r h x s b o := by
  funext bank; cases bank <;> simp [content]

private theorem drain_call (bank : Bank) (label : Fin 1 → Label) (ret : Label)
    (hcode : ∀ l,program (label l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode bank) label ret
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l))
    (S : Bank → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((S bank).length+1) ⟨some (label 0),v,S⟩ =
      some ⟨some ret,putIO v none,Function.update S bank []⟩ := by
  have hi : Function.Injective (drainCode bank) := by
    intro a b _; exact Subsingleton.elim a b
  have hsel : (fun k => S (drainCode bank k))=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (S bank) := rfl
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (S bank) (getIO v)
  rw [←hsel] at hr
  have hh := call_run (drainCode bank) label ret getIO putIO hi
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram hcode 0 v S ((S bank).length+1) _ hr
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (drainCode bank) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []) =
      Function.update S bank [] := by
    apply frame_eq _ _ _ _ hi
    · intro k; simp [drainCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
    · intro b hb
      have hne : b≠bank := fun he => hb 0 (by simpa [drainCode] using he.symm)
      simp [hne]
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none,hf] using hh

private def readLocal (n : ℕ) (v : Local) : Local :=
  putRead v ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)

private theorem read_content (isHeader : Bool)
    (label : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label → Label) (ret : Label)
    (hcode : ∀ l,program (label l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode isHeader) label ret
      getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l))
    (n : ℕ) (tail header scratch records output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (7*n.bits.length+10)
      ⟨some (label (.read .unary)),v,
        content (natBits n++tail) header [] scratch records output⟩ =
      some ⟨some ret,readLocal n v,
        content tail
          (if isHeader then (natBits n).reverse++header else header) n.bits
          (if isHeader then scratch else (natBits n).reverse++scratch)
          records output⟩ := by
  have hi : Function.Injective (readCode isHeader) := by
    intro a b hh
    cases isHeader <;> cases a <;> cases b <;> simp_all [readCode]
  let S := content (natBits n++tail) header [] scratch records output
  let out := if isHeader then header else scratch
  have hsel : (fun k => S (readCode isHeader k))=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store (natBits n++tail) [] [] [] [] out := by
    funext k; cases isHeader <;> cases k <;> rfl
  have hr := Qatlib.Concepts.QueryComplexity.DegreeMethod.NatReadEmit.canonical_execution_exact n tail out (getRead v)
  rw [←hsel] at hr
  have hh := call_run (readCode isHeader) label ret getRead putRead hi
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program hcode (.read .unary) v S (7*n.bits.length+10) _ hr
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (readCode isHeader) S
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store tail [] [] n.bits [] ((natBits n).reverse++out)) =
      content tail
        (if isHeader then (natBits n).reverse++header else header) n.bits
        (if isHeader then scratch else (natBits n).reverse++scratch)
        records output := by
    apply frame_eq _ _ _ _ hi
    · intro k; cases isHeader <;> cases k <;> rfl
    · intro bank hb
      cases isHeader <;> cases bank
      all_goals first | rfl |
        exact False.elim (hb .reader rfl) |
        exact False.elim (hb .value rfl) |
        exact False.elim (hb .output rfl)
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none,hf,readLocal] using hh

private theorem transfer_call (source dest : Bank) (hne : source≠dest)
    (label : Fin 1 → Label) (ret : Label)
    (hcode : ∀ l,program (label l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt ![source,dest] label ret
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l))
    (S : Bank → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((S source).length+1) ⟨some (label 0),v,S⟩ =
      some ⟨some ret,putIO v none,
        Function.update (Function.update S source []) dest
          ((S source).reverse++S dest)⟩ := by
  let code : Fin 2 → Bank := ![source,dest]
  have hi : Function.Injective code := by
    intro a b hh
    fin_cases a <;> fin_cases b <;> simp_all [code]
  have hsel : (fun k => S (code k))=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (S source) (S dest) := by
    funext k; fin_cases k <;> rfl
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run (S source) (S dest) (getIO v)
  rw [←hsel] at hr
  have hh := call_run code label ret getIO putIO hi
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram hcode 0 v S ((S source).length+1) _ hr
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] ((S source).reverse++S dest)) =
      Function.update (Function.update S source []) dest
        ((S source).reverse++S dest) := by
    apply frame_eq _ _ _ _ hi
    · intro k; fin_cases k <;> simp [code,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair,hne]
    · intro bank hb
      have hs : bank≠source := fun he => hb 0 (by simpa [code] using he.symm)
      have hd : bank≠dest := fun he => hb 1 (by simpa [code] using he.symm)
      simp [hs,hd]
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_none,Option.getD_none,hf] using hh

private def tagBits (tag : Fin 13) : Bits :=
  ![[],[true],[false,true],[true,true],[false,false,true],[true,false,true],
    [false,true,true],[true,true,true],[false,false,false,true],[true,false,false,true],
    [false,true,false,true],[true,true,false,true],[false,false,true,true]] tag

private theorem tagBits_eq (tag : Fin 13) : tag.val.bits=tagBits tag := by
  fin_cases tag <;> decide

private theorem tag_execution (tag : Fin 13)
    (reader header scratch records output : Bits) (v : Local) (hv : v.tag=0) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (tag.val.bits.length+1)
      ⟨some (.tag 0),v,content reader header tag.val.bits scratch records output⟩ =
      some ⟨some .dispatch,
        {v with io:=none,tag:=⟨tag.val,by omega⟩},
        content reader header [] scratch records output⟩ := by
  rw [tagBits_eq]
  fin_cases tag <;>
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,TM2.stepAux,program,content,
      addTagBit,hv,tagBits]
  all_goals funext bank; cases bank <;> rfl

private def fieldsBytes (values : List ℕ) : Bits := values.flatMap natBits
private def fieldsTicks (values : List ℕ) : ℕ :=
  (values.map (fun n => 8*n.bits.length+12)).sum

private theorem fields_ticks_le (values : List ℕ) :
    fieldsTicks values ≤ 12*(fieldsBytes values).length := by
  induction values with
  | nil => simp [fieldsTicks,fieldsBytes]
  | cons n values ih =>
    simp only [fieldsTicks,List.map_cons,List.sum_cons] at *
    simp only [fieldsBytes,List.flatMap_cons,List.length_append,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length] at *
    omega

private theorem field_execution (values : List ℕ) (more : Fin 5)
    (hlen : values.length=more.val+1)
    (tail header scratch records output : Bits) (v : Local) :
    ∃ w : Local,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (fieldsTicks values)
        ⟨some (.field more (.read .unary)),v,
          content (fieldsBytes values++tail) header [] scratch records output⟩ =
        some ⟨some (.commit 0),w,
          content tail header [] ((fieldsBytes values).reverse++scratch) records output⟩ := by
  induction values generalizing more scratch v with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons n values ih =>
    let v₁ := readLocal n v
    let v₂ := putIO v₁ none
    let scratch₁ := (natBits n).reverse++scratch
    have hR := read_content false (Label.field more) (.fieldDone more)
      (fun _ => rfl) n (fieldsBytes values++tail) header scratch records output v
    simp only [Bool.false_eq_true,if_false] at hR
    have hB : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
        ⟨some (.fieldDone more),v₁,
          content (fieldsBytes values++tail) header n.bits scratch₁ records output⟩ =
        some ⟨some (.fieldValue more 0),v₁,
          content (fieldsBytes values++tail) header n.bits scratch₁ records output⟩ := by
      rfl
    have hD := drain_call .value (Label.fieldValue more) (afterField more)
      (fun _ => rfl)
      (content (fieldsBytes values++tail) header n.bits scratch₁ records output) v₁
    simp only [content,content_update_value] at hD
    have hHead : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (8*n.bits.length+12)
        ⟨some (.field more (.read .unary)),v,
          content (fieldsBytes (n::values)++tail) header [] scratch records output⟩ =
        some ⟨some (afterField more),v₂,
          content (fieldsBytes values++tail) header [] scratch₁ records output⟩ := by
      have hh : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program
          ((7*n.bits.length+10)+1+(n.bits.length+1))
          ⟨some (.field more (.read .unary)),v,
            content (natBits n++(fieldsBytes values++tail)) header [] scratch records output⟩ =
          some ⟨some (afterField more),v₂,
            content (fieldsBytes values++tail) header [] scratch₁ records output⟩ := by
        rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hR,Option.bind_some,hB,
          Option.bind_some,hD]
      simpa only [show (7*n.bits.length+10)+1+(n.bits.length+1)=8*n.bits.length+12 by omega,
        fieldsBytes,List.flatMap_cons,List.append_assoc] using hh
    cases values with
    | nil =>
      have hm : more.val=0 := by simp only [List.length_cons,List.length_nil] at hlen; omega
      refine ⟨v₂,?_⟩
      simpa only [fieldsTicks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Nat.add_zero,afterField,dif_pos hm,fieldsBytes,List.flatMap_nil,List.append_nil,
        List.nil_append,List.flatMap_cons,List.reverse_append,List.reverse_nil] using hHead
    | cons n' values =>
      have hm : more.val≠0 := by simp only [List.length_cons] at hlen; omega
      let next : Fin 5 := ⟨more.val-1,by have hh:=more.isLt; omega⟩
      have hnext : (n'::values).length=next.val+1 := by
        simp only [List.length_cons] at hlen ⊢
        dsimp [next]
        omega
      obtain ⟨w,hTail⟩ := ih next hnext scratch₁ v₂
      refine ⟨w,?_⟩
      simp only [afterField,dif_neg hm] at hHead
      rw [show fieldsTicks (n::n'::values)=
        (8*n.bits.length+12)+fieldsTicks (n'::values) by rfl,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hHead,Option.bind_some]
      simpa only [fieldsBytes,List.flatMap_cons,List.reverse_append,List.append_assoc,
        scratch₁] using hTail

private def argsEntry (args : List ℕ) (h : args.length≤5) : Label :=
  if hz : args=[] then .commit 0 else
    .field ⟨args.length-1,by have hh : 0<args.length := List.length_pos_iff.mpr hz; omega⟩
      (.read .unary)

private theorem args_execution (args : List ℕ) (hlen : args.length≤5)
    (tail header scratch records output : Bits) (v : Local) :
    ∃ w : Local,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (fieldsTicks args)
        ⟨some (argsEntry args hlen),v,
          content (fieldsBytes args++tail) header [] scratch records output⟩ =
        some ⟨some (.commit 0),w,
          content tail header [] ((fieldsBytes args).reverse++scratch) records output⟩ := by
  cases args with
  | nil => exact ⟨v,rfl⟩
  | cons n args =>
    exact field_execution (n::args)
      ⟨(n::args).length-1,by simp only [List.length_cons] at hlen ⊢; omega⟩
      (by simp only [List.length_cons]; omega) tail header scratch records output v

private theorem record_fields_execution (tag : Fin 13) (htag : tag.val≠0)
    (args : List ℕ) (hlen : args.length≤5)
    (hd : dispatchLabel ⟨tag.val,by omega⟩=argsEntry args hlen)
    (tail header records output : Bits) (v : Local) :
    ∃ ticks w,
      ticks≤14*(fieldsBytes (tag.val::args)).length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.readTag (.read .unary)),v,
          content (fieldsBytes (tag.val::args)++tail) header [] [] records output⟩ =
        some ⟨some (.readTag (.read .unary)),w,
          content tail header [] [] (fieldsBytes (tag.val::args)++records) output⟩ := by
  let v₁ := readLocal tag.val v
  let v₂ : Local := {v₁ with tag:=0}
  let v₃ : Local := {v₂ with io:=none,tag:=⟨tag.val,by omega⟩}
  let scratch := (natBits tag.val).reverse
  have hR := read_content false Label.readTag .tagReady (fun _ => rfl)
    tag.val (fieldsBytes args++tail) header [] records output v
  simp only [Bool.false_eq_true,if_false,List.append_nil] at hR
  have hB : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some .tagReady,v₁,content (fieldsBytes args++tail) header tag.val.bits scratch records output⟩ =
      some ⟨some (.tag 0),v₂,
        content (fieldsBytes args++tail) header tag.val.bits scratch records output⟩ := by rfl
  have hT := tag_execution tag (fieldsBytes args++tail) header scratch records output v₂ rfl
  have hD : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some .dispatch,v₃,content (fieldsBytes args++tail) header [] scratch records output⟩ =
      some ⟨some (argsEntry args hlen),v₃,
        content (fieldsBytes args++tail) header [] scratch records output⟩ := by
    simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,v₃] using
      congrArg (fun l => some (⟨some l,v₃,
        content (fieldsBytes args++tail) header [] scratch records output⟩ : Config)) hd
  obtain ⟨w,hA⟩ := args_execution args hlen tail header scratch records output v₃
  let bytes := fieldsBytes (tag.val::args)
  have hRA : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((8*tag.val.bits.length+13)+fieldsTicks args)
      ⟨some (.readTag (.read .unary)),v,content (bytes++tail) header [] [] records output⟩ =
      some ⟨some (.commit 0),w,content tail header [] bytes.reverse records output⟩ := by
    have hstart : bytes++tail=natBits tag.val++(fieldsBytes args++tail) := by
      simp only [bytes,fieldsBytes,List.flatMap_cons,List.append_assoc]
    rw [hstart,show 8*tag.val.bits.length+13=
      ((7*tag.val.bits.length+10)+1)+(tag.val.bits.length+1)+1 by omega,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,
      hR,Option.bind_some,hB,Option.bind_some,hT,Option.bind_some,hD,Option.bind_some]
    simpa only [bytes,fieldsBytes,List.flatMap_cons,List.reverse_append,scratch] using hA
  have hC := transfer_call .scratch .records (by decide) Label.commit
    (.readTag (.read .unary)) (fun _ => rfl)
    (content tail header [] bytes.reverse records output) w
  have hframe : Function.update
      (Function.update (content tail header [] bytes.reverse records output) .scratch [])
      .records ((bytes.reverse).reverse++records)=
      content tail header [] [] (bytes++records) output := by
    funext bank; cases bank <;> simp [content]
  simp only [content,List.length_reverse,hframe] at hC
  refine ⟨((8*tag.val.bits.length+13)+fieldsTicks args)+(bytes.length+1),putIO w none,?_,?_⟩
  · have hb : 1≤tag.val.bits.length :=
      (show ∀ x : Fin 13,x.val≠0→1≤x.val.bits.length by decide) tag htag
    have hf := fields_ticks_le args
    have hn : bytes.length=(natBits tag.val).length+(fieldsBytes args).length := by
      simp only [bytes,fieldsBytes,List.flatMap_cons,List.length_append]
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length] at hn
    change (8*tag.val.bits.length+13+fieldsTicks args)+(bytes.length+1)≤14*bytes.length
    omega
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hRA,Option.bind_some]
    exact hC

private theorem record_execution (op : NativeWord.Opcode)
    (tail header records output : Bits) (v : Local) :
    ∃ ticks w,
      ticks≤14*(NativeWord.encodeOpcode op).length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.readTag (.read .unary)),v,
          content (NativeWord.encodeOpcode op++tail) header [] [] records output⟩ =
        some ⟨some (.readTag (.read .unary)),w,
          content tail header [] [] (NativeWord.encodeOpcode op++records) output⟩ := by
  cases op with
  | h wire => exact record_fields_execution 1 (by decide) [wire] (by simp) rfl tail header records output v
  | x wire => exact record_fields_execution 2 (by decide) [wire] (by simp) rfl tail header records output v
  | t wire => exact record_fields_execution 3 (by decide) [wire] (by simp) rfl tail header records output v
  | tdg wire => exact record_fields_execution 4 (by decide) [wire] (by simp) rfl tail header records output v
  | rzPi wire => exact record_fields_execution 5 (by decide) [wire] (by simp) rfl tail header records output v
  | cx control target => exact record_fields_execution 6 (by decide) [control,target] (by simp) rfl tail header records output v
  | rotation j c s d adj => exact record_fields_execution 7 (by decide) ([j.val,c,s,d,(if adj then 1 else 0)] : List ℕ) (by simp) rfl tail header records output v
  | pauli j wire axis => exact record_fields_execution 8 (by decide) [j.val,wire,axis.val] (by simp) rfl tail header records output v
  | phase a b c adj => exact record_fields_execution 9 (by decide) ([a.val,b.val,c.val,(if adj then 1 else 0)] : List ℕ) (by simp) rfl tail header records output v
  | mark => exact record_fields_execution 10 (by decide) [] (by decide) rfl tail header records output v
  | forward => exact record_fields_execution 11 (by decide) [] (by decide) rfl tail header records output v
  | backward => exact record_fields_execution 12 (by decide) [] (by decide) rfl tail header records output v

private theorem records_execution (ops : List NativeWord.Opcode)
    (tail header records output : Bits) (v : Local) :
    ∃ ticks w,
      ticks≤14*(NativeWord.encodeBlock ops).length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.readTag (.read .unary)),v,
          content (NativeWord.encodeBlock ops++tail) header [] [] records output⟩ =
        some ⟨some (.readTag (.read .unary)),w,
          content tail header [] [] (NativeWord.encodeBlock ops.reverse++records) output⟩ := by
  induction ops generalizing records v with
  | nil => exact ⟨0,v,by simp [NativeWord.encodeBlock],rfl⟩
  | cons op ops ih =>
    obtain ⟨a,w,ha,hA⟩ := record_execution op
      (NativeWord.encodeBlock ops++tail) header records output v
    obtain ⟨b,z,hb,hB⟩ := ih (NativeWord.encodeOpcode op++records) w
    refine ⟨a+b,z,?_,?_⟩
    · simpa only [NativeWord.encodeBlock,List.flatMap_cons,List.length_append,Nat.mul_add]
        using Nat.add_le_add ha hb
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add]
      have hin : NativeWord.encodeBlock (op::ops)++tail=
          NativeWord.encodeOpcode op++(NativeWord.encodeBlock ops++tail) := by
        simp only [NativeWord.encodeBlock,List.flatMap_cons,List.append_assoc]
      rw [hin,hA,Option.bind_some]
      simpa only [List.reverse_cons,NativeWord.encodeBlock,List.flatMap_append,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using hB

private theorem reversed_block_length (ops : List NativeWord.Opcode) :
    (NativeWord.encodeBlock ops.reverse).length=(NativeWord.encodeBlock ops).length := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simpa only [List.reverse_cons,NativeWord.encodeBlock,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      Nat.add_comm] using congrArg (fun k => k+(NativeWord.encodeOpcode op).length) ih

private theorem cleanup_empty (bytes : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 10
      ⟨some (cleanupEntry true),v,content [] [] [] [] [] bytes.reverse⟩ =
      some (final bytes {putIO v none with accepted:=true}) := by
  simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,TM2.stepAux,program,cleanupEntry,
    afterCleanup,cleanupBanks,cleanupCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram,
    content,final,getIO,putIO]
  funext bank; cases bank <;> rfl

private theorem terminal_execution (header records : Bits) (v : Local) :
    ∃ w,
      w.accepted=true ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (header.length+(header++records).length+28)
        ⟨some (.readTag (.read .unary)),v,
          content (natBits 0) header.reverse [] [] records []⟩ =
        some (final (header++records) w) := by
  let v₁ := readLocal 0 v
  let v₂ : Local := {v₁ with tag:=0}
  let v₃ : Local := {v₂ with io:=none,tag:=0}
  let v₄ := putIO v₃ none
  have hv₄ : putIO v₄ none=v₄ := rfl
  have hR := read_content false Label.readTag .tagReady (fun _ => rfl)
    0 [] header.reverse [] records [] v
  simp only [Nat.zero_bits,List.length_nil,Nat.mul_zero,Nat.zero_add,
    Bool.false_eq_true,if_false,List.append_nil] at hR
  rw [show (natBits 0).reverse=[false] by decide] at hR
  have hB : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some .tagReady,v₁,content [] header.reverse [] [false] records []⟩ =
      some ⟨some (.tag 0),v₂,content [] header.reverse [] [false] records []⟩ := by rfl
  have hT := tag_execution 0 [] header.reverse [false] records [] v₂ rfl
  simp only [Fin.val_zero,Nat.zero_bits,List.length_nil,Nat.zero_add,Fin.mk_zero] at hT
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
    ⟨some (.tag 0),v₂,content [] header.reverse [] [false] records []⟩ =
    some ⟨some .dispatch,v₃,content [] header.reverse [] [false] records []⟩ at hT
  have hD : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some .dispatch,v₃,content [] header.reverse [] [false] records []⟩ =
      some ⟨some (.terminator 0),v₃,content [] header.reverse [] [false] records []⟩ := by rfl
  have hS := drain_call .scratch Label.terminator .eof (fun _ => rfl)
    (content [] header.reverse [] [false] records []) v₃
  have hSS : Function.update (content [] header.reverse [] [false] records []) .scratch []=
      content [] header.reverse [] [] records [] := by
    funext bank; cases bank <;> rfl
  simp only [content,List.length_cons,List.length_nil,Nat.zero_add,hSS] at hS
  have hE : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some .eof,v₄,content [] header.reverse [] [] records []⟩ =
      some ⟨some (.prependHeader 0),v₄,content [] header.reverse [] [] records []⟩ := by
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,content,v₄,putIO]
  have hH := transfer_call .header .records (by decide) Label.prependHeader
    (.output 0) (fun _ => rfl) (content [] header.reverse [] [] records []) v₄
  have hHS : Function.update
      (Function.update (content [] header.reverse [] [] records []) .header [])
      .records (header.reverse.reverse++records)=content [] [] [] [] (header++records) [] := by
    funext bank; cases bank <;> simp [content]
  simp only [content,List.length_reverse,hHS] at hH
  rw [hv₄] at hH
  have hO := transfer_call .records .output (by decide) Label.output
    (cleanupEntry true) (fun _ => rfl) (content [] [] [] [] (header++records) []) v₄
  have hOS : Function.update
      (Function.update (content [] [] [] [] (header++records) []) .records [])
      .output ((header++records).reverse++[])=
      content [] [] [] [] [] (header++records).reverse := by
    funext bank; cases bank <;> simp [content]
  simp only [content,hOS] at hO
  rw [hv₄] at hO
  have hC := cleanup_empty (header++records) v₄
  refine ⟨{putIO v₄ none with accepted:=true},rfl,?_⟩
  rw [show header.length+(header++records).length+28=
    10+1+1+1+2+1+(header.length+1)+((header++records).length+1)+10 by omega,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,
    hR,Option.bind_some,hB,Option.bind_some,hT,Option.bind_some,hD,Option.bind_some,
    hS,Option.bind_some,hE,Option.bind_some,hH,Option.bind_some,hO,Option.bind_some]
  simpa only [v₄,putIO] using hC

private theorem header_execution (n : ℕ) (tail : Bits) (v : Local) :
    ∃ w,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (8*n.bits.length+12)
        ⟨some (.header (.read .unary)),v,content (natBits n++tail) [] [] [] [false] []⟩ =
        some ⟨some (.readTag (.read .unary)),w,
          content tail (natBits n).reverse [] [] [false] []⟩ := by
  let v₁ := readLocal n v
  have hR := read_content true Label.header .headerDone (fun _ => rfl)
    n tail [] [] [false] [] v
  simp only [if_true,List.append_nil] at hR
  have hB : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some .headerDone,v₁,content tail (natBits n).reverse n.bits [] [false] []⟩ =
      some ⟨some (.headerValue 0),v₁,
        content tail (natBits n).reverse n.bits [] [false] []⟩ := by rfl
  have hD := drain_call .value Label.headerValue (.readTag (.read .unary))
    (fun _ => rfl) (content tail (natBits n).reverse n.bits [] [false] []) v₁
  simp only [content,content_update_value] at hD
  refine ⟨putIO v₁ none,?_⟩
  rw [show 8*n.bits.length+12=(7*n.bits.length+10)+1+(n.bits.length+1) by omega,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hR,Option.bind_some,hB,Option.bind_some]
  exact hD

private theorem complete_ticks (n : ℕ) (ops : List NativeWord.Opcode) :
    ∃ ticks v,
      0<ticks ∧ ticks≤64*(1+(NativeWord.encode n ops).length) ∧
      v.accepted=true ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (initial (NativeWord.encode n ops))=
        some (final (chronologicalBytes n ops) v) := by
  let input := NativeWord.encode n ops
  let S : Bank → Bits := Function.update (fun _ => []) .input input.reverse
  let v : Local := default
  let v₁ := putIO v none
  have hB := transfer_call .input .reader (by decide) Label.boot .seed
    (fun _ => rfl) S v
  have hBS : Function.update (Function.update S .input []) .reader
      ((S .input).reverse++S .reader)=content input [] [] [] [] [] := by
    funext bank; cases bank <;> simp [S,content]
  rw [hBS] at hB
  simp only [S,Function.update_self,List.length_reverse] at hB
  have hSeed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some .seed,v₁,content input [] [] [] [] []⟩ =
      some ⟨some (.header (.read .unary)),v₁,content input [] [] [] [false] []⟩ := by
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,content]
    funext bank; cases bank <;> rfl
  obtain ⟨v₂,hH⟩ := header_execution n (NativeWord.encodeBlock ops++natBits 0) v₁
  obtain ⟨recordTicks,v₃,hTicks,hRecords⟩ := records_execution ops (natBits 0)
    (natBits n).reverse [false] [] v₂
  have hlength := reversed_block_length ops
  have hTermBytes : natBits n++(NativeWord.encodeBlock ops.reverse++[false])=
      chronologicalBytes n ops := by
    simp [chronologicalBytes,NativeWord.encode,NativeWord.header,natBits,List.append_assoc]
  obtain ⟨w,hw,hT⟩ := terminal_execution (natBits n)
    (NativeWord.encodeBlock ops.reverse++[false]) v₃
  let tailTicks := (natBits n).length+
    (natBits n++(NativeWord.encodeBlock ops.reverse++[false])).length+28
  let ticks := ((input.length+1)+1+(8*n.bits.length+12))+recordTicks+tailTicks
  refine ⟨ticks,w,?_,?_,hw,?_⟩
  · dsimp [ticks]; omega
  · have hI : input.length=(natBits n).length+(NativeWord.encodeBlock ops).length+1 := by
      simp only [input,NativeWord.encode,NativeWord.header,List.length_append,
        show (natBits 0).length=1 from rfl]
    have hTlen : tailTicks=(natBits n).length+input.length+28 := by
      dsimp [tailTicks]
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,hlength]
      omega
    change ((input.length+1)+1+(8*n.bits.length+12))+recordTicks+tailTicks≤64*(1+input.length)
    rw [hTlen,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length] at hI
    omega
  · change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.boot 0),v,S⟩=_
    rw [show ticks=((input.length+1)+1+(8*n.bits.length+12))+recordTicks+tailTicks by rfl,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,
      hB,Option.bind_some,hSeed,Option.bind_some]
    have hin : input=natBits n++(NativeWord.encodeBlock ops++natBits 0) := by
      simp only [input,NativeWord.encode,NativeWord.header,List.append_assoc]
    rw [hin,hH,Option.bind_some,hRecords,Option.bind_some]
    simpa only [tailTicks,hTermBytes] using hT

private def resourceCoefficient (d s : ℕ) : ℕ :=
  1+64+(1+64*d)+s*(2+64*d)+64*(s*(2+64*d))

private theorem resource_arithmetic (B ticks height peak clock d s : ℕ)
    (hB : 1 ≤ B) (ht : ticks ≤ 64*B)
    (hh : height ≤ B+d*ticks) (hp : peak ≤ s*(height+1))
    (hc : clock ≤ ticks*peak) :
    ticks ≤ resourceCoefficient d s*B^3 ∧
    clock ≤ resourceCoefficient d s*B^3 ∧
    peak ≤ resourceCoefficient d s*B ∧
    height ≤ resourceCoefficient d s*B := by
  let H := 1+64*d
  let K := s*(2+64*d)
  have hH : height ≤ H*B := by
    have hd := Nat.mul_le_mul_left d ht
    dsimp [H]
    nlinarith only [hh,hd]
  have hK : peak ≤ K*B := by
    calc
      peak ≤ s*(height+1) := hp
      _ ≤ s*((2+64*d)*B) := Nat.mul_le_mul_left s (by
        dsimp [H] at hH
        nlinarith only [hH,hB])
      _=K*B := (Nat.mul_assoc _ _ _).symm
  have hClock : clock≤(64*K)*B^2 := by
    calc
      clock≤ticks*peak := hc
      _≤(64*B)*(K*B) := Nat.mul_le_mul ht hK
      _=(64*K)*B^2 := by ring
  have htC : 64≤resourceCoefficient d s := by dsimp [resourceCoefficient]; omega
  have hHC : H≤resourceCoefficient d s := by dsimp [H,resourceCoefficient]; omega
  have hKC : K≤resourceCoefficient d s := by dsimp [K,resourceCoefficient]; omega
  have hCC : 64*K≤resourceCoefficient d s := by dsimp [K,resourceCoefficient]; omega
  have hB3 : B≤B^3 := Nat.le_pow (by decide)
  have hB23 : B^2≤B^3 := Nat.pow_le_pow_right hB (by decide)
  exact ⟨ht.trans ((Nat.mul_le_mul_right B htC).trans (Nat.mul_le_mul_left _ hB3)),
    hClock.trans ((Nat.mul_le_mul_right (B^2) hCC).trans (Nat.mul_le_mul_left _ hB23)),
    hK.trans (Nat.mul_le_mul_right B hKC),hH.trans (Nat.mul_le_mul_right B hHC)⟩

/-- The one fixed parser actually reverses complete native records, retains
each unmodified natural field, and pays for all scans, transfers and cleanup.
The same run supplies first-stop, every prefix, and the uniform source costs. -/
theorem parser_execution : Specification := by
  let d := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes program
  let s := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor program
  refine ⟨resourceCoefficient d s,by dsimp [resourceCoefficient]; omega,?_⟩
  intro n ops
  dsimp only
  let input := NativeWord.encode n ops
  let output := chronologicalBytes n ops
  let B := 1+input.length
  obtain ⟨ticks,v,ht,hTicks,hv,hr⟩ := complete_ticks n ops
  have hB : 1≤B := by dsimp [B]; omega
  have hInit : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight (initial input).stk≤B := by
    apply Finset.sup_le
    intro bank _
    cases bank <;> simp [initial,TM2.init,B]
  have hHeight := NativeWordMachine.fixed_program_height_le program ticks (initial input)
  have hHeight' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight program ticks (initial input)≤B+d*ticks :=
    hHeight.trans (Nat.add_le_add_right hInit _)
  have hPeak := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.maxClock_height program ticks (initial input)
  have hClock := NativeWordMachine.total_clock_le_ticks_mul_max program ticks (initial input)
  obtain ⟨htBound,hcBound,hpBound,hhBound⟩ := resource_arithmetic B ticks
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight program ticks (initial input))
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock program ticks (initial input))
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (initial input)) d s hB hTicks hHeight' hPeak hClock
  refine ⟨ticks,v,ht,htBound,hv,hr,rfl,?_,?_,hcBound,hpBound,hhBound,?_,?_,?_⟩
  · exact NativeWordMachine.run_earlier_active program ticks (initial input) (final output v) hr
  · exact NativeWordMachine.run_after_stop program ticks (initial input) (final output v) hr rfl
  · simp only [chronologicalBytes,NativeWord.encode,List.length_append,
      reversed_block_length]
  · exact NativeWord.decode_encode n ops.reverse
  · simp only [dispatchedRecords,chronologicalBytes,NativeWord.decode_encode,if_true]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeChronology.Parser
