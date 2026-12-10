import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackComposition
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSigned
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedMultiplication
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawPrecision
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackBisection
set_option backward.isDefEq.respectTransparency false
/-! Framed execution of the fixed raw-schedule arithmetic macros. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro BitStackComposition

abbrev TapeFrame := Register → List Bool

theorem port_frame_at {k K : ℕ} (e : Fin k ↪ Fin K)
    (v : Fin k → List Bool) (f : Fin K → List Bool) (i : Fin k) :
    framedTapes e v f (e i) = v i :=
  e.injective.extend_apply v f i

theorem port_frame_off {k K : ℕ} (e : Fin k ↪ Fin K)
    (v : Fin k → List Bool) (f : Fin K → List Bool) (i : Fin K)
    (hi : ¬ ∃ j, e j=i) : framedTapes e v f i=f i :=
  Function.extend_apply' v f i hi

theorem port_frame_restrict {k K : ℕ} (e : Fin k ↪ Fin K) (f : Fin K → List Bool) :
    framedTapes e (fun i => f (e i)) f=f := by
  funext i
  by_cases h : ∃ j, e j=i
  · obtain ⟨j,rfl⟩ := h
    exact port_frame_at e _ f j
  · exact port_frame_off e _ f i h

theorem port_frame_update {k K : ℕ} (e : Fin k ↪ Fin K)
    (v : Fin k → List Bool) (f : Fin K → List Bool) (i : Fin k) (xs : List Bool) :
    framedTapes e (Function.update v i xs) f =
      Function.update (framedTapes e v f) (e i) xs := by
  funext j
  by_cases h : ∃ a,e a=j
  · obtain ⟨a,rfl⟩ := h
    rw [port_frame_at]
    by_cases ha : a=i
    · subst a; simp
    · have he : e a≠e i := fun hh => ha (e.injective hh)
      simp [Function.update_of_ne,ha,he]
  · have he : j≠e i := fun hh => h ⟨i,hh.symm⟩
    rw [port_frame_off e _ f j h,Function.update_of_ne he,
      port_frame_off e _ f j h]

theorem port_frame_refl {K : ℕ} (v f : Fin K → List Bool) :
    framedTapes (Function.Embedding.refl (Fin K)) v f=v := by
  funext i
  exact port_frame_at _ v f i

private theorem run_succ {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (n : ℕ) (x : BitStackConfig s k) :
    bitStackRun P (n+1) x=bitStackRun P n (bitStackStep P x) := rfl

private theorem run_add {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (m n : ℕ) (x : BitStackConfig s k) :
    bitStackRun P (m+n) x=bitStackRun P m (bitStackRun P n x) :=
  Function.iterate_add_apply _ _ _ _

theorem mapped_run {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (e : Fin k ↪ Register) (p : Fin s) (f : TapeFrame) (n : ℕ) :
    bitStackRun (fun pc => mapInstruction id e (P pc)) n ⟨p,f⟩ =
      let localRun := bitStackRun P n ⟨p,fun i => f (e i)⟩
      ⟨localRun.pc,framedTapes e localRun.tapes f⟩ := by
  have hs := port_simulation s s k 190 (Function.Embedding.refl _) e P
    (fun pc => mapInstruction id e (P pc)) (by intro i; rfl)
    ⟨p,fun i => f (e i)⟩ f n
  simpa only [Function.Embedding.refl_apply,port_frame_restrict] using hs

theorem global_atom_executes {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (p q : Fin s) (e : Fin k ↪ Register) (f : TapeFrame)
    (v : Fin k → List Bool) (n : ℕ)
    (hrun : bitStackRun P n ⟨p,fun i => f (e i)⟩=⟨q,v⟩)
    (hhalt : P q=.halt) :
    Executes (.atom (globalAtom P p e)) f (framedTapes e v f) (n+1) := by
  have hm : bitStackRun (fun pc => mapInstruction id e (P pc)) n ⟨p,f⟩=
      ⟨q,framedTapes e v f⟩ := by
    rw [mapped_run,hrun]
  have hh : (globalAtom P p e).body
      (bitStackRun (globalAtom P p e).body n
        ⟨(globalAtom P p e).entry,
          fun i => f ((globalAtom P p e).ports i)⟩).pc=.halt := by
    change mapInstruction id e
      (P (bitStackRun (fun pc => mapInstruction id e (P pc)) n ⟨p,f⟩).pc)=.halt
    rw [hm,hhalt]
    rfl
  have he := Executes.atom (globalAtom P p e) f n hh
  change Executes (.atom (globalAtom P p e)) f
    (framedTapes (Function.Embedding.refl Register)
      (bitStackRun (fun pc => mapInstruction id e (P pc)) n ⟨p,f⟩).tapes f)
    (n+1) at he
  rw [hm,port_frame_refl] at he
  exact he

theorem atom_executes_of_local {k : ℕ} (a : Atom k)
    (f : Fin k → List Bool) (q : Fin a.states)
    (v : Fin a.arity → List Bool) (n : ℕ)
    (hrun : bitStackRun a.body n ⟨a.entry,fun i => f (a.ports i)⟩=⟨q,v⟩)
    (hhalt : a.body q=.halt) :
    Executes (.atom a) f (framedTapes a.ports v f) (n+1) := by
  have he := Executes.atom a f n (by rw [hrun]; exact hhalt)
  simpa only [hrun] using he

theorem clear_local_run (xs : List Bool) :
    bitStackRun rawScheduleClearProgram (xs.length+1) ⟨0,![xs]⟩=
      ⟨1,![[]]⟩ := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hs : bitStackStep rawScheduleClearProgram ⟨0,![b::xs]⟩=
        ⟨0,![xs]⟩ := by
      cases b <;> apply congrArg (BitStackConfig.mk (0 : Fin 2)) <;>
        funext i <;> fin_cases i <;> rfl
    change bitStackRun rawScheduleClearProgram ((xs.length+1)+1) _=_
    rw [run_succ,hs]
    exact ih

theorem reverse_local_run (xs ys : List Bool) :
    bitStackRun rawScheduleReverseProgram (2*xs.length+1) ⟨0,![xs,ys]⟩=
      ⟨3,![[],xs.reverse++ys]⟩ := by
  induction xs generalizing ys with
  | nil => rfl
  | cons b xs ih =>
    have hs : bitStackStep rawScheduleReverseProgram
        (bitStackStep rawScheduleReverseProgram ⟨0,![b::xs,ys]⟩)=
        ⟨0,![xs,b::ys]⟩ := by
      cases b <;> apply congrArg (BitStackConfig.mk (0 : Fin 4)) <;>
        funext i <;> fin_cases i <;> rfl
    rw [show 2*(b::xs).length+1=(2*xs.length+1)+1+1 by simp; omega,
      run_succ,run_succ,hs,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem parser_scan (xs rest acc dst : List Bool) :
    bitStackRun rawScheduleParseFieldProgram (3*xs.length+1)
      ⟨0,![rawScheduleFrame xs++rest,acc,dst]⟩=
      ⟨4,![rest,xs.reverse++acc,dst]⟩ := by
  induction xs generalizing acc with
  | nil =>
    change bitStackStep rawScheduleParseFieldProgram ⟨0,![false::rest,acc,dst]⟩=_
    apply congrArg (BitStackConfig.mk (4 : Fin 9))
    funext i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hs : bitStackStep rawScheduleParseFieldProgram
        (bitStackStep rawScheduleParseFieldProgram
          (bitStackStep rawScheduleParseFieldProgram
            ⟨0,![rawScheduleFrame (b::xs)++rest,acc,dst]⟩))=
        ⟨0,![rawScheduleFrame xs++rest,b::acc,dst]⟩ := by
      cases b <;> apply congrArg (BitStackConfig.mk (0 : Fin 9)) <;>
        funext i <;> fin_cases i <;> rfl
    rw [show 3*(b::xs).length+1=(3*xs.length+1)+1+1+1 by simp; omega,
      run_succ,run_succ,run_succ,hs,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem parser_reverse (rest acc dst : List Bool) :
    bitStackRun rawScheduleParseFieldProgram (2*acc.length+1)
      ⟨4,![rest,acc,dst]⟩=⟨7,![rest,[],acc.reverse++dst]⟩ := by
  induction acc generalizing dst with
  | nil =>
    apply congrArg (BitStackConfig.mk (7 : Fin 9))
    funext i; fin_cases i <;> rfl
  | cons b acc ih =>
    have hs : bitStackStep rawScheduleParseFieldProgram
        (bitStackStep rawScheduleParseFieldProgram ⟨4,![rest,b::acc,dst]⟩)=
        ⟨4,![rest,acc,b::dst]⟩ := by
      cases b <;> apply congrArg (BitStackConfig.mk (4 : Fin 9)) <;>
        funext i <;> fin_cases i <;> rfl
    rw [show 2*(b::acc).length+1=(2*acc.length+1)+1+1 by simp; omega,
      run_succ,run_succ,hs,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

theorem parser_local_run (xs rest : List Bool) :
    bitStackRun rawScheduleParseFieldProgram (5*xs.length+2)
      ⟨0,![rawScheduleFrame xs++rest,[],[]]⟩=⟨7,![rest,[],xs]⟩ := by
  rw [show 5*xs.length+2=(2*xs.length+1)+(3*xs.length+1) by omega,
    run_add,parser_scan]
  simpa only [List.append_nil,List.length_reverse,List.reverse_reverse] using
    parser_reverse rest xs.reverse []

theorem serializer_local_run (xs tail : List Bool) :
    bitStackRun rawScheduleSerializeFieldProgram (3*xs.length+2)
      ⟨0,![xs,tail]⟩=⟨6,![[],(rawScheduleFrame xs).reverse++tail]⟩ := by
  induction xs generalizing tail with
  | nil =>
    apply congrArg (BitStackConfig.mk (6 : Fin 7))
    funext i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hs : bitStackStep rawScheduleSerializeFieldProgram
        (bitStackStep rawScheduleSerializeFieldProgram
          (bitStackStep rawScheduleSerializeFieldProgram ⟨0,![b::xs,tail]⟩))=
        ⟨0,![xs,b::true::tail]⟩ := by
      cases b <;> apply congrArg (BitStackConfig.mk (0 : Fin 7)) <;>
        funext i <;> fin_cases i <;> rfl
    rw [show 3*(b::xs).length+2=(3*xs.length+2)+1+1+1 by simp; omega,
      run_succ,run_succ,run_succ,hs,ih]
    simp [rawScheduleFrame,List.reverse_append,List.append_assoc]

def pairPort (a b : Register) (hab : a≠b) : Fin 2 ↪ Register :=
  ⟨![a,b],by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩

def triplePort (a b c : Register) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    Fin 3 ↪ Register :=
  ⟨![a,b,c],by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩

theorem clear_executes (f : TapeFrame) (r : Register) :
    Executes (clear r) f (Function.update f r []) ((f r).length+2) := by
  let a : Atom 190 := ⟨2,1,rawScheduleClearProgram,0,singlePort r⟩
  have hi : (fun i : Fin 1 => f (a.ports i))=![f r] := by
    funext i; fin_cases i; rfl
  have hr : bitStackRun a.body ((f r).length+1)
      ⟨a.entry,fun i => f (a.ports i)⟩=⟨1,![[]]⟩ := by
    rw [hi]; exact clear_local_run (f r)
  have he := atom_executes_of_local a f 1 ![[]] ((f r).length+1) hr rfl
  have hv : ![([] : List Bool)]=
      Function.update (fun i => f (a.ports i)) 0 [] := by
    funext i; fin_cases i; rfl
  rw [hv,port_frame_update,port_frame_restrict] at he
  simpa only [a,clear,singlePort,Function.Embedding.coeFn_mk,Matrix.cons_val,
    Nat.add_assoc] using he

theorem copy_executes (f : TapeFrame) (src dst : Register)
    (hsd : src≠dst) (hsf : src≠reg 188) (hdf : dst≠reg 188)
    (hd : f dst=[]) (hf : f (reg 188)=[]) :
    Executes (copy src dst) f (Function.update f dst (f src))
      (5*(f src).length+3) := by
  let e := triplePort src dst (reg 188) hsd hsf hdf
  have hi : (fun i : Fin 3 => f (e i))=![f src,[],[]] := by
    funext i; fin_cases i <;> simp [e,triplePort,hd,hf]
  have hr : bitStackRun binaryCopyProgram (5*(f src).length+2)
      ⟨0,fun i => f (e i)⟩=⟨8,![f src,f src,[]]⟩ := by
    rw [hi]
    exact (binary_stack_copy_execution (f src)).1
  have he := global_atom_executes binaryCopyProgram 0 8 e f
    ![f src,f src,[]] (5*(f src).length+2) hr rfl
  have hv : ![f src,f src,[]]=Function.update (fun i => f (e i)) 1 (f src) := by
    funext i; fin_cases i <;> simp [e,triplePort,hf]
  rw [hv,port_frame_update,port_frame_restrict] at he
  simpa only [e,triplePort,copy,Function.Embedding.coeFn_mk,Matrix.cons_val,
    Nat.add_assoc] using he

theorem reverse_executes (f : TapeFrame) (src dst : Register) (hsd : src≠dst) :
    Executes (reverseMove src dst) f
      (Function.update (Function.update f src []) dst ((f src).reverse++f dst))
      (2*(f src).length+2) := by
  let e := pairPort src dst hsd
  have hi : (fun i : Fin 2 => f (e i))=![f src,f dst] := by
    funext i; fin_cases i <;> rfl
  have hr : bitStackRun rawScheduleReverseProgram (2*(f src).length+1)
      ⟨0,fun i => f (e i)⟩=⟨3,![[],(f src).reverse++f dst]⟩ := by
    rw [hi]; exact reverse_local_run _ _
  have he := global_atom_executes rawScheduleReverseProgram 0 3 e f
    ![[],(f src).reverse++f dst] (2*(f src).length+1) hr rfl
  have hv : ![[],(f src).reverse++f dst]=
      Function.update (Function.update (fun i => f (e i)) 0 []) 1
        ((f src).reverse++f dst) := by
    funext i; fin_cases i <;> rfl
  rw [hv,port_frame_update,port_frame_update,port_frame_restrict] at he
  simpa only [e,pairPort,reverseMove,Function.Embedding.coeFn_mk,Matrix.cons_val,
    Nat.add_assoc] using he

theorem push_executes (f : TapeFrame) (r : Register) (b : Bool) :
    Executes (pushBit r b) f (Function.update f r (b::f r)) 2 := by
  let a : Atom 190 := ⟨2,1,rawSchedulePushProgram b,0,singlePort r⟩
  have hr : bitStackRun a.body 1 ⟨a.entry,fun i => f (a.ports i)⟩=
      ⟨1,Function.update (fun i => f (a.ports i)) 0 (b::f r)⟩ := rfl
  have he := atom_executes_of_local a f 1 _ 1 hr rfl
  rw [port_frame_update,port_frame_restrict] at he
  exact he

theorem drop_local_run (xs : List Bool) :
    bitStackRun rawScheduleDropProgram 1 ⟨0,![xs]⟩=⟨1,![xs.tail]⟩ := by
  cases xs with
  | nil => rfl
  | cons b xs =>
    cases b <;> apply congrArg (BitStackConfig.mk (1 : Fin 2)) <;>
      funext i <;> fin_cases i <;> rfl

theorem drop_executes (f : TapeFrame) (r : Register) :
    Executes (dropHead r) f (Function.update f r (f r).tail) 2 := by
  let a : Atom 190 := ⟨2,1,rawScheduleDropProgram,0,singlePort r⟩
  have hi : (fun i : Fin 1 => f (a.ports i))=![f r] := by
    funext i; fin_cases i; rfl
  have hr : bitStackRun a.body 1 ⟨a.entry,fun i => f (a.ports i)⟩=
      ⟨1,![(f r).tail]⟩ := by
    rw [hi]; exact drop_local_run _
  have he := atom_executes_of_local a f 1 _ 1 hr rfl
  have hv : ![(f r).tail]=
      Function.update (fun i => f (a.ports i)) 0 (f r).tail := by
    funext i; fin_cases i; rfl
  rw [hv,port_frame_update,port_frame_restrict] at he
  exact he

theorem parser_executes (f : TapeFrame) (dst : Register) (xs rest : List Bool)
    (hd185 : dst≠reg 185) (hd189 : dst≠reg 189)
    (hs : f (reg 185)=rawScheduleFrame xs++rest)
    (ht : f (reg 189)=[]) (hd : f dst=[]) :
    Executes (parseField dst) f
      (Function.update (Function.update f (reg 185) rest) dst xs)
      (5*xs.length+3) := by
  let e := triplePort (reg 185) (reg 189) dst (by decide)
    (Ne.symm hd185) (Ne.symm hd189)
  have hi : (fun i : Fin 3 => f (e i))=![rawScheduleFrame xs++rest,[],[]] := by
    funext i; fin_cases i <;> simp [e,triplePort,hs,ht,hd]
  have hr : bitStackRun rawScheduleParseFieldProgram (5*xs.length+2)
      ⟨0,fun i => f (e i)⟩=⟨7,![rest,[],xs]⟩ := by
    rw [hi]; exact parser_local_run _ _
  have he := global_atom_executes rawScheduleParseFieldProgram 0 7 e f
    ![rest,[],xs] (5*xs.length+2) hr rfl
  have hv : ![rest,[],xs]=
      Function.update (Function.update (fun i => f (e i)) 0 rest) 2 xs := by
    funext i; fin_cases i <;> simp [e,triplePort,ht]
  rw [hv,port_frame_update,port_frame_update,port_frame_restrict] at he
  simpa only [e,triplePort,parseField,Function.Embedding.coeFn_mk,Matrix.cons_val,
    Nat.add_assoc] using he

theorem serializer_executes (f : TapeFrame) (src : Register) (hs185 : src≠reg 185) :
    Executes (serializeField src) f
      (Function.update (Function.update f src []) (reg 185)
        ((rawScheduleFrame (f src)).reverse++f (reg 185)))
      (3*(f src).length+3) := by
  let e := pairPort src (reg 185) hs185
  have hi : (fun i : Fin 2 => f (e i))=![f src,f (reg 185)] := by
    funext i; fin_cases i <;> rfl
  have hr : bitStackRun rawScheduleSerializeFieldProgram (3*(f src).length+2)
      ⟨0,fun i => f (e i)⟩=
      ⟨6,![[],(rawScheduleFrame (f src)).reverse++f (reg 185)]⟩ := by
    rw [hi]; exact serializer_local_run _ _
  have he := global_atom_executes rawScheduleSerializeFieldProgram 0 6 e f
    ![[],(rawScheduleFrame (f src)).reverse++f (reg 185)]
    (3*(f src).length+2) hr rfl
  have hv : ![[],(rawScheduleFrame (f src)).reverse++f (reg 185)]=
      Function.update (Function.update (fun i => f (e i)) 0 []) 1
        ((rawScheduleFrame (f src)).reverse++f (reg 185)) := by
    funext i; fin_cases i <;> rfl
  rw [hv,port_frame_update,port_frame_update,port_frame_restrict] at he
  simpa only [e,pairPort,serializeField,Function.Embedding.coeFn_mk,Matrix.cons_val,
    Nat.add_assoc] using he

private theorem pushes_executes (r : Register) (bs : List Bool) (f : TapeFrame) :
    Executes (seqs (bs.map (pushBit r))) f
      (Function.update f r (bs.reverse++f r)) (2*bs.length+1) := by
  induction bs generalizing f with
  | nil =>
    simpa only [List.map_nil,seqs,List.foldr_nil,List.reverse_nil,List.nil_append,
      Function.update_eq_self,List.length_nil,Nat.mul_zero,Nat.zero_add] using Executes.skip f
  | cons b bs ih =>
    have he := Executes.seq (push_executes f r b)
      (ih (Function.update f r (b::f r)))
    simpa [seqs,List.reverse_cons,List.append_assoc,Nat.mul_add,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using he

theorem literal_executes (f : TapeFrame) (r : Register) (bs : List Bool) :
    Executes (literal r bs) f (Function.update f r (bs++f r))
      (2*bs.length+1) := by
  simpa only [literal,List.reverse_reverse,List.length_reverse] using
    pushes_executes r bs.reverse f

theorem const_signed_executes (f : TapeFrame) (r : Register) (z : ℤ)
    (hr : f r=[]) :
    Executes (constSigned r z) f (Function.update f r (signedEncoding z))
      (2*(signedEncoding z).length+1) := by
  simpa only [constSigned,hr,List.append_nil] using literal_executes f r (signedEncoding z)

def cleared : TapeFrame → List Register → TapeFrame
  | f,[] => f
  | f,r::rs => cleared (Function.update f r []) rs

def clearingCost : TapeFrame → List Register → ℕ
  | _,[] => 1
  | f,r::rs => (f r).length+2+clearingCost (Function.update f r []) rs

theorem clear_many_executes (f : TapeFrame) (rs : List Register) :
    Executes (seqs (rs.map clear)) f (cleared f rs) (clearingCost f rs) := by
  induction rs generalizing f with
  | nil => exact Executes.skip f
  | cons r rs ih => exact Executes.seq (clear_executes f r) (ih _)

theorem cleared_apply (f : TapeFrame) (rs : List Register) (r : Register) :
    cleared f rs r=if r∈rs then [] else f r := by
  induction rs generalizing f with
  | nil => rfl
  | cons a rs ih =>
    rw [cleared,ih]
    by_cases h : r∈rs
    · simp [h]
    · by_cases hr : r=a
      · subst r; simp [h]
      · simp [h,hr]

def workRegisters : List Register := (List.range 22).map work

theorem clear_work_executes (f : TapeFrame) :
    Executes clearWork f (cleared f workRegisters) (clearingCost f workRegisters) := by
  simpa only [clearWork,workRegisters,List.map_map,Function.comp_def] using
    clear_many_executes f workRegisters

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
