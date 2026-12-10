import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilderMachineModel
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Execution of the fixed native-word builder. All frame functions in this
file describe configurations only; the executed program is the frozen finite
table in `NativeWordBuilderMachineModel`. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilder
open Turing



abbrev Store := Bank → Bits
abbrev Config := TM2.Cfg (fun _ : Bank => Bool) Label Local

@[simp] theorem put_io_get_io (v : Local) : putIO v (getIO v)=v := by
  cases v
  rfl

@[simp] theorem get_io_put_io (v : Local) (b : Option Bool) :
    getIO (putIO v b)=b := rfl

@[simp] theorem put_io_put_io (v : Local) (b c : Option Bool) :
    putIO (putIO v b) c=putIO v c := rfl

@[simp] theorem put_counter_get_counter (v : Local) :
    putCounter v (getCounter v)=v := by
  cases v
  rfl

@[simp] theorem get_counter_put_counter (v : Local) (b : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local) :
    getCounter (putCounter v b)=b := rfl

@[simp] theorem put_counter_put_counter (v : Local) (b c : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local) :
    putCounter (putCounter v b) c=putCounter v c := rfl

/-- A framed call retains the caller's entire external store and finite local
data. Its clock is the clock of the actual selected-stack subprogram. -/
theorem io_call {K Λ : Type} [DecidableEq K]
    (code : K → Bank) (labels : Λ → Label) (ret : Label)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ (Option Bool))
    (hinj : Function.Injective code)
    (hcode : ∀ l,program (labels l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret getIO putIO (M l))
    (f : Store) (v : Local) (S T : K → Bits)
    (hS : ∀ i,f (code i)=S i) (first : Λ) (last : Option Bool) (ticks : ℕ)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M ticks ⟨some first,getIO v,S⟩=some ⟨none,last,T⟩) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (labels first),v,f⟩=
      some ⟨some ret,putIO v last,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code f T⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (labels first),v,f⟩=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M ticks ⟨some first,getIO v,S⟩ := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret getIO putIO
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code f)
    (fun S i => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code f S hinj i)
    (fun S i bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code f S hinj i bits)
    get_io_put_io put_io_put_io M program hcode v ticks
    ⟨some first,getIO v,S⟩ ⟨none,last,T⟩ hr
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.map_none,Option.getD_some,
    Option.getD_none,put_io_get_io,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code f S hinj hS] using h

theorem counter_call {K Λ : Type} [DecidableEq K]
    (code : K → Bank) (labels : Λ → Label) (ret : Label)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local)
    (hinj : Function.Injective code)
    (hcode : ∀ l,program (labels l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret getCounter putCounter (M l))
    (f : Store) (v : Local) (S T : K → Bits)
    (hS : ∀ i,f (code i)=S i) (first : Λ) (last : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local) (ticks : ℕ)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M ticks ⟨some first,getCounter v,S⟩=some ⟨none,last,T⟩) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (labels first),v,f⟩=
      some ⟨some ret,putCounter v last,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code f T⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (labels first),v,f⟩=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M ticks ⟨some first,getCounter v,S⟩ := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret getCounter putCounter
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code f)
    (fun S i => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code f S hinj i)
    (fun S i bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code f S hinj i bits)
    get_counter_put_counter put_counter_put_counter M program hcode v ticks
    ⟨some first,getCounter v,S⟩ ⟨none,last,T⟩ hr
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.map_none,Option.getD_some,
    Option.getD_none,put_counter_get_counter,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code f S hinj hS] using h

theorem pair_code_injective (a b : Bank) (hab : a≠b) :
    Function.Injective (pairCode a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [pairCode]

theorem emit_code_injective (a b : Bank)
    (ha : a≠.work .restore) (hb : b≠.work .restore) (hab : a≠b) :
    Function.Injective (emitCode a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [emitCode]

theorem frame_update_one {K : Type} [DecidableEq K] (code : K → Bank)
    (f : Store) (S : K → Bits) (hinj : Function.Injective code)
    (hS : ∀ i,f (code i)=S i) (i : K) (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code f (Function.update S i bits)=
      Function.update f (code i) bits := by
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code f S hinj,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code f S hinj hS]

theorem transfer_frame (a b : Bank) (hab : a≠b) (f : Store) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (pairCode a b) f
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] ((f a).reverse++f b))=
      Function.update (Function.update f a []) b ((f a).reverse++f b) := by
  let S := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (f a) (f b)
  have hS : ∀ i,f (pairCode a b i)=S i := by intro i; fin_cases i <;> rfl
  have hinj := pair_code_injective a b hab
  have ht : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] ((f a).reverse++f b)=
      Function.update (Function.update S 0 []) 1 ((f a).reverse++f b) := by
    simp only [S,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair_update_zero,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair_update_one]
  rw [ht,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ _ hinj,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update _ _ _ hinj,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same _ _ _ hinj hS]
  rfl

/-- The shared transfer executes inside this exact frozen caller, including
its failed final pop and its paid return jump. -/
theorem transfer_call (a b : Bank) (hab : a≠b)
    (labels : Fin 1 → Label) (ret : Label)
    (hcode : ∀ l,program (labels l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (pairCode a b) labels ret getIO putIO
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)) (f : Store) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((f a).length+1) ⟨some (labels 0),v,f⟩=
      some ⟨some ret,putIO v none,
        Function.update (Function.update f a []) b ((f a).reverse++f b)⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((f a).length+1) ⟨some (labels 0),v,f⟩=
      (f a).length*(2*((f a).length+(f b).length)+5)+3 := by
  have hS : ∀ i,f (pairCode a b i)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (f a) (f b) i := by
    intro i
    fin_cases i <;> rfl
  have h := io_call (pairCode a b) labels ret Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
    (pair_code_injective a b hab) hcode f v _ _ hS 0 none _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run (f a) (f b) (getIO v))
  rw [transfer_frame a b hab f] at h
  exact ⟨h.1,h.2.trans (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock (f a) (f b) (getIO v))⟩

theorem drain_call (bank : Bank) (labels : Fin 1 → Label) (ret : Label)
    (hcode : ∀ l,program (labels l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => bank) labels ret getIO putIO
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)) (f : Store) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((f bank).length+1) ⟨some (labels 0),v,f⟩=
      some ⟨some ret,putIO v none,Function.update f bank []⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((f bank).length+1) ⟨some (labels 0),v,f⟩=
      (f bank).length^2+3*(f bank).length+3 := by
  have hi : Function.Injective (fun _ : Fin 1 => bank) := by
    intro i j _
    exact Subsingleton.elim i j
  have hS : ∀ i : Fin 1,f bank=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (f bank) i := by
    intro i
    rfl
  have h := io_call (fun _ : Fin 1 => bank) labels ret Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram
    hi hcode f v _ _ hS 0 none _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (f bank) (getIO v))
  have ht : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []=
      Function.update (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (f bank)) 0 [] := by
    simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack_update]
  rw [ht,frame_update_one _ f _ hi hS] at h
  exact ⟨h.1,h.2.trans (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (f bank) (getIO v))⟩

theorem emit_nat_call (source out : Bank)
    (hs : source≠.work .restore) (ho : out≠.work .restore) (hso : source≠out)
    (labels : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label → Label) (ret : Label)
    (hcode : ∀ l,program (labels l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (emitCode source out) labels ret getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l))
    (f : Store) (v : Local) (n : ℕ)
    (hn : f source=n.bits) (hf : f (.work .restore)=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (4*n.bits.length+5) ⟨some (labels .count),v,f⟩=
      some ⟨some ret,putIO v none,
        Function.update f out ((natBits n).reverse++f out)⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (4*n.bits.length+5) ⟨some (labels .count),v,f⟩=
      n.bits.length*(12*n.bits.length+4*(f out).length+28)+2*(f out).length+16 := by
  let S := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple n.bits [] (f out)
  have hS : ∀ i,f (emitCode source out i)=S i := by
    intro i
    fin_cases i
    · exact hn
    · exact hf
    · rfl
  have hi := emit_code_injective source out hs ho hso
  have h := io_call (emitCode source out) labels ret Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program hi hcode
    f v S _ hS .count none _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.complete n (f out) (getIO v)).1
  have ht : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple n.bits [] ((natBits n).reverse++f out)=
      Function.update S 2 ((natBits n).reverse++f out) := by
    simp only [S,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_update_two]
  rw [ht,frame_update_one _ f S hi hS] at h
  exact ⟨h.1,h.2.trans (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.complete n (f out) (getIO v)).2⟩

/-- Main dispatch is one real TM2 step, charged in addition to the callee. -/
theorem dispatch_emit (pc : PC) (source out : Bank)
    (hc : current pc=.emitNat source out) (f : Store) (v : Local) :
    TM2.step program ⟨some (.main pc),v,f⟩=
      some ⟨some (.emitNat pc .count),v,f⟩ := by
  simp only [TM2.step,program,hc,action,TM2.stepAux]

theorem emit_nat_action (pc : PC) (source out : Bank)
    (hc : current pc=.emitNat source out)
    (hs : source≠.work .restore) (ho : out≠.work .restore) (hso : source≠out)
    (f : Store) (v : Local) (n : ℕ)
    (hn : f source=n.bits) (hf : f (.work .restore)=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (4*n.bits.length+6) ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (nextPC pc)),putIO v none,
        Function.update f out ((natBits n).reverse++f out)⟩ := by
  have h := (emit_nat_call source out hs ho hso (Label.emitNat pc)
    (.main (nextPC pc)) (fun l => by simp only [program,hc])
    f v n hn hf).1
  have ht : 4*n.bits.length+6=(4*n.bits.length+5)+1 := by omega
  rw [ht]
  simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,dispatch_emit pc source out hc f v,Option.bind_some] using h

theorem store_update_same (f : Store) (bank : Bank) (bits : Bits)
    (h : f bank=bits) : Function.update f bank bits=f := by
  funext j
  by_cases hj : j=bank
  · subst j; simp only [Function.update_self,h]
  · simp only [Function.update_of_ne hj]

/-- The actual leading-zero loop, followed by its actual restoring transfer.
The input is big endian in trimTemp, with the destination empty. -/
theorem normalize_trim_run (pc : PC) (bank : Bank)
    (hc : current pc=.normalize bank) (hb : bank≠.work .trimTemp)
    (bits : Bits) (f : Store) (v : Local)
    (hf : f (.work .trimTemp)=bits) (he : f bank=[]) :
    ∃ ticks,ticks≤2*bits.length+2 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.normalizeTrim pc),v,f⟩=
        some ⟨some (.main (nextPC pc)),putIO v none,
          Function.update (Function.update f (.work .trimTemp) []) bank
            (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.trim bits).reverse⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.normalizeTrim pc),v,f⟩≤
        100*(1+bits.length)^2 := by
  induction bits generalizing f v with
  | nil =>
    have hpost : Function.update (Function.update f (.work .trimTemp) []) bank []=f := by
      rw [store_update_same f (.work .trimTemp) [] hf,store_update_same f bank [] he]
    refine ⟨1,by simp,?_,?_⟩
    · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.trim,List.reverse_nil,hpost,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
      simp [TM2.step,program,hc,TM2.stepAux,hf,jump,putIO]
    · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,hc,TM2.stepAux,hf,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,jump]
  | cons bit bits ih =>
    cases bit with
    | false =>
      let g := Function.update f (.work .trimTemp) bits
      let w := putIO v (some false)
      have hg : g (.work .trimTemp)=bits := by simp [g]
      have hge : g bank=[] := by simp [g,hb,he]
      obtain ⟨ticks,ht,hr,hclock⟩ := ih g w hg hge
      have hs : TM2.step program ⟨some (.normalizeTrim pc),v,f⟩=
          some ⟨some (.normalizeTrim pc),w,g⟩ := by
        simp [TM2.step,program,hc,TM2.stepAux,hf,g,w,putIO]
      have hp : Function.update (Function.update g (.work .trimTemp) []) bank
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.trim bits).reverse=
          Function.update (Function.update f (.work .trimTemp) []) bank
            (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.trim bits).reverse := by
        simp only [g,Function.update_idem]
      refine ⟨ticks+1,by simp only [List.length_cons]; omega,?_,?_⟩
      · simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,put_io_put_io,hp,
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.trim,w] using hr
      · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs]
        change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.normalizeTrim pc)) v f+
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.normalizeTrim pc),w,g⟩≤_
        have hfirst : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.normalizeTrim pc)) v f=
            2*bits.length+3 := by
          simp [program,hc,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hf]
          omega
        rw [hfirst]
        simp only [List.length_cons]
        nlinarith only [hclock,Nat.zero_le bits.length]
    | true =>
      let g := Function.update (Function.update f (.work .trimTemp) bits) bank [true]
      let w := putIO v (some true)
      have htmp : g (.work .trimTemp)=bits := by simp [g,Ne.symm hb]
      have hbank : g bank=[true] := by simp [g]
      have hs : TM2.step program ⟨some (.normalizeTrim pc),v,f⟩=
          some ⟨some (.normalizeRestore pc 0),w,g⟩ := by
        simp [TM2.step,program,hc,TM2.stepAux,hf,g,w,putIO,hb,he]
      have hc' : ∀ l,program (.normalizeRestore pc l)=
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (pairCode (.work .trimTemp) bank)
            (Label.normalizeRestore pc) (.main (nextPC pc)) getIO putIO
              (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l) := by
        intro l
        simp only [program,hc]
      have hcall := transfer_call (.work .trimTemp) bank (Ne.symm hb)
        (Label.normalizeRestore pc) (.main (nextPC pc)) hc' g w
      have hp : Function.update (Function.update g (.work .trimTemp) []) bank
          ((g (.work .trimTemp)).reverse++g bank)=
          Function.update (Function.update f (.work .trimTemp) []) bank
            (true::bits).reverse := by
        rw [htmp,hbank,List.reverse_cons]
        funext j
        by_cases hj : j=bank
        · subst j; simp
        · by_cases htj : j=.work .trimTemp
          · subst j; simp [g,hj]
          · simp [g,hj,htj]
      refine ⟨bits.length+2,by simp only [List.length_cons]; omega,?_,?_⟩
      · have hr := hcall.1
        rw [hp,htmp] at hr
        simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,put_io_put_io,
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.trim,w] using hr
      · rw [show bits.length+2=(bits.length+1)+1 from by omega,
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs]
        change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.normalizeTrim pc)) v f+
          Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (bits.length+1)
            ⟨some (.normalizeRestore pc 0),w,g⟩≤_
        have hfirst : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.normalizeTrim pc)) v f=
            2*bits.length+6 := by
          simp [program,hc,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hf,hb,he]
          omega
        have hclock := hcall.2
        rw [htmp,hbank] at hclock
        rw [hfirst,hclock]
        simp only [List.length_cons,List.length_nil]
        nlinarith only [Nat.zero_le bits.length,Nat.zero_le (bits.length^2)]

/-- Normalization follows the frozen reverse, trim and restore states. It
works for every binary representation, including zero and high zeroes. -/
theorem normalize_action (pc : PC) (bank : Bank)
    (hc : current pc=.normalize bank) (hb : bank≠.work .trimTemp)
    (f : Store) (v : Local) (hf : f (.work .trimTemp)=[]) :
    ∃ ticks,ticks≤3*(f bank).length+4 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main pc),v,f⟩=
        some ⟨some (.main (nextPC pc)),putIO v none,
          Function.update f bank (binaryValue (f bank)).bits⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.main pc),v,f⟩≤
        200*(1+(f bank).length)^2 := by
  have hc' : ∀ l,program (.normalizeReverse pc l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (pairCode bank (.work .trimTemp))
        (Label.normalizeReverse pc) (.normalizeTrim pc) getIO putIO
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l) := by
    intro l
    simp only [program,hc]
  have ht := transfer_call bank (.work .trimTemp) hb
    (Label.normalizeReverse pc) (.normalizeTrim pc) hc' f v
  let g := Function.update (Function.update f bank []) (.work .trimTemp) (f bank).reverse
  have hg : g (.work .trimTemp)=(f bank).reverse := by simp [g]
  have hgb : g bank=[] := by simp [g,hb]
  have hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((f bank).length+1)
      ⟨some (.normalizeReverse pc 0),v,f⟩=
      some ⟨some (.normalizeTrim pc),putIO v none,g⟩ := by
    simpa only [hf,List.append_nil,g] using ht.1
  obtain ⟨ticks,hbound,htrim,hclock⟩ :=
    normalize_trim_run pc bank hc hb (f bank).reverse g (putIO v none) hg hgb
  have hp : Function.update (Function.update g (.work .trimTemp) []) bank
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.trim (f bank).reverse).reverse=
      Function.update f bank (binaryValue (f bank)).bits := by
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.trim_canonical,List.reverse_reverse,List.reverse_reverse]
    funext j
    by_cases hj : j=bank
    · subst j; simp
    · by_cases htj : j=.work .trimTemp
      · subst j; simp [g,hj,hf]
      · simp [g,hj,htj]
  have hdispatch : TM2.step program ⟨some (.main pc),v,f⟩=
      some ⟨some (.normalizeReverse pc 0),v,f⟩ := by
    simp only [TM2.step,program,hc,action,TM2.stepAux]
  refine ⟨((f bank).length+1)+ticks+1,?_,?_,?_⟩
  · simp only [List.length_reverse] at hbound
    omega
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hdispatch,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr,Option.bind_some]
    simpa only [put_io_put_io,hp] using htrim
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hdispatch]
    change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (((f bank).length+1)+ticks)
        ⟨some (.normalizeReverse pc 0),v,f⟩≤_
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add program _ _ _ _ hr]
    have hdispatchcost : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f=0 := by
      simp only [program,hc,action,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    rw [hdispatchcost,ht.2]
    simp only [hf,List.length_nil,List.length_reverse] at hclock ⊢
    nlinarith only [hclock,Nat.zero_le (f bank).length,
      Nat.zero_le ((f bank).length^2)]

theorem pair_frame_source (a b : Bank) (hab : a≠b) (f : Store)
    (hf : f b=[]) (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (pairCode a b) f (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair bits [])=
      Function.update f a bits := by
  let S := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (f a) []
  have hS : ∀ i,f (pairCode a b i)=S i := by
    intro i
    fin_cases i
    · rfl
    · exact hf
  have ht : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair bits []=Function.update S 0 bits := by
    simp only [S,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair_update_zero]
  rw [ht,frame_update_one _ f S (pair_code_injective a b hab) hS]
  rfl

theorem increment_action (pc : PC) (bank : Bank)
    (hc : current pc=.increment bank) (hb : bank≠.work .counterTemp)
    (f : Store) (v : Local) (n : ℕ) (hn : f bank=n.bits)
    (hf : f (.work .counterTemp)=[]) :
    ∃ ticks,ticks≤2*n.bits.length+4 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main pc),v,f⟩=
        some ⟨some (.main (nextPC pc)),putIO v none,
          Function.update f bank (n+1).bits⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.main pc),v,f⟩≤
        51*(1+n.bits.length)^2 := by
  obtain ⟨ticks,ht,hr,hclock⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.complete n.bits [] (getIO v)
  have hS : ∀ i,f (counterCode bank i)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair n.bits [] i := by
    intro i
    fin_cases i
    · exact hn
    · exact hf
  have hi : Function.Injective (counterCode bank) := pair_code_injective bank _ hb
  have hcall := io_call (counterCode bank) (Label.increment pc) (.main (nextPC pc))
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.program hi (fun l => by simp only [program,hc])
    f v _ _ hS .carry none ticks hr
  have hp : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (counterCode bank) f
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair ([].reverse++Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.word n.bits) [])=
      Function.update f bank (n+1).bits := by
    simp only [List.reverse_nil,List.nil_append,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.word_bits]
    exact pair_frame_source bank (.work .counterTemp) hb f hf (n+1).bits
  have hs : TM2.step program ⟨some (.main pc),v,f⟩=
      some ⟨some (.increment pc .carry),v,f⟩ := by
    simp only [TM2.step,program,hc,action,TM2.stepAux]
  refine ⟨ticks+1,by simp only [List.length_nil] at ht; omega,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some,hp] using hcall.1
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs]
    change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.increment pc .carry),v,f⟩≤_
    have hz : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f=0 := by
      simp only [program,hc,action,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    rw [hz,hcall.2]
    simp only [List.length_nil,Nat.add_zero] at hclock
    nlinarith only [hclock,Nat.zero_le n.bits.length,Nat.zero_le (n.bits.length^2)]

/-- Decrement returns a finite success flag. Its representation has the same
physical width, so normalization is charged separately when it is required. -/
theorem decrement_positive_action (pc : PC) (bank : Bank)
    (hc : current pc=.decrement bank) (hb : bank≠.work .counterTemp)
    (f : Store) (v : Local) (hf : f (.work .counterTemp)=[])
    (hn : 0<binaryValue (f bank)) :
    ∃ ticks bits,ticks≤2*(f bank).length+4 ∧ bits.length=(f bank).length ∧
      binaryValue bits+1=binaryValue (f bank) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main pc),v,f⟩=
        some ⟨some (.main (nextPC pc)),putCounter v (true,none),
          Function.update f bank bits⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.main pc),v,f⟩≤
        11*(1+(f bank).length)^2 := by
  obtain ⟨ticks,bits,ht,hlen,hvalue,hr,hclock⟩ :=
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.decrement_positive (f bank) (getCounter v) hn
  have hS : ∀ i,f (counterCode bank i)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (f bank) [] i := by
    intro i
    fin_cases i
    · rfl
    · exact hf
  have hi : Function.Injective (counterCode bank) := pair_code_injective bank _ hb
  have hcall := counter_call (counterCode bank) (Label.decrement pc)
    (.main (nextPC pc)) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.program hi (fun l => by simp only [program,hc])
    f v _ _ hS .borrow (true,none) ticks hr
  have hp : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (counterCode bank) f (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair bits [])=
      Function.update f bank bits := pair_frame_source bank _ hb f hf bits
  have hs : TM2.step program ⟨some (.main pc),v,f⟩=
      some ⟨some (.decrement pc .borrow),v,f⟩ := by
    simp only [TM2.step,program,hc,action,TM2.stepAux]
  refine ⟨ticks+1,bits,by omega,hlen,hvalue,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some,hp] using hcall.1
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs]
    change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.decrement pc .borrow),v,f⟩≤_
    have hz : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f=0 := by
      simp only [program,hc,action,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    rw [hz,hcall.2]
    nlinarith only [hclock,Nat.zero_le (f bank).length,
      Nat.zero_le ((f bank).length^2)]

theorem decrement_zero_action (pc : PC) (bank : Bank)
    (hc : current pc=.decrement bank) (hb : bank≠.work .counterTemp)
    (f : Store) (v : Local) (hf : f (.work .counterTemp)=[])
    (hn : binaryValue (f bank)=0) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (2*(f bank).length+3) ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (nextPC pc)),putCounter v (false,none),
        Function.update f bank (List.replicate (f bank).length true)⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (2*(f bank).length+3) ⟨some (.main pc),v,f⟩≤
      11*(1+(f bank).length)^2 := by
  have hS : ∀ i,f (counterCode bank i)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (f bank) [] i := by
    intro i
    fin_cases i
    · rfl
    · exact hf
  have hi : Function.Injective (counterCode bank) := pair_code_injective bank _ hb
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.decrement_zero (f bank) (getCounter v) hn
  have hcall := counter_call (counterCode bank) (Label.decrement pc)
    (.main (nextPC pc)) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.program hi (fun l => by simp only [program,hc])
    f v _ _ hS .borrow (false,none) _ hr.1
  have hp : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (counterCode bank) f
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (List.replicate (f bank).length true) [])=
      Function.update f bank (List.replicate (f bank).length true) :=
    pair_frame_source bank _ hb f hf _
  have hs : TM2.step program ⟨some (.main pc),v,f⟩=
      some ⟨some (.decrement pc .borrow),v,f⟩ := by
    simp only [TM2.step,program,hc,action,TM2.stepAux]
  constructor
  · rw [show 2*(f bank).length+3=(2*(f bank).length+2)+1 from by omega]
    simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some,hp] using hcall.1
  · rw [show 2*(f bank).length+3=(2*(f bank).length+2)+1 from by omega,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs]
    change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (2*(f bank).length+2)
        ⟨some (.decrement pc .borrow),v,f⟩≤_
    have hz : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f=0 := by
      simp only [program,hc,action,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    rw [hz,hcall.2]
    nlinarith only [hr.2,Nat.zero_le (f bank).length,
      Nat.zero_le ((f bank).length^2)]

theorem literal_action (pc : PC) (out : Bank) (value : Fin 16)
    (hc : current pc=.literal out value) (f : Store) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (nextPC pc)),v,
        Function.update f out ((natBits value.val).reverse++f out)⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some (.main pc),v,f⟩=
      1+(natBits value.val).length*(2*(f out).length+(natBits value.val).length+2) := by
  constructor
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,hc,action,literal,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,jump,TM2.stepAux]
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,hc,action,literal,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,jump,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,Nat.add_zero]

theorem jump_action (pc : PC) (s : Stage) (hc : current pc=.jump s)
    (f : Store) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (stagePC s)),v,f⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some (.main pc),v,f⟩=1 := by
  constructor
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,hc,action,jump,TM2.stepAux]
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,hc,action,jump,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,Nat.add_zero]

theorem halt_action (pc : PC) (hc : current pc=.halt) (f : Store) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main pc),v,f⟩=some ⟨none,v,f⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some (.main pc),v,f⟩=1 := by
  constructor
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,hc,action,TM2.stepAux]
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,hc,action,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,Nat.add_zero]

theorem copy_read_call (pc : PC) (source destination : Bank) (reverse : Bool)
    (hc : current pc=.copy source destination reverse)
    (hs : source≠.work .restore)
    (ho : (if reverse then destination else .work .copyBuffer)≠.work .restore)
    (hso : source≠(if reverse then destination else .work .copyBuffer))
    (f : Store) (v : Local) (hf : f (.work .restore)=[]) :
    let out := if reverse then destination else .work .copyBuffer
    let ret := if reverse then .main (nextPC pc) else .copyFinish pc 0
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (2*(f source).length+3)
      ⟨some (.copyRead pc .emit),v,f⟩=
      some ⟨some ret,putIO v none,
        Function.update f out ((f source).reverse++f out)⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (2*(f source).length+3)
      ⟨some (.copyRead pc .emit),v,f⟩=
      (f source).length*(5*(f source).length+2*(f out).length+12)+7 := by
  dsimp only
  let out : Bank := if reverse then destination else .work .copyBuffer
  let S := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple (f source) [] (f out)
  have hS : ∀ i,f (emitCode source out i)=S i := by
    intro i
    fin_cases i
    · rfl
    · exact hf
    · rfl
  have hi := emit_code_injective source out hs ho hso
  have hcall := io_call (emitCode source out) (Label.copyRead pc)
    (if reverse then .main (nextPC pc) else .copyFinish pc 0)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program hi (fun l => by simp only [program,hc,out])
    f v S _ hS .emit none _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete (f source) (f out) (getIO v)).1
  have hp : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple (f source) [] ((f source).reverse++f out)=
      Function.update S 2 ((f source).reverse++f out) := by
    simp only [S,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple_update_two]
  rw [hp,frame_update_one _ f S hi hS] at hcall
  exact ⟨hcall.1,hcall.2.trans (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete (f source) (f out) (getIO v)).2⟩

/-- A real COPY clears the destination, copies through the restoring program,
and, for normal orientation, pays a second reversing transfer. -/
theorem copy_action (pc : PC) (source destination : Bank) (reverse : Bool)
    (hc : current pc=.copy source destination reverse)
    (hsd : source≠destination) (hsr : source≠.work .restore)
    (hdr : destination≠.work .restore) (hsc : source≠.work .copyBuffer)
    (hdc : destination≠.work .copyBuffer)
    (f : Store) (v : Local) (hr : f (.work .restore)=[])
    (hbuf : f (.work .copyBuffer)=[]) :
    ∃ ticks,ticks≤3*(f source).length+(f destination).length+6 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main pc),v,f⟩=
        some ⟨some (.main (nextPC pc)),putIO v none,
          Function.update f destination (if reverse then (f source).reverse else f source)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks ⟨some (.main pc),v,f⟩≤
        200*(1+(f source).length+(f destination).length)^2 := by
  have hdcode : ∀ l,program (.copyClear pc l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => destination) (Label.copyClear pc)
        (.copyRead pc .emit) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l) := by
    intro l
    simp only [program,hc]
  have hd := drain_call destination (Label.copyClear pc) (.copyRead pc .emit) hdcode f v
  let g := Function.update f destination []
  let w := putIO v none
  have hgr : g (.work .restore)=[] := by simp [g,Ne.symm hdr,hr]
  have hgs : g source=f source := by simp [g,hsd]
  have hgb : g (.work .copyBuffer)=[] := by simp [g,Ne.symm hdc,hbuf]
  have hgd : g destination=[] := by simp [g]
  have hs : TM2.step program ⟨some (.main pc),v,f⟩=
      some ⟨some (.copyClear pc 0),v,f⟩ := by
    simp only [TM2.step,program,hc,action,TM2.stepAux]
  have hfirst : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((f destination).length+1)
      ⟨some (.copyClear pc 0),v,f⟩=some ⟨some (.copyRead pc .emit),w,g⟩ := hd.1
  have hdispatchclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f=0 := by
    simp only [program,hc,action,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
  cases reverse with
  | true =>
    have hcopy := copy_read_call pc source destination true hc hsr hdr hsd g w hgr
    simp only [ite_true,hgs,hgd,List.append_nil,List.length_nil] at hcopy
    refine ⟨((f destination).length+1)+(2*(f source).length+3)+1,by omega,?_,?_⟩
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hfirst,Option.bind_some]
      simpa only [g,w,put_io_put_io,Function.update_idem,eq_self_iff_true,ite_true] using hcopy.1
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs]
      change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f+
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (((f destination).length+1)+(2*(f source).length+3))
          ⟨some (.copyClear pc 0),v,f⟩≤_
      rw [hdispatchclock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add program _ _ _ _ hfirst,hd.2,hcopy.2]
      nlinarith only [Nat.zero_le (f source).length,Nat.zero_le (f destination).length,
        Nat.zero_le ((f source).length^2),Nat.zero_le ((f destination).length^2),
        Nat.zero_le ((f source).length*(f destination).length)]
  | false =>
    have hcopy := copy_read_call pc source destination false hc hsr
      (by decide : Bank.work Work.copyBuffer≠.work .restore) hsc g w hgr
    simp only [Bool.false_eq_true,ite_false,hgs,hgb,List.append_nil,List.length_nil] at hcopy
    let h := Function.update g (.work .copyBuffer) (f source).reverse
    let z := putIO w none
    have hcs : h (.work .copyBuffer)=(f source).reverse := by simp [h]
    have hcd : h destination=[] := by simp [h,hdc,hgd]
    have htcode : ∀ l,program (.copyFinish pc l)=
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (pairCode (.work .copyBuffer) destination)
          (Label.copyFinish pc) (.main (nextPC pc)) getIO putIO
            (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l) := by
      intro l
      simp only [program,hc]
    have ht := transfer_call (.work .copyBuffer) destination (Ne.symm hdc)
      (Label.copyFinish pc) (.main (nextPC pc)) htcode h z
    have hp : Function.update (Function.update h (.work .copyBuffer) []) destination
        ((h (.work .copyBuffer)).reverse++h destination)=
        Function.update f destination (f source) := by
      rw [hcs,hcd,List.reverse_reverse,List.append_nil]
      funext j
      by_cases hj : j=destination
      · subst j; simp
      · by_cases hb : j=.work .copyBuffer
        · subst j; simp [h,g,hj,hbuf]
        · simp [h,g,hj,hb]
    have htrans := ht.1
    rw [hp,hcs,List.length_reverse] at htrans
    have hmiddle : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (2*(f source).length+3)
        ⟨some (.copyRead pc .emit),w,g⟩=some ⟨some (.copyFinish pc 0),z,h⟩ := hcopy.1
    refine ⟨((f destination).length+1)+((2*(f source).length+3)+((f source).length+1))+1,
      by omega,?_,?_⟩
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hfirst,
        Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hmiddle,Option.bind_some]
      simpa only [z,w,put_io_put_io,Bool.false_eq_true,ite_false] using htrans
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs]
      change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f+
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (((f destination).length+1)+
          ((2*(f source).length+3)+((f source).length+1)))
          ⟨some (.copyClear pc 0),v,f⟩≤_
      rw [hdispatchclock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add program _ _ _ _ hfirst,hd.2,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add program _ _ _ _ hmiddle,hcopy.2]
      have hcost := ht.2
      rw [hcs,hcd,List.length_reverse,List.length_nil] at hcost
      rw [hcost]
      nlinarith only [Nat.zero_le (f source).length,Nat.zero_le (f destination).length,
        Nat.zero_le ((f source).length^2),Nat.zero_le ((f destination).length^2),
        Nat.zero_le ((f source).length*(f destination).length)]

/-- This local statement is exactly the body already present at every `set`
callee label. It is named only to state the subroutine's induction. -/
def setBody (value : Fin 16) (_ : Fin 1) :
    TM2.Stmt (fun _ : Fin 1 => Bool) (Fin 1) (Option Bool) :=
  .pop 0 (fun _ b => b)
    (.branch Option.isSome (.goto (fun _ => 0))
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits 0 value.val.bits.reverse .halt))

theorem set_body_run (value : Fin 16) (bits : Bits) (v : Option Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (setBody value) (bits.length+1)
      ⟨some 0,v,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits⟩=
      some ⟨none,none,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack value.val.bits⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (setBody value) (bits.length+1)
      ⟨some 0,v,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits⟩=
      bits.length^2+3*bits.length+3+
        value.val.bits.length*(value.val.bits.length+2) := by
  induction bits generalizing v with
  | nil =>
    constructor
    · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,setBody,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step]
    · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,setBody,TM2.stepAux,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
      omega
  | cons bit bits ih =>
    have hs : TM2.step (setBody value) ⟨some 0,v,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (bit::bits)⟩=
        some ⟨some 0,some bit,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits⟩ := by
      simp [TM2.step,setBody,TM2.stepAux]
    constructor
    · simpa only [List.length_cons,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using (ih (some bit)).1
    · rw [show (bit::bits).length+1=(bits.length+1)+1 from by simp,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs]
      change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (setBody value 0) v (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (bit::bits))+
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (setBody value) (bits.length+1)
          ⟨some 0,some bit,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits⟩=_
      rw [(ih (some bit)).2]
      simp [setBody,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
      ring

theorem set_action (pc : PC) (bank : Bank) (value : Fin 16)
    (hc : current pc=.set bank value) (f : Store) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((f bank).length+2) ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (nextPC pc)),putIO v none,
        Function.update f bank value.val.bits⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((f bank).length+2) ⟨some (.main pc),v,f⟩=
      (f bank).length^2+3*(f bank).length+4+
        value.val.bits.length*(value.val.bits.length+2) := by
  have hi : Function.Injective (fun _ : Fin 1 => bank) := by
    intro i j _
    exact Subsingleton.elim i j
  have hS : ∀ i : Fin 1,f bank=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (f bank) i := by
    intro i
    rfl
  have hcall := io_call (fun _ : Fin 1 => bank) (Label.set pc) (.main (nextPC pc))
    (setBody value) hi (fun l => by simp only [program,hc,setBody])
    f v _ _ hS 0 none _ (set_body_run value (f bank) (getIO v)).1
  have hp : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack value.val.bits=
      Function.update (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (f bank)) 0 value.val.bits := by
    simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack_update]
  rw [hp,frame_update_one _ f _ hi hS] at hcall
  have hs : TM2.step program ⟨some (.main pc),v,f⟩=
      some ⟨some (.set pc 0),v,f⟩ := by
    simp only [TM2.step,program,hc,action,TM2.stepAux]
  constructor
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hcall.1
  · rw [show (f bank).length+2=((f bank).length+1)+1 from by omega,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs]
    change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((f bank).length+1) ⟨some (.set pc 0),v,f⟩=_
    have hz : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f=0 := by
      simp only [program,hc,action,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    rw [hz,hcall.2,(set_body_run value (f bank) (getIO v)).2]
    omega

theorem clear_action (pc : PC) (bank : Bank)
    (hc : current pc=.clear bank) (f : Store) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((f bank).length+2) ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (nextPC pc)),putIO v none,Function.update f bank []⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((f bank).length+2) ⟨some (.main pc),v,f⟩=
      (f bank).length^2+3*(f bank).length+4 := by
  have hcall := drain_call bank (Label.clear pc) (.main (nextPC pc))
    (fun l => by simp only [program,hc]) f v
  have hs : TM2.step program ⟨some (.main pc),v,f⟩=
      some ⟨some (.clear pc 0),v,f⟩ := by
    simp only [TM2.step,program,hc,action,TM2.stepAux]
  constructor
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hcall.1
  · rw [show (f bank).length+2=((f bank).length+1)+1 from by omega,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hs]
    change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((f bank).length+1) ⟨some (.clear pc 0),v,f⟩=_
    have hz : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f=0 := by
      simp only [program,hc,action,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
    rw [hz,hcall.2]
    omega

theorem branch_action (pc : PC) (positive zero : Stage)
    (hc : current pc=.branch positive zero) (f : Store) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (stagePC (if v.counter.1 then positive else zero))),v,f⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some (.main pc),v,f⟩=1 := by
  cases h : v.counter.1 <;>
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,hc,action,
      jump,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,h]

theorem bit_cons_action (pc : PC) (bank : Bank) (one zero empty : Stage)
    (hc : current pc=.bit bank one zero empty) (f : Store) (v : Local)
    (bit : Bool) (bits : Bits) (hf : f bank=bit::bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (stagePC (if bit then one else zero))),putIO v (some bit),
        Function.update f bank bits⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some (.main pc),v,f⟩=2*bits.length+4 := by
  cases bit <;>
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,hc,action,
      jump,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hf,putIO] <;> omega

theorem bit_empty_action (pc : PC) (bank : Bank) (one zero empty : Stage)
    (hc : current pc=.bit bank one zero empty) (f : Store) (v : Local)
    (hf : f bank=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (stagePC empty)),putIO v none,f⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some (.main pc),v,f⟩=3 := by
  have hu := store_update_same f bank [] hf
  constructor
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,hc,action,jump,TM2.stepAux,hf,putIO,hu]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,hc,action,jump,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hf]

def putPair (v : Local) (a b : Bool) : Local :=
  {v with io:=some b,first:=a,second:=b}

theorem pair_cons_action (pc : PC) (bank : Bank) (present empty : Stage)
    (hc : current pc=.pair bank present empty) (f : Store) (v : Local)
    (a b : Bool) (bits : Bits) (hf : f bank=a::b::bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (stagePC present)),putPair v a b,
        Function.update f bank bits⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some (.main pc),v,f⟩=4*bits.length+9 := by
  constructor
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,hc,action,jump,TM2.stepAux,hf,putPair]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,hc,action,jump,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hf]
    omega

theorem pair_empty_action (pc : PC) (bank : Bank) (present empty : Stage)
    (hc : current pc=.pair bank present empty) (f : Store) (v : Local)
    (hf : f bank=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (stagePC empty)),putIO v none,f⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1 ⟨some (.main pc),v,f⟩=3 := by
  have hu := store_update_same f bank [] hf
  constructor
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,hc,action,jump,TM2.stepAux,hf,putIO,hu]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,hc,action,jump,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,hf]

def axisValue (reverse a b : Bool) : ℕ :=
  if reverse then (if a then 2 else 0)+(if b then 1 else 0)
  else (if a then 1 else 0)+(if b then 2 else 0)

theorem axis_action (pc : PC) (reverse : Bool) (out : Bank)
    (hc : current pc=.axis reverse out) (f : Store) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (nextPC pc)),v,
        Function.update f out
          ((natBits (axisValue reverse v.first v.second)).reverse++f out)⟩ := by
  cases reverse <;> cases h₁ : v.first <;> cases h₂ : v.second <;>
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,hc,action,axis,literal,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,jump,TM2.stepAux,h₁,h₂,axisValue]

theorem emit_nat_action_clock (pc : PC) (source out : Bank)
    (hc : current pc=.emitNat source out)
    (hs : source≠.work .restore) (ho : out≠.work .restore) (hso : source≠out)
    (f : Store) (v : Local) (n : ℕ)
    (hn : f source=n.bits) (hf : f (.work .restore)=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (4*n.bits.length+6) ⟨some (.main pc),v,f⟩=
      n.bits.length*(12*n.bits.length+4*(f out).length+28)+2*(f out).length+17 := by
  have h := emit_nat_call source out hs ho hso (Label.emitNat pc)
    (.main (nextPC pc)) (fun l => by simp only [program,hc]) f v n hn hf
  rw [show 4*n.bits.length+6=(4*n.bits.length+5)+1 from by omega,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,dispatch_emit pc source out hc f v]
  change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f+
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (4*n.bits.length+5)
      ⟨some (.emitNat pc .count),v,f⟩=_
  have hz : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (program (.main pc)) v f=0 := by
    simp only [program,hc,action,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
  rw [hz,h.2]
  omega

/-- Static natural fields used in a single finite gate template. Sources are
bank selectors, not supplied scalar values or a runtime syntax tree. -/
inductive Field where
  | literal (value : Fin 16)
  | natural (source : Bank)

def Field.toAction (out : Bank) : Field → Action
  | .literal value => .literal out value
  | .natural source => .emitNat source out

def Field.value (f : Store) : Field → ℕ
  | .literal value => value.val
  | .natural source => binaryValue (f source)

def Field.Safe (out : Bank) : Field → Prop
  | .literal _ => True
  | .natural source => source≠out ∧ source≠.work .restore

def Field.Canonical (f : Store) : Field → Prop
  | .literal _ => True
  | .natural source => f source=(binaryValue (f source)).bits

def Field.ticks (f : Store) : Field → ℕ
  | .literal _ => 1
  | .natural source => 4*(f source).length+6

def Field.clock (f : Store) (outLength : ℕ) : Field → ℕ
  | .literal value =>
      1+(natBits value.val).length*(2*outLength+(natBits value.val).length+2)
  | .natural source =>
      (f source).length*(12*(f source).length+4*outLength+28)+2*outLength+17

def fieldBytes (f : Store) (fields : List Field) : Bits :=
  fields.flatMap (fun field => natBits (field.value f))

def fieldClock (f : Store) : ℕ → List Field → ℕ
  | _,[] => 0
  | outLength,field::fields => field.clock f outLength+
      fieldClock f (outLength+(natBits (field.value f)).length) fields

def after (pc : PC) (n : ℕ) : PC := (nextPC^[n]) pc

@[simp] theorem after_zero (pc : PC) : after pc 0=pc := rfl
theorem after_succ (pc : PC) (n : ℕ) : after pc (n+1)=after (nextPC pc) n := by
  exact Function.iterate_succ_apply nextPC n pc

theorem field_update_value (field : Field) (out : Bank) (f : Store) (bits : Bits)
    (hs : field.Safe out) :
    field.value (Function.update f out bits)=field.value f := by
  cases field with
  | literal _ => rfl
  | natural source => simp only [Field.Safe] at hs; simp [Field.value,hs.1]

theorem field_update_ticks (field : Field) (out : Bank) (f : Store) (bits : Bits)
    (hs : field.Safe out) :
    field.ticks (Function.update f out bits)=field.ticks f := by
  cases field with
  | literal _ => rfl
  | natural source => simp only [Field.Safe] at hs; simp [Field.ticks,hs.1]

theorem field_update_canonical (field : Field) (out : Bank) (f : Store) (bits : Bits)
    (hs : field.Safe out) (hc : field.Canonical f) :
    field.Canonical (Function.update f out bits) := by
  cases field with
  | literal _ => trivial
  | natural source =>
    simp only [Field.Safe] at hs
    simpa only [Field.Canonical,Function.update_of_ne hs.1] using hc

theorem field_update_clock (field : Field) (out : Bank) (f : Store) (bits : Bits)
    (hs : field.Safe out) (n : ℕ) :
    field.clock (Function.update f out bits) n=field.clock f n := by
  cases field with
  | literal _ => rfl
  | natural source => simp only [Field.Safe] at hs; simp [Field.clock,hs.1]

theorem field_bytes_update (fields : List Field) (out : Bank) (f : Store) (bits : Bits)
    (hs : ∀ field ∈ fields,field.Safe out) :
    fieldBytes (Function.update f out bits) fields=fieldBytes f fields := by
  induction fields with
  | nil => rfl
  | cons field fields ih =>
    simp only [fieldBytes,List.flatMap_cons,
      field_update_value field out f bits (hs field (by simp))]
    rw [show fields.flatMap (fun field => natBits (field.value (Function.update f out bits)))=
        fields.flatMap (fun field => natBits (field.value f)) from
      ih (fun field hf => hs field (by simp [hf]))]

theorem field_clock_update (fields : List Field) (out : Bank) (f : Store) (bits : Bits)
    (hs : ∀ field ∈ fields,field.Safe out) (n : ℕ) :
    fieldClock (Function.update f out bits) n fields=fieldClock f n fields := by
  induction fields generalizing n with
  | nil => rfl
  | cons field fields ih =>
    simp only [fieldClock,field_update_clock field out f bits (hs field (by simp)),
      field_update_value field out f bits (hs field (by simp))]
    rw [ih (fun field hf => hs field (by simp [hf]))]

theorem field_ticks_update (fields : List Field) (out : Bank) (f : Store) (bits : Bits)
    (hs : ∀ field ∈ fields,field.Safe out) :
    (fields.map (Field.ticks (Function.update f out bits))).sum=
      (fields.map (Field.ticks f)).sum := by
  congr 1
  apply List.map_congr_left
  intro field hfield
  exact field_update_ticks field out f bits (hs field hfield)

def SameControl (v w : Local) : Prop :=
  w.first=v.first ∧ w.second=v.second ∧ w.counter=v.counter

theorem same_control_refl (v : Local) : SameControl v v := ⟨rfl,rfl,rfl⟩
theorem same_control_io (v : Local) (b : Option Bool) : SameControl v (putIO v b) :=
  ⟨rfl,rfl,rfl⟩
theorem same_control_trans {u v w : Local} (h : SameControl u v) (k : SameControl v w) :
    SameControl u w := ⟨k.1.trans h.1,k.2.1.trans h.2.1,k.2.2.trans h.2.2⟩

theorem field_action (pc : PC) (out : Bank) (field : Field)
    (hc : current pc=field.toAction out) (ho : out≠.work .restore)
    (hs : field.Safe out) (f : Store) (v : Local)
    (hf : f (.work .restore)=[]) (hcanon : field.Canonical f) :
    ∃ w,SameControl v w ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (field.ticks f) ⟨some (.main pc),v,f⟩=
        some ⟨some (.main (nextPC pc)),w,
          Function.update f out ((natBits (field.value f)).reverse++f out)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (field.ticks f) ⟨some (.main pc),v,f⟩=
        field.clock f (f out).length := by
  cases field with
  | literal value =>
    exact ⟨v,same_control_refl v,(literal_action pc out value hc f v).1,
      (literal_action pc out value hc f v).2⟩
  | natural source =>
    rcases hs with ⟨hso,hsr⟩
    let n := binaryValue (f source)
    have hn : f source=n.bits := hcanon
    have ht : n.bits.length=(f source).length := congrArg List.length hn.symm
    refine ⟨putIO v none,same_control_io v none,?_,?_⟩
    · simpa only [Field.ticks,Field.value,ht] using
        emit_nat_action pc source out hc hsr ho hso f v n hn hf
    · simpa only [Field.ticks,Field.clock,ht] using
        emit_nat_action_clock pc source out hc hsr ho hso f v n hn hf

/-- A fixed finite gate template is executed by the real consecutive table
addresses. The exact sum is over the actual dispatched subroutine clocks. -/
theorem fields_execution (pc : PC) (out : Bank) (fields : List Field)
    (hcode : ∀ i : Fin fields.length,
      current (after pc i.val)=(fields[i]).toAction out)
    (ho : out≠.work .restore) (hs : ∀ field ∈ fields,field.Safe out)
    (f : Store) (v : Local) (hf : f (.work .restore)=[])
    (hcanon : ∀ field ∈ fields,field.Canonical f) :
    ∃ w,SameControl v w ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((fields.map (Field.ticks f)).sum)
        ⟨some (.main pc),v,f⟩=
        some ⟨some (.main (after pc fields.length)),w,
          Function.update f out ((fieldBytes f fields).reverse++f out)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((fields.map (Field.ticks f)).sum)
        ⟨some (.main pc),v,f⟩=fieldClock f (f out).length fields := by
  induction fields generalizing pc f v with
  | nil =>
    refine ⟨v,same_control_refl v,?_,rfl⟩
    simp only [List.map_nil,List.sum_nil,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,List.length_nil,after_zero,
      fieldBytes,List.flatMap_nil,List.reverse_nil,List.nil_append]
    rw [store_update_same f out (f out) rfl]
  | cons field fields ih =>
    have hc : current pc=field.toAction out := by
      have hh := hcode 0
      change current pc = field.toAction out at hh
      exact hh
    obtain ⟨w,hw,hr,hclock⟩ := field_action pc out field hc ho
      (hs field (by simp)) f v hf (hcanon field (by simp))
    let g := Function.update f out ((natBits (field.value f)).reverse++f out)
    have hg : g (.work .restore)=[] := by simp [g,Ne.symm ho,hf]
    have htail : ∀ i : Fin fields.length,
        current (after (nextPC pc) i.val)=(fields[i]).toAction out := by
      intro i
      have h := hcode ⟨i.val+1,by simpa only [List.length_cons] using Nat.succ_lt_succ i.isLt⟩
      simpa [after_succ,List.getElem_cons_succ] using h
    have hs' : ∀ field ∈ fields,field.Safe out := fun field h => hs field (by simp [h])
    have hc' : ∀ field ∈ fields,field.Canonical g := by
      intro field h
      exact field_update_canonical field out f _ (hs' field h) (hcanon field (by simp [h]))
    obtain ⟨z,hz,hrtail,hctail⟩ := ih (nextPC pc) htail hs' g w hg hc'
    have hticks : (fields.map (Field.ticks g)).sum=(fields.map (Field.ticks f)).sum :=
      field_ticks_update fields out f _ hs'
    have hbytes : fieldBytes g fields=fieldBytes f fields :=
      field_bytes_update fields out f _ hs'
    have hcost : fieldClock g (g out).length fields=
        fieldClock f ((f out).length+(natBits (field.value f)).length) fields := by
      rw [field_clock_update fields out f _ hs']
      simp only [g,Function.update_self,List.length_append,List.length_reverse,Nat.add_comm]
    have hp : Function.update g out ((fieldBytes g fields).reverse++g out)=
        Function.update f out ((fieldBytes f (field::fields)).reverse++f out) := by
      rw [hbytes]
      simp only [g,Function.update_self,Function.update_idem,fieldBytes,List.flatMap_cons,
        List.reverse_append,List.append_assoc]
    refine ⟨z,same_control_trans hw hz,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons]
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr,Option.bind_some]
      rw [hticks] at hrtail
      simpa only [List.length_cons,after_succ,hp] using hrtail
    · simp only [List.map_cons,List.sum_cons]
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add program _ _ _ _ hr,hclock]
      rw [hticks] at hctail
      rw [hctail,hcost]
      rfl

def rotationFields (j : Fin 2) (inv : Bool) : List Field :=
  [.literal 7,.literal ⟨j.val,by omega⟩,
    .natural (.numeric (if j=0 then 89 else 100)),
    .natural (.numeric (if j=0 then 90 else 101)),
    .natural (.numeric (if j=0 then 91 else 102)),
    .literal (if inv then 1 else 0)]

theorem rotation_fields_lower (out : Bank) (j : Fin 2) (inv : Bool) :
    (rotationFields j inv).map (Field.toAction out)=rotation out j inv := rfl

def oneFields (tag : Fin 16) (wire : Bank) : List Field :=
  [.literal tag,.natural wire]

def cxFields (control target : Bank) : List Field :=
  [.literal 6,.natural control,.natural target]

def toffoliFields (position : Fin 15) (inverseEach : Bool) : List Field :=
  let a : Bank := .work .a
  let b : Bank := .work .b
  let t : Bank := .work .target
  let tg : Fin 16 := if inverseEach then 4 else 3
  let tdg : Fin 16 := if inverseEach then 3 else 4
  match position.val with
  | 0 => oneFields 1 t
  | 1 => cxFields b t
  | 2 => oneFields tdg t
  | 3 => cxFields a t
  | 4 => oneFields tg t
  | 5 => cxFields b t
  | 6 => oneFields tdg t
  | 7 => cxFields a t
  | 8 => oneFields tg b
  | 9 => oneFields tg t
  | 10 => oneFields 1 t
  | 11 => cxFields a b
  | 12 => oneFields tg a
  | 13 => oneFields tdg b
  | _ => cxFields a b

theorem toffoli_fields_lower (position : Fin 15) (inv : Bool) :
    (toffoliFields position inv).map (Field.toAction (.work .source))=
      toffoli position inv := by
  fin_cases position <;> rfl

theorem toffoli_fields_safe (position : Fin 15) (inv : Bool)
    (field : Field) (hf : field ∈ toffoliFields position inv) :
    field.Safe (.work .source) := by
  fin_cases position <;>
    simp only [toffoliFields,oneFields,cxFields,List.mem_cons,List.not_mem_nil,
      or_false] at hf <;> aesop (add simp [Field.Safe])

theorem toffoli_fields_canonical (position : Fin 15) (inv : Bool)
    (f : Store)
    (ha : f (.work .a)=(binaryValue (f (.work .a))).bits)
    (hb : f (.work .b)=(binaryValue (f (.work .b))).bits)
    (ht : f (.work .target)=(binaryValue (f (.work .target))).bits)
    (field : Field) (hf : field ∈ toffoliFields position inv) :
    field.Canonical f := by
  fin_cases position <;>
    simp only [toffoliFields,oneFields,cxFields,List.mem_cons,List.not_mem_nil,
      or_false] at hf
  all_goals
    rcases hf with rfl | hf
    · trivial
    · first
      | (subst field; first | exact ha | exact hb | exact ht)
      | (rcases hf with rfl | rfl <;> first | exact ha | exact hb | exact ht)

def upSuccessor (first : Bool) (position : Fin 15) : Stage :=
  if h : position.val<14 then .andUpEmit first ⟨position.val+1,by omega⟩
  else .andUpNext first

/-- Every one of the fifteen source positions executes its real tag and
address fields, followed by the finite-control jump to the next position. -/
theorem toffoli_up_position (first : Bool) (position : Fin 15)
    (f : Store) (v : Local) (hr : f (.work .restore)=[])
    (ha : f (.work .a)=(binaryValue (f (.work .a))).bits)
    (hb : f (.work .b)=(binaryValue (f (.work .b))).bits)
    (ht : f (.work .target)=(binaryValue (f (.work .target))).bits) :
    let fields := toffoliFields position true
    ∃ w,SameControl v w ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((fields.map (Field.ticks f)).sum+1)
        ⟨some (.main (stagePC (.andUpEmit first position))),v,f⟩=
        some ⟨some (.main (stagePC (upSuccessor first position))),w,
          Function.update f (.work .source)
            ((fieldBytes f fields).reverse++f (.work .source))⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((fields.map (Field.ticks f)).sum+1)
        ⟨some (.main (stagePC (.andUpEmit first position))),v,f⟩=
          fieldClock f (f (.work .source)).length fields+1 := by
  dsimp only
  let pc := stagePC (Stage.andUpEmit first position)
  let fields := toffoliFields position true
  have hcode : ∀ i : Fin fields.length,
      current (after pc i.val)=(fields[i]).toAction (.work .source) := by
    intro i
    fin_cases position <;> fin_cases i <;> rfl
  obtain ⟨w,hw,hfields,hclock⟩ := fields_execution pc (.work .source) fields hcode
    (by decide) (toffoli_fields_safe position true) f v hr
    (toffoli_fields_canonical position true f ha hb ht)
  let g := Function.update f (.work .source) ((fieldBytes f fields).reverse++f (.work .source))
  have hj : current (after pc fields.length)=.jump (upSuccessor first position) := by
    fin_cases position <;> rfl
  have hjump := jump_action (after pc fields.length) (upSuccessor first position) hj g w
  refine ⟨w,hw,?_,?_⟩
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hfields,Option.bind_some]
    exact hjump.1
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add program _ _ _ _ hfields,hclock,hjump.2]

def downSuccessor (position : Fin 15) : Stage :=
  if h : 0<position.val then .andDownEmit ⟨position.val-1,by omega⟩
  else .andDownNext

theorem toffoli_down_position (position : Fin 15)
    (f : Store) (v : Local) (hr : f (.work .restore)=[])
    (ha : f (.work .a)=(binaryValue (f (.work .a))).bits)
    (hb : f (.work .b)=(binaryValue (f (.work .b))).bits)
    (ht : f (.work .target)=(binaryValue (f (.work .target))).bits) :
    let fields := toffoliFields position false
    ∃ w,SameControl v w ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((fields.map (Field.ticks f)).sum+1)
        ⟨some (.main (stagePC (.andDownEmit position))),v,f⟩=
        some ⟨some (.main (stagePC (downSuccessor position))),w,
          Function.update f (.work .source)
            ((fieldBytes f fields).reverse++f (.work .source))⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ((fields.map (Field.ticks f)).sum+1)
        ⟨some (.main (stagePC (.andDownEmit position))),v,f⟩=
          fieldClock f (f (.work .source)).length fields+1 := by
  dsimp only
  let pc := stagePC (Stage.andDownEmit position)
  let fields := toffoliFields position false
  have hcode : ∀ i : Fin fields.length,
      current (after pc i.val)=(fields[i]).toAction (.work .source) := by
    intro i
    fin_cases position <;> fin_cases i <;> rfl
  obtain ⟨w,hw,hfields,hclock⟩ := fields_execution pc (.work .source) fields hcode
    (by decide) (toffoli_fields_safe position false) f v hr
    (toffoli_fields_canonical position false f ha hb ht)
  let g := Function.update f (.work .source) ((fieldBytes f fields).reverse++f (.work .source))
  have hj : current (after pc fields.length)=.jump (downSuccessor position) := by
    fin_cases position <;> rfl
  have hjump := jump_action (after pc fields.length) (downSuccessor position) hj g w
  refine ⟨w,hw,?_,?_⟩
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hfields,Option.bind_some]
    exact hjump.1
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add program _ _ _ _ hfields,hclock,hjump.2]

def ScratchClean (f : Store) : Prop :=
  f (.work .restore)=[] ∧ f (.work .copyBuffer)=[] ∧
    f (.work .counterTemp)=[] ∧ f (.work .trimTemp)=[]

theorem scratch_clean_update (f : Store) (hf : ScratchClean f) (bank : Bank)
    (hr : bank≠.work .restore) (hc : bank≠.work .copyBuffer)
    (hn : bank≠.work .counterTemp) (ht : bank≠.work .trimTemp) (bits : Bits) :
    ScratchClean (Function.update f bank bits) := by
  simpa only [ScratchClean,Function.update_of_ne (Ne.symm hr),
    Function.update_of_ne (Ne.symm hc),Function.update_of_ne (Ne.symm hn),
    Function.update_of_ne (Ne.symm ht)] using hf

theorem scratch_clean_out_word (f : Store) (hf : ScratchClean f) (adj : Bool) (bits : Bits) :
    ScratchClean (Function.update f (outWord adj) bits) := by
  cases adj <;>
    exact scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) bits

theorem axis_value_normal (a : Fin 4) :
    axisValue false (a.val.testBit 0) (a.val.testBit 1)=a.val := by
  fin_cases a <;> decide

theorem axis_value_reverse (a : Fin 4) :
    axisValue true (a.val.testBit 1) (a.val.testBit 0)=a.val := by
  fin_cases a <;> decide

theorem scratch_clean_wire (f : Store) (hf : ScratchClean f) (bits : Bits) :
    ScratchClean (Function.update f (.work .wire) bits) :=
  scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) bits

theorem next_after (pc : PC) (n : ℕ) : nextPC (after pc n)=after pc (n+1) :=
  (Function.iterate_succ_apply' nextPC n pc).symm

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilder
