import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilderExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordCodecModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilderWordExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilderSourcePipeline
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilder
open Turing




/-- The header is obtained by actually reading the supplied binary n. -/
theorem start_execution (f : Store) (v : Local) (n : ℕ)
    (hn : f (.meta 0)=n.bits) (hr : f (.work .restore)=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (4*n.bits.length+7)
      ⟨some (.main (stagePC .start)),v,f⟩=
      some ⟨some (.main (stagePC (.wordStart false))),putIO v none,
        Function.update f (.work .header) ((NativeWord.header n).reverse++f (.work .header))⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program (4*n.bits.length+7)
      ⟨some (.main (stagePC .start)),v,f⟩=
      n.bits.length*(12*n.bits.length+4*(f (.work .header)).length+28)+
        2*(f (.work .header)).length+18 := by
  let pc := stagePC Stage.start
  let g := Function.update f (.work .header) ((natBits n).reverse++f (.work .header))
  have hc : current pc=.emitNat (.meta 0) (.work .header) := rfl
  have hj : current (nextPC pc)=.jump (.wordStart false) := rfl
  have hemit := emit_nat_action pc (.meta 0) (.work .header) hc
    (by decide) (by decide) (by decide) f v n hn hr
  have hclock := emit_nat_action_clock pc (.meta 0) (.work .header) hc
    (by decide) (by decide) (by decide) f v n hn hr
  have hjump := jump_action (nextPC pc) (.wordStart false) hj g (putIO v none)
  constructor
  · rw [show 4*n.bits.length+7=(4*n.bits.length+6)+1 from by omega,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hemit,Option.bind_some]
    exact hjump.1
  · rw [show 4*n.bits.length+7=(4*n.bits.length+6)+1 from by omega,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.clock_add program _ _ _ _ hemit,hclock,hjump.2]

def finishStore (f : Store) : Store :=
  Function.update
    (Function.update
      (Function.update f (.work .mark) ((natBits 10).reverse++f (.work .mark)))
      (.work .forward) ((natBits 11).reverse++f (.work .forward)))
    (.work .backward) ((natBits 12).reverse++f (.work .backward))

/-- All three final one-record templates, the done jump and the halt are real
steps. No prepared output is loaded by this boundary theorem. -/
theorem finish_execution (f : Store) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 5 ⟨some (.main (stagePC .finish)),v,f⟩=
      some ⟨none,v,finishStore f⟩ := by
  let pc := stagePC Stage.finish
  let f₁ := Function.update f (.work .mark) ((natBits 10).reverse++f (.work .mark))
  let f₂ := Function.update f₁ (.work .forward) ((natBits 11).reverse++f₁ (.work .forward))
  let f₃ := Function.update f₂ (.work .backward) ((natBits 12).reverse++f₂ (.work .backward))
  have h₀ := literal_action pc (.work .mark) 10 rfl f v
  have h₁ := literal_action (nextPC pc) (.work .forward) 11 rfl f₁ v
  have h₂ := literal_action (nextPC (nextPC pc)) (.work .backward) 12 rfl f₂ v
  have h₃ := jump_action (nextPC (nextPC (nextPC pc))) .done rfl f₃ v
  have h₄ := halt_action (stagePC .done) rfl f₃ v
  have hframe : f₃=finishStore f := by
    simp only [f₃,f₂,f₁,finishStore]
    simp
  have hrun₀ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (nextPC pc)),v,f₁⟩ := h₀.1
  have hrun₁ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main (nextPC pc)),v,f₁⟩=
      some ⟨some (.main (nextPC (nextPC pc))),v,f₂⟩ := h₁.1
  have hrun₂ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main (nextPC (nextPC pc))),v,f₂⟩=
      some ⟨some (.main (nextPC (nextPC (nextPC pc)))),v,f₃⟩ := h₂.1
  have hrun₃ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some (.main (nextPC (nextPC (nextPC pc)))),v,f₃⟩=
      some ⟨some (.main (stagePC .done)),v,f₃⟩ := h₃.1
  rw [show 5=1+(1+(1+(1+1))) from rfl,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hrun₀,Option.bind_some,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hrun₁,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hrun₂,Option.bind_some,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hrun₃,Option.bind_some,h₄.1,hframe]


attribute [local irreducible] program Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun

def builderInput (numeric : Fin 191 → Bits) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (rounds : ℕ) : Store
  | .numeric i => numeric i
  | .meta i => NativeWord.metadata n p q i₀ rounds i
  | .work _ => []

def headerStore (f : Store) (n : ℕ) : Store :=
  Function.update f (.work .header) ((NativeWord.header n).reverse++f (.work .header))

theorem input_scratch (numeric : Fin 191 → Bits) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (rounds : ℕ) : ScratchClean (builderInput numeric n p q i₀ rounds) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem header_store_metadata (f : Store) (n : ℕ) (i : Fin 5) :
    headerStore f n (.meta i)=f (.meta i) := by simp [headerStore]

theorem header_store_numeric (f : Store) (n : ℕ) :
    numericView (headerStore f n)=numericView f := numeric_view_work_update f _ _

theorem header_store_scratch (f : Store) (hf : ScratchClean f) (n : ℕ) :
    ScratchClean (headerStore f n) :=
  scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _

def initialWordsCap (d n B : ℕ) : ℕ :=
  4*n.bits.length+7+twoWordCap d n (B+d*(4*n.bits.length+7))

theorem initial_words_execution (numeric : Fin 191 → Bits) (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n)
    (rounds : ℕ) (v : Local)
    (hc : RotationCanonical (builderInput numeric n p q i₀ rounds))
    (hp : PhaseSmall (builderInput numeric n p q i₀ rounds))
    (B : ℕ) (hB : ∀ bank,(builderInput numeric n p q i₀ rounds bank).length≤B) :
    ∃ ticks w,ticks ≤ initialWordsCap (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes program) n B ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some entry,v,builderInput numeric n p q i₀ rounds⟩=
        some ⟨some (.main (stagePC .sourceStart)),w,
          twoWordStore (headerStore (builderInput numeric n p q i₀ rounds) n) p q⟩ := by
  let f := builderInput numeric n p q i₀ rounds
  let g := headerStore f n
  let B₁ := B+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes program*(4*n.bits.length+7)
  have hn : f (.meta 0)=n.bits := rfl
  have hf : ScratchClean f := input_scratch numeric n p q i₀ rounds
  have hstart := (start_execution f v n hn hf.1).1
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (4*n.bits.length+7)
    ⟨some entry,v,builderInput numeric n p q i₀ rounds⟩=
      some ⟨some (.main (stagePC (.wordStart false))),putIO v none,g⟩ at hstart
  have hg : ScratchClean g := header_store_scratch f hf n
  have hnum : numericView g=numericView f := header_store_numeric f n
  have hcg : RotationCanonical g := by
    intro j field
    have he : g (rotationBank j field)=f (rotationBank j field) := congrFun hnum _
    simpa only [he] using hc j field
  have hpg : PhaseSmall g := by
    change binaryValue (numericView g 123)<4 ∧ binaryValue (numericView g 124)<4 ∧
      binaryValue (numericView g 125)<4
    rw [hnum]
    exact hp
  have hng : g (.meta 0)=n.bits := (header_store_metadata f n 0).trans hn
  have hpMeta : g (.meta 1)=axisScan true (List.ofFn p) := by
    simp [g,headerStore,f,builderInput,NativeWord.metadata,NativeWord.pauliBits,axisScan]
  have hqMeta : g (.meta 2)=axisScan true (List.ofFn q) := by
    simp [g,headerStore,f,builderInput,NativeWord.metadata,NativeWord.pauliBits,axisScan]
  have hBg : ∀bank,(g bank).length≤B₁ :=
    NativeWordMachine.fixed_program_final_lengths_le program (4*n.bits.length+7) B
      _ _ hstart hB
  obtain ⟨ticks,w,ht,hr⟩ := two_word_execution p q g (putIO v none)
    hg hcg hpg hng hpMeta hqMeta B₁ hBg
  refine ⟨4*n.bits.length+7+ticks,w,Nat.add_le_add_left ht _,?_⟩
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hstart,Option.bind_some]
  exact hr

theorem initial_words_source_work (numeric : Fin 191 → Bits) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    ∀ w∈[Work.m,.wire,.count,.a,.b,.target,.scan,.test],
      (twoWordStore (headerStore (builderInput numeric n p q i₀ rounds) n) p q
        (.work w)).length≤n+2 := by
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [two_word_frame _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [headerStore,builderInput]
  · rw [two_word_wire]
    exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le _
  · rw [two_word_frame _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [headerStore,builderInput]
  · rw [two_word_frame _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [headerStore,builderInput]
  · rw [two_word_frame _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [headerStore,builderInput]
  · rw [two_word_frame _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [headerStore,builderInput]
  · rw [two_word_scan]
    simp
  · rw [two_word_frame _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [headerStore,builderInput]


def fullBuilderCap (d n B : ℕ) : ℕ :=
  initialWordsCap d n B+100000000*(n+(n+2)+2)^3+5

def builderFactor (d : ℕ) : ℕ :=
  16+1000000000000000000000000000000*(d+1)^7*(11*d+1)+6400000000

theorem initial_words_cap_le (d n B : ℕ) :
    initialWordsCap d n B≤
      (11+1000000000000000000000000000000*(d+1)^7*(11*d+1))*(B+n+1)^5 := by
  let X := B+n+1
  let K := 1000000000000000000000000000000*(d+1)^7
  have hX : 1≤X := by dsimp only [X]; omega
  have hn : n+1≤X := by dsimp only [X]; omega
  have hl := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
  have hheader : 4*n.bits.length+7≤11*X := by dsimp only [X]; omega
  have hb : B+d*(4*n.bits.length+7)+n+1≤(11*d+1)*X := by
    have hm := Nat.mul_le_mul_left d hheader
    dsimp only [X] at hm ⊢
    nlinarith only [hm]
  have hu : (n+1)^4≤X^4 := Nat.pow_le_pow_left hn 4
  have hpow : X≤X^5 := by
    simpa using (Nat.pow_le_pow_right hX (show 1≤5 by decide))
  have ht := two_word_cap_le d n (B+d*(4*n.bits.length+7))
  have ht' : twoWordCap d n (B+d*(4*n.bits.length+7))≤K*(11*d+1)*X^5 := by
    calc
      _≤K*(n+1)^4*(B+d*(4*n.bits.length+7)+n+1) := ht
      _≤K*X^4*((11*d+1)*X) := Nat.mul_le_mul (Nat.mul_le_mul_left K hu) hb
      _=K*(11*d+1)*X^5 := by ring
  unfold initialWordsCap
  have hhead := hheader.trans (Nat.mul_le_mul_left 11 hpow)
  calc
    _≤11*X^5+K*(11*d+1)*X^5 := Nat.add_le_add hhead ht'
    _=(11+K*(11*d+1))*X^5 := by ring

theorem full_builder_cap_le (d n B : ℕ) :
    fullBuilderCap d n B≤builderFactor d*(B+n+1)^5 := by
  have hX : 1≤B+n+1 := by omega
  have hn : n+(n+2)+2≤4*(B+n+1) := by omega
  have hcube := Nat.pow_le_pow_left hn 3
  have hp : (B+n+1)^3≤(B+n+1)^5 := Nat.pow_le_pow_right hX (by decide)
  have hone : 1≤(B+n+1)^5 := Nat.one_le_pow 5 (B+n+1) hX
  have hs : 100000000*(n+(n+2)+2)^3≤6400000000*(B+n+1)^5 := by
    have hm := Nat.mul_le_mul_left 100000000 hcube
    nlinarith only [hm,Nat.mul_le_mul_left 6400000000 hp]
  have hi := initial_words_cap_le d n B
  unfold fullBuilderCap builderFactor
  nlinarith only [hi,hs,hone]



def builderFinal (numeric : Fin 191 → Bits) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (rounds : ℕ) : Store :=
  finishStore (sourceStore
    (twoWordStore (headerStore (builderInput numeric n p q i₀ rounds) n) p q) i₀)

theorem builder_final_numeric (numeric : Fin 191 → Bits) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) (i : Fin 191) :
    builderFinal numeric n p q i₀ rounds (.numeric i)=numeric i := by
  have hnum : numericView (headerStore (builderInput numeric n p q i₀ rounds) n)=numeric := by
    rw [header_store_numeric]
    rfl
  simpa [builderFinal,finishStore,sourceStore_numeric,numericView] using
    congrFun ((two_word_numeric _ p q).trans hnum) i

theorem builder_final_metadata (numeric : Fin 191 → Bits) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) (i : Fin 5) :
    builderFinal numeric n p q i₀ rounds (.meta i)=NativeWord.metadata n p q i₀ rounds i := by
  simp [builderFinal,finishStore,sourceStore_meta,two_word_metadata,
    header_store_metadata,builderInput]

def builderBuffers (numeric : Fin 191 → Bits) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) : Fin 7 → Bits :=
  ![NativeWord.header n,
    NativeWord.encodeBlock (NativeWord.expectedW numeric p q),
    NativeWord.encodeBlock (NativeWord.adjoint (NativeWord.expectedW numeric p q)),
    NativeWord.encodeBlock (NativeWord.source i₀),NativeWord.encodeBlock [.mark],
    NativeWord.encodeBlock [.forward],NativeWord.encodeBlock [.backward]]

theorem builder_final_outputs (numeric : Fin 191 → Bits) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) (i : Fin 7) :
    builderFinal numeric n p q i₀ rounds (outputBank i)=
      (builderBuffers numeric n p q i₀ i).reverse := by
  let f := builderInput numeric n p q i₀ rounds
  let g := headerStore f n
  let wordStore := twoWordStore g p q
  have hnum : numericView g=numeric := by
    rw [header_store_numeric]
    rfl
  have hw₀ : wordStore (.work .word)=
      (NativeWord.encodeBlock (NativeWord.expectedW numeric p q)).reverse := by
    have h := (two_word_output g p q).1
    rw [hnum] at h
    have he : g (.work .word)=[] := by simp [g,headerStore,f,builderInput]
    simpa only [he,List.append_nil] using h
  have hw₁ : wordStore (.work .adjointWord)=
      (NativeWord.encodeBlock (NativeWord.adjoint (NativeWord.expectedW numeric p q))).reverse := by
    have h := (two_word_output g p q).2
    rw [hnum] at h
    have he : g (.work .adjointWord)=[] := by simp [g,headerStore,f,builderInput]
    simpa only [he,List.append_nil] using h
  have hheader : wordStore (.work .header)=(NativeWord.header n).reverse := by
    dsimp only [wordStore]
    rw [two_word_frame g p q (.work .header) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [g,headerStore,Function.update_self,f,builderInput,List.append_nil]
  have hsourceEmpty : wordStore (.work .source)=[] := by
    dsimp only [wordStore]
    rw [two_word_frame g p q (.work .source) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [g,headerStore,f,builderInput]
  have hmarkEmpty : wordStore (.work .mark)=[] := by
    dsimp only [wordStore]
    rw [two_word_frame g p q (.work .mark) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [g,headerStore,f,builderInput]
  have hforwardEmpty : wordStore (.work .forward)=[] := by
    dsimp only [wordStore]
    rw [two_word_frame g p q (.work .forward) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [g,headerStore,f,builderInput]
  have hbackwardEmpty : wordStore (.work .backward)=[] := by
    dsimp only [wordStore]
    rw [two_word_frame g p q (.work .backward) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [g,headerStore,f,builderInput]
  change finishStore (sourceStore wordStore i₀) (outputBank i)=_
  fin_cases i <;>
    simp [outputBank,finishStore,sourceStore,hw₀,hw₁,hheader,hsourceEmpty,
      hmarkEmpty,hforwardEmpty,hbackwardEmpty,builderBuffers,
      NativeWord.encodeBlock,NativeWord.encodeOpcode,NativeWord.Opcode.fields]

theorem builder_factor_pos (d : ℕ) : 0<builderFactor d := by
  unfold builderFactor
  omega

/-- The one actual finite builder starts with only numerical tapes and the
five supplied metadata strings. Every buffer is generated by its real steps. -/
theorem builder_complete (numeric : Fin 191 → Bits) (n : ℕ) (p q : Fin n → Fin 4)
    (i₀ : Reg n) (rounds : ℕ) (v : Local)
    (hc : RotationCanonical (builderInput numeric n p q i₀ rounds))
    (hp : PhaseSmall (builderInput numeric n p q i₀ rounds))
    (B : ℕ) (hB : ∀ bank,(builderInput numeric n p q i₀ rounds bank).length≤B) :
    ∃ ticks w,ticks≤builderFactor (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes program)*(B+n+1)^5 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some entry,v,builderInput numeric n p q i₀ rounds⟩=
          some ⟨none,w,builderFinal numeric n p q i₀ rounds⟩ := by
  let f := builderInput numeric n p q i₀ rounds
  let g := headerStore f n
  let wordStore := twoWordStore g p q
  obtain ⟨wt,u,hwt,hwrun⟩ := initial_words_execution
    numeric n p q i₀ rounds v hc hp B hB
  have hf : ScratchClean f := input_scratch numeric n p q i₀ rounds
  have hg : ScratchClean g := header_store_scratch f hf n
  have hword : ScratchClean wordStore := two_word_scratch g hg p q
  have hn : wordStore (.meta 0)=n.bits := by
    dsimp only [wordStore,g]
    rw [two_word_metadata,header_store_metadata]
    rfl
  have hb : wordStore (.meta 3)=NativeWord.basisBits i₀ := by
    dsimp only [wordStore,g]
    rw [two_word_metadata,header_store_metadata]
    rfl
  have hwidth : SourceWorkBound wordStore (n+2) :=
    initial_words_source_work numeric n p q i₀ rounds
  obtain ⟨st,w,hst,hsrun⟩ := source_execution n i₀ (n+2) wordStore u hn hb hword hwidth
  have hfinish := finish_execution (sourceStore wordStore i₀) w
  have hsteps : wt+st+5≤fullBuilderCap (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes program) n B :=
    Nat.add_le_add_right (Nat.add_le_add hwt hst) 5
  refine ⟨wt+st+5,w,hsteps.trans (full_builder_cap_le _ _ _),?_⟩
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hwrun,Option.bind_some,hsrun,Option.bind_some]
  exact hfinish

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilder
