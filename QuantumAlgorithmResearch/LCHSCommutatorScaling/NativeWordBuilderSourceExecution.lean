import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilderExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilderSourceLemmas
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Real source-stage execution, with binary counters and scan stacks. All
frame conditions below are discharged from the preceding fixed builder run. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilder
open Turing




def basisScanOps : ℕ → Bits → List NativeWord.Opcode
  | _,[] => []
  | wire,b::bs => (if b then [.x wire] else []) ++ basisScanOps (wire-1) bs

theorem scratch_clean_source (f : Store) (hf : ScratchClean f) (bits : Bits) :
    ScratchClean (Function.update f (.work .source) bits) :=
  scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) bits

theorem scratch_clean_scan (f : Store) (hf : ScratchClean f) (bits : Bits) :
    ScratchClean (Function.update f (.work .scan) bits) :=
  scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) bits

/-- The paid two-field X record and its actual continuation. -/
theorem basis_emit_execution (last : Bool) (wire : ℕ) (f : Store) (v : Local)
    (hn : f (.work .wire)=wire.bits) (hr : f (.work .restore)=[]) :
    ∃ w,SameControl v w ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (4*wire.bits.length+8)
        ⟨some (.main (stagePC (.basisEmit last))),v,f⟩=
      some ⟨some (.main (stagePC (.basisAdvance last))),w,
        Function.update f (.work .source)
          ((NativeWord.encodeOpcode (.x wire)).reverse++f (.work .source))⟩ := by
  let pc := stagePC (Stage.basisEmit last)
  let fields : List Field := [.literal 2,.natural (.work .wire)]
  have hcode : ∀i : Fin fields.length,
      current (after pc i.val)=(fields[i]).toAction (.work .source) := by
    intro i
    fin_cases i <;> rfl
  have hs : ∀field∈fields,field.Safe (.work .source) := by
    simp [fields,Field.Safe]
  have hc : ∀field∈fields,field.Canonical f := by
    simp [fields,Field.Canonical,hn,binaryValue_bits]
  obtain ⟨w,hw,hemit,_⟩ := fields_execution pc (.work .source) fields hcode
    (by decide) hs f v hr hc
  have ht : (fields.map (Field.ticks f)).sum=4*wire.bits.length+7 := by
    simp [fields,Field.ticks,hn]
    omega
  have hb : fieldBytes f fields=NativeWord.encodeOpcode (.x wire) := by
    simp [fieldBytes,fields,Field.value,hn,binaryValue_bits,
      NativeWord.encodeOpcode,NativeWord.Opcode.fields]
  rw [ht,hb] at hemit
  let g := Function.update f (.work .source)
    ((NativeWord.encodeOpcode (.x wire)).reverse++f (.work .source))
  have hj : current (after pc 2)=.jump (.basisAdvance last) := rfl
  have hjump := jump_action (after pc 2) (.basisAdvance last) hj g w
  refine ⟨w,hw,?_⟩
  rw [show 4*wire.bits.length+8=(4*wire.bits.length+7)+1 from by omega,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hemit,Option.bind_some]
  exact hjump.1

/-- A successful decrement is followed by the frozen normalization call. -/
theorem basis_advance_execution (last : Bool) (wire : ℕ)
    (f : Store) (v : Local) (hn : f (.work .wire)=wire.bits)
    (hf : ScratchClean f) (hpos : 0<wire) :
    ∃ ticks w,ticks≤5*wire.bits.length+9 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC (.basisAdvance last))),v,f⟩=
      some ⟨some (.main (stagePC (.basisLoop last))),w,
        Function.update f (.work .wire) (wire-1).bits⟩ := by
  let pc := stagePC (Stage.basisAdvance last)
  have hc : current pc=.decrement (.work .wire) := rfl
  have hpositive : 0<binaryValue (f (.work .wire)) := by
    rw [hn,binaryValue_bits]
    exact hpos
  obtain ⟨ticks,bits,ht,hlen,hval,hr,_⟩ :=
    decrement_positive_action pc (.work .wire) hc (by decide) f v hf.2.2.1 hpositive
  rw [hn,binaryValue_bits] at hval
  have hb : binaryValue bits=wire-1 := by omega
  have hl : bits.length=wire.bits.length := by simpa only [hn] using hlen
  let g := Function.update f (.work .wire) bits
  let u := putCounter v (true,none)
  have hg : ScratchClean g := scratch_clean_wire f hf bits
  have hnorm : current (nextPC pc)=.normalize (.work .wire) := rfl
  obtain ⟨nticks,hnt,hnrun,_⟩ := normalize_action (nextPC pc) (.work .wire)
    hnorm (by decide) g u hg.2.2.2
  have hgb : g (.work .wire)=bits := by simp [g]
  rw [hgb,hb,Function.update_idem] at hnrun
  let final := Function.update f (.work .wire) (wire-1).bits
  let w := putIO u none
  have hj : current (nextPC (nextPC pc))=.jump (.basisLoop last) := rfl
  have hjump := jump_action (nextPC (nextPC pc)) (.basisLoop last) hj final w
  refine ⟨ticks+nticks+1,w,?_,?_⟩
  · rw [hn] at ht
    rw [hgb,hl] at hnt
    omega
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr,Option.bind_some,hnrun,Option.bind_some]
    exact hjump.1

/-- Scan every actual basis bit, charging zero bits and the final empty pop. -/
theorem basis_scan_execution (last : Bool) (bits : Bits) (wire : ℕ)
    (f : Store) (v : Local) (hs : f (.work .scan)=bits)
    (hn : f (.work .wire)=wire.bits) (hf : ScratchClean f)
    (hpos : bits.length<wire) :
    ∃ ticks w,ticks≤100*(bits.length+1)*(wire+bits.length+2) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC (.basisLoop last))),v,f⟩=
      some ⟨some (.main (stagePC (if last then .finish else .zeroPrefix))),w,
        Function.update
          (Function.update (Function.update f (.work .scan) []) (.work .source)
            ((NativeWord.encodeBlock (basisScanOps wire bits)).reverse++f (.work .source)))
          (.work .wire) (wire-bits.length).bits⟩ := by
  induction bits generalizing wire f v with
  | nil =>
    have he := bit_empty_action (stagePC (.basisLoop last)) (.work .scan)
      (.basisEmit last) (.basisAdvance last) (if last then .finish else .zeroPrefix)
      rfl f v hs
    have hp : Function.update
        (Function.update (Function.update f (.work .scan) []) (.work .source)
          ((NativeWord.encodeBlock (basisScanOps wire [])).reverse++f (.work .source)))
        (.work .wire) (wire-([] : Bits).length).bits=f := by
      simp only [basisScanOps,NativeWord.encodeBlock,List.flatMap_nil,
        List.reverse_nil,List.nil_append,List.length_nil,Nat.sub_zero]
      rw [store_update_same f (.work .scan) [] hs,
        store_update_same f (.work .source) (f (.work .source)) rfl,
        store_update_same f (.work .wire) wire.bits hn]
    refine ⟨1,putIO v none,by simp; omega,?_⟩
    rw [hp]
    exact he.1
  | cons bit bits ih =>
    have hp := bit_cons_action (stagePC (.basisLoop last)) (.work .scan)
      (.basisEmit last) (.basisAdvance last) (if last then .finish else .zeroPrefix)
      rfl f v bit bits hs
    let g := Function.update f (.work .scan) bits
    let u := putIO v (some bit)
    have hg : ScratchClean g := scratch_clean_scan f hf bits
    have hgn : g (.work .wire)=wire.bits := by simp [g,hn]
    let emitted := if bit then [NativeWord.Opcode.x wire] else []
    let h := Function.update g (.work .source)
      ((NativeWord.encodeBlock emitted).reverse++g (.work .source))
    have hrecord : ∃ eticks ew,eticks≤4*wire.bits.length+8 ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program eticks
          ⟨some (.main (stagePC (if bit then .basisEmit last else .basisAdvance last))),u,g⟩=
        some ⟨some (.main (stagePC (.basisAdvance last))),ew,h⟩ := by
      cases bit with
      | false =>
        refine ⟨0,u,by omega,?_⟩
        have he : h=g := by
          change Function.update g (.work .source) (g (.work .source))=g
          exact store_update_same g (.work .source) (g (.work .source)) rfl
        rw [he]
        rfl
      | true =>
        obtain ⟨ew,_,he⟩ := basis_emit_execution last wire g u hgn hg.1
        refine ⟨4*wire.bits.length+8,ew,le_rfl,?_⟩
        simpa only [h,emitted,ite_true,NativeWord.encodeBlock,List.flatMap_cons,
          List.flatMap_nil,List.append_nil] using he
    obtain ⟨eticks,ew,het,herun⟩ := hrecord
    have hh : ScratchClean h := scratch_clean_source g hg _
    have hhn : h (.work .wire)=wire.bits := by simp [h,hgn]
    obtain ⟨aticks,aw,hat,harun⟩ := basis_advance_execution last wire h ew hhn hh
      (by simp only [List.length_cons] at hpos; omega)
    let next := Function.update h (.work .wire) (wire-1).bits
    have hnext : ScratchClean next := scratch_clean_wire h hh _
    have hnexts : next (.work .scan)=bits := by simp [next,h,g]
    have hnextn : next (.work .wire)=(wire-1).bits := by simp [next]
    obtain ⟨ticks,w,ht,hr⟩ := ih (wire-1) next aw hnexts hnextn hnext
      (by simp only [List.length_cons] at hpos; omega)
    have hfinal : Function.update
        (Function.update (Function.update next (.work .scan) []) (.work .source)
          ((NativeWord.encodeBlock (basisScanOps (wire-1) bits)).reverse++
            next (.work .source))) (.work .wire) (wire-1-bits.length).bits =
        Function.update
          (Function.update (Function.update f (.work .scan) []) (.work .source)
            ((NativeWord.encodeBlock (basisScanOps wire (bit::bits))).reverse++
              f (.work .source))) (.work .wire) (wire-(bit::bits).length).bits := by
      have hw : wire-1-bits.length=wire-(bit::bits).length := by
        simp only [List.length_cons]
        omega
      rw [hw]
      funext bank
      by_cases hbw : bank=.work .wire
      · subst bank; simp
      · by_cases hbs : bank=.work .source
        · subst bank
          simp [next,h,g,basisScanOps,emitted,NativeWord.encodeBlock,
            List.flatMap_append,List.reverse_append,List.append_assoc]
        · by_cases hscan : bank=.work .scan
          · subst bank; simp
          · simp [next,h,g,hbw,hbs,hscan]
    refine ⟨1+(eticks+(aticks+ticks)),w,?_,?_⟩
    · have hbits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le wire
      have hsize : wire-1+bits.length+2≤wire+(bit::bits).length+2 := by
        simp only [List.length_cons]
        omega
      have hrecursive := ht.trans (Nat.mul_le_mul_left (100*(bits.length+1)) hsize)
      simp only [List.length_cons] at hrecursive ⊢
      nlinarith only [hrecursive,het,hat,hbits,Nat.zero_le wire,Nat.zero_le bits.length]
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hp.1,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,herun,Option.bind_some,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,harun,Option.bind_some]
      simpa only [hfinal] using hr

/-- Each flip reads its normalized counter before emitting a real X record. -/
theorem flip_emit_execution (second : Bool) (f : Store) (v : Local)
    (hf : ScratchClean f) :
    let count := binaryValue (f (.work .count))
    ∃ ticks w,ticks≤7*(f (.work .count)).length+12 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC (.flipEmit second))),v,f⟩=
      some ⟨some (.main (stagePC (.flipLoop second))),w,
        Function.update (Function.update f (.work .count) count.bits) (.work .source)
          ((NativeWord.encodeOpcode (.x count)).reverse++f (.work .source))⟩ := by
  dsimp only
  let pc := stagePC (Stage.flipEmit second)
  let count := binaryValue (f (.work .count))
  obtain ⟨nticks,hnt,hnrun,_⟩ := normalize_action pc (.work .count) rfl
    (by decide) f v hf.2.2.2
  let g := Function.update f (.work .count) count.bits
  let u := putIO v none
  have hg : ScratchClean g :=
    scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
  let fields : List Field := [.literal 2,.natural (.work .count)]
  have hcode : ∀i : Fin fields.length,
      current (after (nextPC pc) i.val)=(fields[i]).toAction (.work .source) := by
    intro i
    fin_cases i <;> rfl
  have hs : ∀field∈fields,field.Safe (.work .source) := by simp [fields,Field.Safe]
  have hc : ∀field∈fields,field.Canonical g := by
    simp [fields,Field.Canonical,g,binaryValue_bits]
  obtain ⟨w,_,hr,_⟩ := fields_execution (nextPC pc) (.work .source) fields hcode
    (by decide) hs g u hg.1 hc
  have ht : (fields.map (Field.ticks g)).sum=4*count.bits.length+7 := by
    simp [fields,Field.ticks,g]
    omega
  have hb : fieldBytes g fields=NativeWord.encodeOpcode (.x count) := by
    simp [fieldBytes,fields,Field.value,g,binaryValue_bits,
      NativeWord.encodeOpcode,NativeWord.Opcode.fields]
  rw [ht,hb] at hr
  let out := Function.update g (.work .source)
    ((NativeWord.encodeOpcode (.x count)).reverse++f (.work .source))
  have hout : g (.work .source)=f (.work .source) := by simp [g]
  rw [hout] at hr
  have hj : current (after (nextPC pc) 2)=.jump (.flipLoop second) := rfl
  have hjump := jump_action (after (nextPC pc) 2) (.flipLoop second) hj out w
  refine ⟨nticks+(4*count.bits.length+7)+1,w,?_,?_⟩
  · have hl : count.bits.length≤(f (.work .count)).length :=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.canonical_length _
    omega
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hnrun,Option.bind_some,hr,Option.bind_some]
    exact hjump.1

private theorem descendingX_succ (m : ℕ) :
    NativeWord.descendingX (m+1)=[NativeWord.Opcode.x m]++NativeWord.descendingX m := by
  simp only [NativeWord.descendingX,List.range_succ,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.map_append,List.map_cons,
    List.map_nil]

/-- The full decrement-controlled flip loop, including its paid zero test. -/
theorem flip_loop_execution (second : Bool) (count : ℕ) (f : Store) (v : Local)
    (hn : f (.work .count)=count.bits) (hf : ScratchClean f) :
    ∃ ticks w,ticks≤100*(count+1)^2 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC (.flipLoop second))),v,f⟩=
      some ⟨some (.main (stagePC (if second then .basisStart true else .andUpStart))),w,
        Function.update (Function.update f (.work .count) []) (.work .source)
          ((NativeWord.encodeBlock (NativeWord.descendingX count)).reverse++
            f (.work .source))⟩ := by
  induction count generalizing f v with
  | zero =>
    have hz : f (.work .count)=[] := hn
    have hc : binaryValue (f (.work .count))=0 := by simp [hz,binaryValue]
    have hd := decrement_zero_action (stagePC (.flipLoop second)) (.work .count)
      rfl (by decide) f v hf.2.2.1 hc
    have hframe : Function.update f (.work .count)
        (List.replicate (f (.work .count)).length true)=f := by
      simp only [hz,List.length_nil,List.replicate_zero]
      exact store_update_same f _ [] hz
    rw [hframe] at hd
    simp only [hz,List.length_nil] at hd
    have hb := branch_action (nextPC (stagePC (.flipLoop second)))
      (.flipEmit second) (if second then .basisStart true else .andUpStart)
      rfl f (putCounter v (false,none))
    have hfinal : Function.update (Function.update f (.work .count) []) (.work .source)
        ((NativeWord.encodeBlock (NativeWord.descendingX 0)).reverse++f (.work .source))=f := by
      simp only [NativeWord.descendingX,List.range_zero,List.reverse_nil,List.map_nil,
        NativeWord.encodeBlock,List.flatMap_nil,List.nil_append]
      rw [store_update_same f _ [] hz,store_update_same f _ _ rfl]
    refine ⟨4,putCounter v (false,none),by norm_num,?_⟩
    rw [hfinal,show 4=3+1 from rfl,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hd.1,Option.bind_some]
    simpa only [putCounter,Bool.false_eq_true,ite_false] using hb.1
  | succ count ih =>
    have hpos : 0<binaryValue (f (.work .count)) := by rw [hn,binaryValue_bits]; omega
    obtain ⟨dticks,bits,hdt,hlen,hvalue,hdrun,_⟩ :=
      decrement_positive_action (stagePC (.flipLoop second)) (.work .count)
        rfl (by decide) f v hf.2.2.1 hpos
    rw [hn,binaryValue_bits] at hvalue
    have hbval : binaryValue bits=count := by omega
    have hbLen : bits.length=(count+1).bits.length := by simpa only [hn] using hlen
    let g := Function.update f (.work .count) bits
    let u := putCounter v (true,none)
    have hg : ScratchClean g :=
      scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
    have hbranch := branch_action (nextPC (stagePC (.flipLoop second)))
      (.flipEmit second) (if second then .basisStart true else .andUpStart) rfl g u
    have hbranchRun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
        ⟨some (.main (nextPC (stagePC (.flipLoop second)))),u,g⟩=
        some ⟨some (.main (stagePC (.flipEmit second))),u,g⟩ := by
      simpa only [u,putCounter,ite_true] using hbranch.1
    obtain ⟨eticks,ew,het,herun⟩ := flip_emit_execution second g u hg
    have hgc : binaryValue (g (.work .count))=count := by simp [g,hbval]
    have hgs : g (.work .source)=f (.work .source) := by simp [g]
    rw [hgc,hgs,Function.update_idem] at herun
    let h := Function.update (Function.update f (.work .count) count.bits) (.work .source)
      ((NativeWord.encodeOpcode (.x count)).reverse++f (.work .source))
    have hh : ScratchClean h := scratch_clean_source _
      (scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _) _
    have hhn : h (.work .count)=count.bits := by simp [h]
    obtain ⟨ticks,w,ht,hr⟩ := ih h ew hhn hh
    have hfinal : Function.update (Function.update h (.work .count) []) (.work .source)
        ((NativeWord.encodeBlock (NativeWord.descendingX count)).reverse++h (.work .source))=
        Function.update (Function.update f (.work .count) []) (.work .source)
          ((NativeWord.encodeBlock (NativeWord.descendingX (count+1))).reverse++
            f (.work .source)) := by
      funext bank
      by_cases hs : bank=.work .source
      · subst bank
        simp [h,descendingX_succ,NativeWord.encodeBlock,
          List.reverse_append,List.append_assoc]
      · by_cases hc : bank=.work .count
        · subst bank; simp [h]
        · simp [h,hs,hc]
    refine ⟨dticks+(1+(eticks+ticks)),w,?_,?_⟩
    · rw [hn] at hdt
      have hgl : (g (.work .count)).length=(count+1).bits.length := by simp [g,hbLen]
      rw [hgl] at het
      have hbits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (count+1)
      nlinarith only [hdt,het,ht,hbits,Nat.zero_le count]
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hdrun,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hbranchRun,
        Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,herun,Option.bind_some]
      simpa only [hfinal] using hr

def sourcePositionStage (up first : Bool) (p : Fin 15) : Stage :=
  if up then .andUpEmit first p else .andDownEmit p
def sourcePositionAfter (up first : Bool) (p : Fin 15) : Stage :=
  if up then upSuccessor first p else downSuccessor p
def sourcePositionsHead (up first : Bool) : List (Fin 15) → Stage
  | [] => if up then .andUpNext first else .andDownNext
  | p::_ => sourcePositionStage up first p
def SourcePositionsFollow (up first : Bool) : List (Fin 15) → Prop
  | [] => True
  | p::ps => sourcePositionAfter up first p=sourcePositionsHead up first ps ∧
      SourcePositionsFollow up first ps
instance sourcePositionsFollowDecidable (up first : Bool) (ps : List (Fin 15)) :
    Decidable (SourcePositionsFollow up first ps) := by
  induction ps with
  | nil => exact isTrue True.intro
  | cons p ps ih =>
    letI : Decidable (SourcePositionsFollow up first ps) := ih
    change Decidable (sourcePositionAfter up first p=sourcePositionsHead up first ps ∧
      SourcePositionsFollow up first ps)
    infer_instance
def sourcePositionsBytes (f : Store) (up : Bool) (ps : List (Fin 15)) : Bits :=
  ps.flatMap (fun p => fieldBytes f (toffoliFields p up))
def sourcePositionsTicks (f : Store) (up : Bool) (ps : List (Fin 15)) : ℕ :=
  (ps.map (fun p => ((toffoliFields p up).map (Field.ticks f)).sum+1)).sum

theorem source_position_execution (up first : Bool) (p : Fin 15)
    (f : Store) (v : Local) (hr : f (.work .restore)=[])
    (ha : f (.work .a)=(binaryValue (f (.work .a))).bits)
    (hb : f (.work .b)=(binaryValue (f (.work .b))).bits)
    (ht : f (.work .target)=(binaryValue (f (.work .target))).bits) :
    ∃w,SameControl v w ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (((toffoliFields p up).map (Field.ticks f)).sum+1)
        ⟨some (.main (stagePC (sourcePositionStage up first p))),v,f⟩=
      some ⟨some (.main (stagePC (sourcePositionAfter up first p))),w,
        Function.update f (.work .source)
          ((fieldBytes f (toffoliFields p up)).reverse++f (.work .source))⟩ := by
  cases up
  · obtain ⟨w,hw,hre,_⟩ := toffoli_down_position p f v hr ha hb ht
    exact ⟨w,hw,hre⟩
  · obtain ⟨w,hw,hre,_⟩ := toffoli_up_position first p f v hr ha hb ht
    exact ⟨w,hw,hre⟩

theorem source_positions_bytes_update (f : Store) (bits : Bits) (up : Bool)
    (ps : List (Fin 15)) :
    sourcePositionsBytes (Function.update f (.work .source) bits) up ps=
      sourcePositionsBytes f up ps := by
  unfold sourcePositionsBytes
  congr 1
  funext p
  exact field_bytes_update _ _ f bits (toffoli_fields_safe p up)

theorem source_positions_ticks_update (f : Store) (bits : Bits) (up : Bool)
    (ps : List (Fin 15)) :
    sourcePositionsTicks (Function.update f (.work .source) bits) up ps=
      sourcePositionsTicks f up ps := by
  unfold sourcePositionsTicks
  congr 2
  funext p
  rw [field_ticks_update _ _ f bits (toffoli_fields_safe p up)]

theorem source_positions_execution (up first : Bool) (ps : List (Fin 15))
    (hfollow : SourcePositionsFollow up first ps) (f : Store) (v : Local)
    (hr : f (.work .restore)=[])
    (ha : f (.work .a)=(binaryValue (f (.work .a))).bits)
    (hb : f (.work .b)=(binaryValue (f (.work .b))).bits)
    (ht : f (.work .target)=(binaryValue (f (.work .target))).bits) :
    ∃w,SameControl v w ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (sourcePositionsTicks f up ps)
        ⟨some (.main (stagePC (sourcePositionsHead up first ps))),v,f⟩=
      some ⟨some (.main (stagePC (if up then .andUpNext first else .andDownNext))),w,
        Function.update f (.work .source)
          ((sourcePositionsBytes f up ps).reverse++f (.work .source))⟩ := by
  induction ps generalizing f v with
  | nil =>
    refine ⟨v,same_control_refl v,?_⟩
    simp only [sourcePositionsTicks,List.map_nil,List.sum_nil,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,
      sourcePositionsHead,sourcePositionsBytes,List.flatMap_nil,List.reverse_nil,
      List.nil_append]
    rw [store_update_same f _ _ rfl]
  | cons p ps ih =>
    obtain ⟨w,hw,hstep⟩ := source_position_execution up first p f v hr ha hb ht
    let bytes := fieldBytes f (toffoliFields p up)
    let g := Function.update f (.work .source) (bytes.reverse++f (.work .source))
    have hgr : g (.work .restore)=[] := by simp [g,hr]
    have hga : g (.work .a)=(binaryValue (g (.work .a))).bits := by simpa [g] using ha
    have hgb : g (.work .b)=(binaryValue (g (.work .b))).bits := by simpa [g] using hb
    have hgt : g (.work .target)=(binaryValue (g (.work .target))).bits := by simpa [g] using ht
    obtain ⟨z,hz,htail⟩ := ih hfollow.2 g w hgr hga hgb hgt
    rw [source_positions_ticks_update] at htail
    have hfinal : Function.update g (.work .source)
        ((sourcePositionsBytes g up ps).reverse++g (.work .source))=
        Function.update f (.work .source)
          ((sourcePositionsBytes f up (p::ps)).reverse++f (.work .source)) := by
      rw [source_positions_bytes_update]
      simp only [g,Function.update_self,Function.update_idem,sourcePositionsBytes,
        List.flatMap_cons,List.reverse_append,List.append_assoc,bytes]
    refine ⟨z,same_control_trans hw hz,?_⟩
    simp only [sourcePositionsTicks,List.map_cons,List.sum_cons,sourcePositionsHead]
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hstep,Option.bind_some,hfollow.1]
    simpa only [sourcePositionsTicks, List.map_cons, List.sum_cons, hfinal] using htail

theorem source_positions_up_follow (first : Bool) :
    SourcePositionsFollow true first (List.finRange 15) := by cases first <;> decide
theorem source_positions_down_follow (first : Bool) :
    SourcePositionsFollow false first (List.finRange 15).reverse := by cases first <;> decide

theorem source_positions_up_bytes (f : Store) :
    sourcePositionsBytes f true (List.finRange 15)=
      NativeWord.encodeBlock ((NativeWord.toffoli
        (binaryValue (f (.work .a))) (binaryValue (f (.work .b)))
        (binaryValue (f (.work .target)))).map NativeWord.Opcode.adjoint) := by rfl

theorem source_positions_down_bytes (f : Store) :
    sourcePositionsBytes f false (List.finRange 15).reverse=
      NativeWord.encodeBlock ((NativeWord.toffoli
        (binaryValue (f (.work .a))) (binaryValue (f (.work .b)))
        (binaryValue (f (.work .target)))).reverse) := by rfl

theorem toffoli_up_execution (first : Bool) (f : Store) (v : Local)
    (hr : f (.work .restore)=[])
    (ha : f (.work .a)=(binaryValue (f (.work .a))).bits)
    (hb : f (.work .b)=(binaryValue (f (.work .b))).bits)
    (ht : f (.work .target)=(binaryValue (f (.work .target))).bits) :
    ∃w,SameControl v w ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (sourcePositionsTicks f true (List.finRange 15))
        ⟨some (.main (stagePC (.andUpEmit first 0))),v,f⟩=
      some ⟨some (.main (stagePC (.andUpNext first))),w,
        Function.update f (.work .source)
          ((NativeWord.encodeBlock ((NativeWord.toffoli
            (binaryValue (f (.work .a))) (binaryValue (f (.work .b)))
            (binaryValue (f (.work .target)))).map NativeWord.Opcode.adjoint)).reverse++
              f (.work .source))⟩ := by
  have h := source_positions_execution true first (List.finRange 15)
    (source_positions_up_follow first) f v hr ha hb ht
  rw [source_positions_up_bytes] at h
  simpa only [sourcePositionsHead, sourcePositionStage, List.finRange,
    List.ofFn_succ, Fin.cons_zero, if_true] using h

theorem toffoli_down_execution (f : Store) (v : Local)
    (hr : f (.work .restore)=[])
    (ha : f (.work .a)=(binaryValue (f (.work .a))).bits)
    (hb : f (.work .b)=(binaryValue (f (.work .b))).bits)
    (ht : f (.work .target)=(binaryValue (f (.work .target))).bits) :
    ∃w,SameControl v w ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (sourcePositionsTicks f false (List.finRange 15).reverse)
        ⟨some (.main (stagePC (.andDownEmit 14))),v,f⟩=
      some ⟨some (.main (stagePC .andDownNext)),w,
        Function.update f (.work .source)
          ((NativeWord.encodeBlock ((NativeWord.toffoli
            (binaryValue (f (.work .a))) (binaryValue (f (.work .b)))
            (binaryValue (f (.work .target)))).reverse)).reverse++f (.work .source))⟩ := by
  have h := source_positions_execution false false (List.finRange 15).reverse
    (source_positions_down_follow false) f v hr ha hb ht
  rw [source_positions_down_bytes] at h
  have hhead : sourcePositionsHead false false (List.finRange 15).reverse =
      .andDownEmit 14 := by decide
  rw [hhead] at h
  simpa only [Bool.false_eq_true, if_false] using h


/-- The concrete adjacent decrement and normalize calls, including zero.
This is used at all three central/downward arithmetic registers. -/
theorem canonical_decrement_execution (pc : PC) (bank : Bank) (value : ℕ)
    (hd : current pc=.decrement bank)
    (hnorm : current (nextPC pc)=.normalize bank)
    (hc : bank≠.work .counterTemp) (ht : bank≠.work .trimTemp)
    (f : Store) (v : Local) (hn : f bank=value.bits)
    (hf : ScratchClean f) :
    ∃ ticks w,ticks≤5*value.bits.length+8 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (nextPC (nextPC pc))),w,
        Function.update f bank (value-1).bits⟩ := by
  by_cases hzero : value=0
  · subst value
    have hz : f bank=[] := hn
    have hvalue : binaryValue (f bank)=0 := by simp [hz,binaryValue]
    have hdec := decrement_zero_action pc bank hd hc f v hf.2.2.1 hvalue
    have hframe : Function.update f bank (List.replicate (f bank).length true)=f := by
      simp only [hz,List.length_nil,List.replicate_zero]
      exact store_update_same f bank [] hz
    rw [hframe] at hdec
    simp only [hz,List.length_nil] at hdec
    let u := putCounter v (false,none)
    obtain ⟨ticks,hbound,hr,_⟩ := normalize_action (nextPC pc) bank hnorm ht f u hf.2.2.2
    have hvalue' : binaryValue (f bank)=0 := by simp [hz,binaryValue]
    rw [hvalue'] at hr
    refine ⟨3+ticks,putIO u none,?_,?_⟩
    · rw [hz,List.length_nil] at hbound
      change 3+ticks≤8
      omega
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hdec.1,Option.bind_some]
      exact hr
  · have hpos : 0<binaryValue (f bank) := by rw [hn,binaryValue_bits]; omega
    obtain ⟨ticks,bits,hticks,hlen,hvalue,hdec,_⟩ :=
      decrement_positive_action pc bank hd hc f v hf.2.2.1 hpos
    rw [hn,binaryValue_bits] at hvalue
    have hb : binaryValue bits=value-1 := by omega
    let g := Function.update f bank bits
    let u := putCounter v (true,none)
    have hgtrim : g (.work .trimTemp)=[] := by simp [g,Ne.symm ht,hf.2.2.2]
    obtain ⟨nticks,hnticks,hr,_⟩ := normalize_action (nextPC pc) bank hnorm ht g u hgtrim
    have hgb : g bank=bits := by simp [g]
    rw [hgb,hb,Function.update_idem] at hr
    refine ⟨ticks+nticks,putIO u none,?_,?_⟩
    · rw [hn] at hticks
      rw [hgb,hlen,hn] at hnticks
      omega
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hdec,Option.bind_some]
      exact hr


/-- Advance a regular upward AND stage by its three actual increments. -/
theorem and_up_next_regular_execution (a b target : ℕ) (f : Store) (v : Local)
    (ha : f (.work .a)=a.bits) (hb : f (.work .b)=b.bits)
    (ht : f (.work .target)=target.bits) (hf : ScratchClean f) :
    ∃ ticks,ticks≤2*(a.bits.length+b.bits.length+target.bits.length)+13 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC (.andUpNext false))),v,f⟩=
      some ⟨some (.main (stagePC (.andUpLoop false))),putIO v none,
        Function.update
          (Function.update (Function.update f (.work .a) (a+1).bits)
            (.work .b) (b+1).bits) (.work .target) (target+1).bits⟩ := by
  let pc := stagePC (Stage.andUpNext false)
  obtain ⟨aticks,hat,harun,_⟩ := increment_action pc (.work .a) rfl
    (by decide) f v a ha hf.2.2.1
  let g := Function.update f (.work .a) (a+1).bits
  let u := putIO v none
  have hg : ScratchClean g :=
    scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
  have hgb : g (.work .b)=b.bits := by simp [g,hb]
  obtain ⟨bticks,hbt,hbrun,_⟩ := increment_action (nextPC pc) (.work .b) rfl
    (by decide) g u b hgb hg.2.2.1
  let h := Function.update g (.work .b) (b+1).bits
  let w := putIO u none
  have hh : ScratchClean h :=
    scratch_clean_update g hg _ (by decide) (by decide) (by decide) (by decide) _
  have hht : h (.work .target)=target.bits := by simp [h,g,ht]
  obtain ⟨tticks,htt,htrun,_⟩ := increment_action (nextPC (nextPC pc)) (.work .target)
    rfl (by decide) h w target hht hh.2.2.1
  let out := Function.update h (.work .target) (target+1).bits
  let z := putIO w none
  have hj : current (nextPC (nextPC (nextPC pc)))=.jump (.andUpLoop false) := rfl
  have hjump := jump_action (nextPC (nextPC (nextPC pc))) (.andUpLoop false) hj out z
  refine ⟨aticks+(bticks+(tticks+1)),by omega,?_⟩
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,harun,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hbrun,
    Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,htrun,Option.bind_some]
  simpa only [z,w,u,put_io_put_io] using hjump.1

/-- Stage zero switches from its two data controls to the actual work ladder. -/
theorem and_up_next_first_execution (m target : ℕ) (f : Store) (v : Local)
    (hm : f (.work .m)=m.bits) (ht : f (.work .target)=target.bits)
    (hf : ScratchClean f) :
    ∃ ticks,ticks≤(f (.work .a)).length+(f (.work .b)).length+
        3*m.bits.length+2*target.bits.length+13 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC (.andUpNext true))),v,f⟩=
      some ⟨some (.main (stagePC (.andUpLoop false))),putIO v none,
        Function.update
          (Function.update (Function.update f (.work .a) (2 : ℕ).bits)
            (.work .b) m.bits) (.work .target) (target+1).bits⟩ := by
  let pc := stagePC (Stage.andUpNext true)
  have hset := set_action pc (.work .a) 2 rfl f v
  let g := Function.update f (.work .a) (2 : ℕ).bits
  let u := putIO v none
  have hsetrun := hset.1
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((f (.work .a)).length+2)
    ⟨some (.main pc),v,f⟩=some ⟨some (.main (nextPC pc)),u,g⟩ at hsetrun
  have hg : ScratchClean g :=
    scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
  obtain ⟨bticks,hbt,hbrun,_⟩ := copy_action (nextPC pc) (.work .m) (.work .b)
    false rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    g u hg.1 hg.2.1
  have hgm : g (.work .m)=m.bits := by simp [g,hm]
  have hgb : g (.work .b)=f (.work .b) := by simp [g]
  rw [hgm] at hbrun
  simp only [Bool.false_eq_true,ite_false] at hbrun
  rw [hgm,hgb] at hbt
  let h := Function.update g (.work .b) m.bits
  let w := putIO u none
  have hh : ScratchClean h :=
    scratch_clean_update g hg _ (by decide) (by decide) (by decide) (by decide) _
  have hht : h (.work .target)=target.bits := by simp [h,g,ht]
  obtain ⟨tticks,htt,htrun,_⟩ := increment_action (nextPC (nextPC pc)) (.work .target)
    rfl (by decide) h w target hht hh.2.2.1
  let out := Function.update h (.work .target) (target+1).bits
  let z := putIO w none
  have hj : current (nextPC (nextPC (nextPC pc)))=.jump (.andUpLoop false) := rfl
  have hjump := jump_action (nextPC (nextPC (nextPC pc))) (.andUpLoop false) hj out z
  refine ⟨(f (.work .a)).length+2+(bticks+(tticks+1)),by omega,?_⟩
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hsetrun,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hbrun,
    Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,htrun,Option.bind_some]
  simpa only [z,w,u,put_io_put_io] using hjump.1

theorem source_start_execution (n : ℕ) (f : Store) (v : Local)
    (hn : f (.meta 0)=n.bits) (hf : ScratchClean f) :
    ∃ ticks,ticks≤100*(n+(f (.work .m)).length+1) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main (stagePC .sourceStart)),v,f⟩=
        some ⟨some (.main (stagePC (.basisStart false))),putIO v none,
          Function.update f (.work .m) (n+2).bits⟩ := by
  let pc := stagePC Stage.sourceStart
  obtain ⟨ct,hct,hcrun,_⟩ := copy_action pc (.meta 0) (.work .m) false rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    f v hf.1 hf.2.1
  simp only [hn,Bool.false_eq_true,ite_false] at hct hcrun
  let g := Function.update f (.work .m) n.bits
  let u := putIO v none
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ct ⟨some (.main pc),v,f⟩=
    some ⟨some (.main (nextPC pc)),u,g⟩ at hcrun
  have hg : ScratchClean g := scratch_clean_update f hf _
    (by decide) (by decide) (by decide) (by decide) _
  obtain ⟨it₀,hit₀,hirun₀,_⟩ := increment_action (nextPC pc) (.work .m) rfl
    (by decide) g u n (by simp [g]) hg.2.2.1
  let h := Function.update g (.work .m) (n+1).bits
  have hh : ScratchClean h := scratch_clean_update g hg _
    (by decide) (by decide) (by decide) (by decide) _
  have hu : putIO u none=u := by rfl
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program it₀ ⟨some (.main (nextPC pc)),u,g⟩=
    some ⟨some (.main (nextPC (nextPC pc))),putIO u none,h⟩ at hirun₀
  rw [hu] at hirun₀
  obtain ⟨it₁,hit₁,hirun₁,_⟩ := increment_action (nextPC (nextPC pc)) (.work .m) rfl
    (by decide) h u (n+1) (by simp [h]) hh.2.2.1
  let out := Function.update f (.work .m) (n+2).bits
  have hout : Function.update h (.work .m) (n+1+1).bits=out := by
    simp only [h,g,out,Function.update_idem,Nat.add_assoc]
  rw [hu,hout] at hirun₁
  have hj := jump_action (nextPC (nextPC (nextPC pc))) (.basisStart false) rfl out u
  refine ⟨ct+(it₀+(it₁+1)),?_,?_⟩
  · have h₀ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
    have h₁ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (n+1)
    omega
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hcrun,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hirun₀,Option.bind_some,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hirun₁,Option.bind_some]
    exact hj.1

theorem basis_start_execution (last : Bool) (n : ℕ) (bits : Bits)
    (f : Store) (v : Local) (hn : f (.meta 0)=n.bits)
    (hbits : f (.meta 3)=bits) (hf : ScratchClean f) :
    ∃ ticks,ticks≤100*(n+bits.length+(f (.work .scan)).length+
      (f (.work .wire)).length+1) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main (stagePC (.basisStart last))),v,f⟩=
        some ⟨some (.main (stagePC (.basisLoop last))),putIO v none,
          Function.update (Function.update f (.work .scan) bits.reverse)
            (.work .wire) (n+1).bits⟩ := by
  let pc := stagePC (Stage.basisStart last)
  obtain ⟨ct₀,hct₀,hcrun₀,_⟩ := copy_action pc (.meta 3) (.work .scan) true
    (by cases last <;> rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    f v hf.1 hf.2.1
  simp only [hbits,ite_true] at hct₀ hcrun₀
  let g := Function.update f (.work .scan) bits.reverse
  let u := putIO v none
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ct₀ ⟨some (.main pc),v,f⟩=
    some ⟨some (.main (nextPC pc)),u,g⟩ at hcrun₀
  have hg : ScratchClean g := scratch_clean_update f hf _
    (by decide) (by decide) (by decide) (by decide) _
  have hgn : g (.meta 0)=n.bits := by simp [g,hn]
  obtain ⟨ct₁,hct₁,hcrun₁,_⟩ := copy_action (nextPC pc) (.meta 0) (.work .wire) false
    (by cases last <;> rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    g u hg.1 hg.2.1
  simp only [hgn,Bool.false_eq_true,ite_false] at hct₁ hcrun₁
  let h := Function.update g (.work .wire) n.bits
  have hu : putIO u none=u := by rfl
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ct₁ ⟨some (.main (nextPC pc)),u,g⟩=
    some ⟨some (.main (nextPC (nextPC pc))),putIO u none,h⟩ at hcrun₁
  rw [hu] at hcrun₁
  have hh : ScratchClean h := scratch_clean_update g hg _
    (by decide) (by decide) (by decide) (by decide) _
  obtain ⟨it,hit,hirun,_⟩ := increment_action (nextPC (nextPC pc)) (.work .wire)
    (by cases last <;> rfl) (by decide) h u n (by simp [h]) hh.2.2.1
  let out := Function.update g (.work .wire) (n+1).bits
  have hout : Function.update h (.work .wire) (n+1).bits=out := by
    simp only [h,out,Function.update_idem]
  rw [hu,hout] at hirun
  have hj := jump_action (nextPC (nextPC (nextPC pc))) (.basisLoop last)
    (by cases last <;> rfl) out u
  refine ⟨ct₀+(ct₁+(it+1)),?_,?_⟩
  · have hwire : (g (.work .wire)).length=(f (.work .wire)).length := by simp [g]
    have hnlen := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
    rw [hwire] at hct₁
    omega
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hcrun₀,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hcrun₁,Option.bind_some,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hirun,Option.bind_some]
    exact hj.1

theorem flip_start_execution (second : Bool) (f : Store) (v : Local)
    (hf : ScratchClean f) :
    ∃ ticks,ticks≤3*(f (.work .m)).length+(f (.work .count)).length+7 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main (stagePC (.flipStart second))),v,f⟩=
        some ⟨some (.main (stagePC (.flipLoop second))),putIO v none,
          Function.update f (.work .count) (f (.work .m))⟩ := by
  let pc := stagePC (Stage.flipStart second)
  obtain ⟨ct,hct,hcrun,_⟩ := copy_action pc (.work .m) (.work .count) false
    (by cases second <;> rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    f v hf.1 hf.2.1
  simp only [Bool.false_eq_true,ite_false] at hcrun
  have hj := jump_action (nextPC pc) (.flipLoop second)
    (by cases second <;> rfl) (Function.update f (.work .count) (f (.work .m)))
    (putIO v none)
  refine ⟨ct+1,by omega,?_⟩
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hcrun,Option.bind_some]
  exact hj.1

def zeroPrefixStore (f : Store) (m : ℕ) : Store :=
  Function.update f (.work .source)
    ((NativeWord.encodeBlock [.x m,.rzPi m,.x m]).reverse++f (.work .source))

theorem zero_prefix_execution (m : ℕ) (f : Store) (v : Local)
    (hm : f (.work .m)=m.bits) (hr : f (.work .restore)=[]) :
    ∃ w,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (12*m.bits.length+22)
      ⟨some (.main (stagePC .zeroPrefix)),v,f⟩=
        some ⟨some (.main (stagePC (.flipStart false))),w,zeroPrefixStore f m⟩ := by
  let pc := stagePC Stage.zeroPrefix
  let fields : List Field := [.literal 2,.natural (.work .m),.literal 5,
    .natural (.work .m),.literal 2,.natural (.work .m)]
  have hcode : ∀i : Fin fields.length,
      current (after pc i.val)=(fields[i]).toAction (.work .source) := by
    intro i
    fin_cases i <;> rfl
  have hsafe : ∀field∈fields,field.Safe (.work .source) := by
    simp [fields,Field.Safe]
  have hcanonical : ∀field∈fields,field.Canonical f := by
    simp [fields,Field.Canonical,hm,binaryValue_bits]
  obtain ⟨w,_,hrun,_⟩ := fields_execution pc (.work .source) fields hcode
    (by decide) hsafe f v hr hcanonical
  have ht : (fields.map (Field.ticks f)).sum=12*m.bits.length+21 := by
    simp [fields,Field.ticks,hm]
    omega
  have hbytes : fieldBytes f fields=NativeWord.encodeBlock [.x m,.rzPi m,.x m] := by
    simp [fields,fieldBytes,Field.value,hm,binaryValue_bits,
      NativeWord.encodeBlock,NativeWord.encodeOpcode,NativeWord.Opcode.fields]
  rw [ht,hbytes] at hrun
  have hj := jump_action (after pc 6) (.flipStart false) rfl (zeroPrefixStore f m) w
  refine ⟨w,?_⟩
  rw [show 12*m.bits.length+22=(12*m.bits.length+21)+1 from by omega,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hrun,Option.bind_some]
  exact hj.1

def upStartStore (f : Store) (n m : ℕ) : Store :=
  Function.update
    (Function.update (Function.update (Function.update f (.work .count) (n+1).bits)
      (.work .a) []) (.work .b) [true]) (.work .target) m.bits

theorem and_up_start_execution (n m : ℕ) (f : Store) (v : Local)
    (hn : f (.meta 0)=n.bits) (hm : f (.work .m)=m.bits) (hf : ScratchClean f) :
    ∃ ticks,ticks≤100*(n+m+(f (.work .count)).length+(f (.work .a)).length+
      (f (.work .b)).length+(f (.work .target)).length+1) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main (stagePC .andUpStart)),v,f⟩=
        some ⟨some (.main (stagePC (.andUpLoop true))),putIO v none,upStartStore f n m⟩ := by
  let pc := stagePC Stage.andUpStart
  obtain ⟨ct,hct,hcrun,_⟩ := copy_action pc (.meta 0) (.work .count) false rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) f v hf.1 hf.2.1
  simp only [hn,Bool.false_eq_true,ite_false] at hct hcrun
  let f1 := Function.update f (.work .count) n.bits
  let u := putIO v none
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ct ⟨some (.main pc),v,f⟩=
    some ⟨some (.main (nextPC pc)),u,f1⟩ at hcrun
  have hf1 : ScratchClean f1 := scratch_clean_update f hf _
    (by decide) (by decide) (by decide) (by decide) _
  obtain ⟨it,hit,hirun,_⟩ := increment_action (nextPC pc) (.work .count) rfl
    (by decide) f1 u n (by simp [f1]) hf1.2.2.1
  let f2 := Function.update f1 (.work .count) (n+1).bits
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program it ⟨some (.main (nextPC pc)),u,f1⟩=
    some ⟨some (.main (nextPC (nextPC pc))),putIO u none,f2⟩ at hirun
  have hu : putIO u none=u := by rfl
  rw [hu] at hirun
  let pc2 := nextPC (nextPC pc)
  have hseta := (set_action pc2 (.work .a) 0 rfl f2 u).1
  let f3 := Function.update f2 (.work .a) []
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((f2 (.work .a)).length+2) ⟨some (.main pc2),u,f2⟩=
    some ⟨some (.main (nextPC pc2)),putIO u none,f3⟩ at hseta
  rw [hu] at hseta
  have hsetb := (set_action (nextPC pc2) (.work .b) 1 rfl f3 u).1
  let f4 := Function.update f3 (.work .b) [true]
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((f3 (.work .b)).length+2)
      ⟨some (.main (nextPC pc2)),u,f3⟩=
    some ⟨some (.main (nextPC (nextPC pc2))),putIO u none,f4⟩ at hsetb
  rw [hu] at hsetb
  have hf2 : ScratchClean f2 := scratch_clean_update f1 hf1 _
    (by decide) (by decide) (by decide) (by decide) _
  have hf3 : ScratchClean f3 := scratch_clean_update f2 hf2 _
    (by decide) (by decide) (by decide) (by decide) _
  have hf4 : ScratchClean f4 := scratch_clean_update f3 hf3 _
    (by decide) (by decide) (by decide) (by decide) _
  have hm4 : f4 (.work .m)=m.bits := by simp [f4,f3,f2,f1,hm]
  let pc4 := nextPC (nextPC pc2)
  obtain ⟨tt,htt,htrun,_⟩ := copy_action pc4 (.work .m) (.work .target) false rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) f4 u hf4.1 hf4.2.1
  simp only [hm4,Bool.false_eq_true,ite_false] at htt htrun
  let out := Function.update f4 (.work .target) m.bits
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program tt ⟨some (.main pc4),u,f4⟩=
    some ⟨some (.main (nextPC pc4)),putIO u none,out⟩ at htrun
  rw [hu] at htrun
  have hj := jump_action (nextPC pc4) (.andUpLoop true) rfl out u
  have hfinal : out=upStartStore f n m := by
    simp only [out,f4,f3,f2,f1,upStartStore,Function.update_idem]
  refine ⟨ct+(it+(((f2 (.work .a)).length+2)+(((f3 (.work .b)).length+2)+(tt+1)))),
    ?_,?_⟩
  · have ha2 : (f2 (.work .a)).length=(f (.work .a)).length := by simp [f2,f1]
    have hb3 : (f3 (.work .b)).length=(f (.work .b)).length := by simp [f3,f2,f1]
    have ht4 : (f4 (.work .target)).length=(f (.work .target)).length := by simp [f4,f3,f2,f1]
    rw [ht4] at htt
    rw [ha2,hb3]
    have hnlen := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
    have hmlen := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le m
    omega
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hcrun,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hirun,Option.bind_some,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hseta,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hsetb,Option.bind_some,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,htrun,Option.bind_some]
    simpa only [hfinal] using hj.1

def centralStore (f : Store) (n a b target : ℕ) : Store :=
  Function.update
    (Function.update
      (Function.update (Function.update (Function.update f (.work .target) (target-1).bits)
        (.work .a) (a-1).bits) (.work .b) (b-1).bits)
      (.work .source) ((NativeWord.encodeOpcode (.rzPi (target-1))).reverse++f (.work .source)))
    (.work .count) (n+1).bits

theorem central_execution (n a b target : ℕ) (f : Store) (v : Local)
    (hn : f (.meta 0)=n.bits) (ha : f (.work .a)=a.bits)
    (hb : f (.work .b)=b.bits) (ht : f (.work .target)=target.bits)
    (hf : ScratchClean f) :
    ∃ ticks w,ticks≤1000*(n+a+b+target+(f (.work .count)).length+1) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main (stagePC .central)),v,f⟩=
        some ⟨some (.main (stagePC .andDownLoop)),w,centralStore f n a b target⟩ := by
  let pc₀ := stagePC Stage.central
  obtain ⟨t1,v1,ht1,hr1⟩ := canonical_decrement_execution
    pc₀ (.work .target) target rfl rfl (by decide) (by decide)
    f v ht hf
  let f1 := Function.update f (.work .target) (target-1).bits
  have hf1 : ScratchClean f1 := scratch_clean_update f hf _
    (by decide) (by decide) (by decide) (by decide) _
  let pc2 := nextPC (nextPC pc₀)
  obtain ⟨t2,v2,ht2,hr2⟩ := canonical_decrement_execution
    pc2 (.work .a) a rfl rfl (by decide) (by decide)
    f1 v1 (by simp [f1,ha]) hf1
  let f2 := Function.update f1 (.work .a) (a-1).bits
  have hf2 : ScratchClean f2 := scratch_clean_update f1 hf1 _
    (by decide) (by decide) (by decide) (by decide) _
  let pc4 := nextPC (nextPC pc2)
  obtain ⟨t3,v3,ht3,hr3⟩ := canonical_decrement_execution
    pc4 (.work .b) b rfl rfl (by decide) (by decide)
    f2 v2 (by simp [f2,f1,hb]) hf2
  let f3 := Function.update f2 (.work .b) (b-1).bits
  have hf3 : ScratchClean f3 := scratch_clean_update f2 hf2 _
    (by decide) (by decide) (by decide) (by decide) _
  let pc6 := nextPC (nextPC pc4)
  let fields : List Field := [.literal 5,.natural (.work .target)]
  have hcode : ∀i : Fin fields.length,
      current (after pc6 i.val)=(fields[i]).toAction (.work .source) := by
    intro i
    fin_cases i <;> rfl
  have hsafe : ∀field∈fields,field.Safe (.work .source) := by
    simp [fields,Field.Safe]
  have htarget : f3 (.work .target)=(target-1).bits := by simp [f3,f2,f1]
  have hcanonical : ∀field∈fields,field.Canonical f3 := by
    simp [fields,Field.Canonical,htarget,binaryValue_bits]
  obtain ⟨v4,_,hr4,_⟩ := fields_execution pc6 (.work .source) fields hcode
    (by decide) hsafe f3 v3 hf3.1 hcanonical
  have hft : (fields.map (Field.ticks f3)).sum=4*(target-1).bits.length+7 := by
    simp [fields,Field.ticks,htarget]
    omega
  have hbytes : fieldBytes f3 fields=NativeWord.encodeOpcode (.rzPi (target-1)) := by
    simp [fields,fieldBytes,Field.value,htarget,binaryValue_bits,
      NativeWord.encodeOpcode,NativeWord.Opcode.fields]
  rw [hft,hbytes] at hr4
  let f4 := Function.update f3 (.work .source)
    ((NativeWord.encodeOpcode (.rzPi (target-1))).reverse++f3 (.work .source))
  have hf4 : ScratchClean f4 := scratch_clean_update f3 hf3 _
    (by decide) (by decide) (by decide) (by decide) _
  let pc8 := after pc6 2
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (4*(target-1).bits.length+7)
      ⟨some (.main pc6),v3,f3⟩=some ⟨some (.main pc8),v4,f4⟩ at hr4
  have hn4 : f4 (.meta 0)=n.bits := by simp [f4,f3,f2,f1,hn]
  obtain ⟨ct,hct,hcrun,_⟩ := copy_action pc8 (.meta 0) (.work .count) false rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    f4 v4 hf4.1 hf4.2.1
  simp only [hn4,Bool.false_eq_true,ite_false] at hct hcrun
  let f5 := Function.update f4 (.work .count) n.bits
  let v5 := putIO v4 none
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ct ⟨some (.main pc8),v4,f4⟩=
    some ⟨some (.main (nextPC pc8)),v5,f5⟩ at hcrun
  have hf5 : ScratchClean f5 := scratch_clean_update f4 hf4 _
    (by decide) (by decide) (by decide) (by decide) _
  obtain ⟨it,hit,hirun,_⟩ := increment_action (nextPC pc8) (.work .count) rfl
    (by decide) f5 v5 n (by simp [f5]) hf5.2.2.1
  let out := Function.update f5 (.work .count) (n+1).bits
  have hj := jump_action (nextPC (nextPC pc8)) .andDownLoop rfl out (putIO v5 none)
  have hfinal : out=centralStore f n a b target := by
    simp [out,f5,f4,f3,f2,f1,centralStore,Function.update_idem]
  refine ⟨t1+(t2+(t3+((4*(target-1).bits.length+7)+(ct+(it+1))))),
    putIO v5 none,?_,?_⟩
  · have hc4 : (f4 (.work .count)).length=(f (.work .count)).length := by
      simp [f4,f3,f2,f1]
    rw [hc4] at hct
    have hnlen := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
    have halen := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le a
    have hblen := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le b
    have htlen := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le target
    have htplen := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (target-1)
    omega
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr1,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr2,Option.bind_some,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr3,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr4,Option.bind_some,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hcrun,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hirun,Option.bind_some]
    exact hj.1.trans (congrArg (fun store : Store => some
      (⟨some (.main (stagePC .andDownLoop)),putIO v5 none,store⟩ :
        TM2.Cfg (fun _ : Bank => Bool) Label Local)) hfinal)

theorem toffoli_up_ticks (f : Store) :
    sourcePositionsTicks f true (List.finRange 15)=
      20*(f (.work .a)).length+24*(f (.work .b)).length+
        40*(f (.work .target)).length+156 := by
  simp only [sourcePositionsTicks,List.finRange,List.ofFn_succ,List.ofFn_zero,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    toffoliFields,oneFields,cxFields,Field.ticks]
  norm_num [Fin.val_succ,Field.ticks]; omega

def regularUpOps (a b target : ℕ) : ℕ → List NativeWord.Opcode
  | 0 => []
  | k+1 => (NativeWord.toffoli a b target).map NativeWord.Opcode.adjoint ++
      regularUpOps (a+1) (b+1) (target+1) k

def regularUpBound (a b target : ℕ) : ℕ → ℕ → ℕ
  | 0,width => 2*width+4
  | k+1,width => (2*width+5)+
      (40*(a.bits.length+b.bits.length+target.bits.length)+156)+
      (2*(a.bits.length+b.bits.length+target.bits.length)+13)+
      regularUpBound (a+1) (b+1) (target+1) k width

theorem regularUpBound_le (a b target k width : ℕ) :
    regularUpBound a b target k width≤
      1000*(k+1)*(a+b+target+3*k+width+2) := by
  induction k generalizing a b target with
  | zero =>
    simp only [regularUpBound]
    nlinarith
  | succ k ih =>
    have h := ih (a+1) (b+1) (target+1)
    have ha := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le a
    have hb := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le b
    have ht := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le target
    simp only [regularUpBound]
    nlinarith only [h,ha,hb,ht,Nat.zero_le a,Nat.zero_le b,Nat.zero_le target,
      Nat.zero_le k,Nat.zero_le width]

def regularUpStore (f : Store) (a b target k width : ℕ) : Store :=
  Function.update
    (Function.update
      (Function.update
        (Function.update
          (Function.update f (.work .count) (List.replicate width true))
          (.work .a) (a+k).bits)
        (.work .b) (b+k).bits)
      (.work .target) (target+k).bits)
    (.work .source)
      ((NativeWord.encodeBlock (regularUpOps a b target k)).reverse++f (.work .source))

attribute [local irreducible] program Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun

/-- The upward regular-stage loop keeps the decrement register's actual
physical width. Its last failed decrement leaves an all-one word, which the
central block subsequently pays to clear. -/
theorem regular_up_loop_execution (a b target k : ℕ) (f : Store) (v : Local)
    (hc : binaryValue (f (.work .count))=k)
    (ha : f (.work .a)=a.bits) (hb : f (.work .b)=b.bits)
    (ht : f (.work .target)=target.bits) (hf : ScratchClean f) :
    ∃ ticks w,ticks≤regularUpBound a b target k (f (.work .count)).length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC (.andUpLoop false))),v,f⟩=
      some ⟨some (.main (stagePC .central)),w,
        regularUpStore f a b target k (f (.work .count)).length⟩ := by
  induction k generalizing a b target f v with
  | zero =>
    have hd := decrement_zero_action (stagePC (.andUpLoop false)) (.work .count)
      rfl (by decide) f v hf.2.2.1 hc
    let g := Function.update f (.work .count)
      (List.replicate (f (.work .count)).length true)
    let u := putCounter v (false,none)
    have hbranch := branch_action (nextPC (stagePC (.andUpLoop false)))
      (.andUpEmit false 0) .central rfl g u
    have hfinal : regularUpStore f a b target 0 (f (.work .count)).length=g := by
      funext bank
      cases bank with
      | numeric i => simp [regularUpStore,g,regularUpOps,NativeWord.encodeBlock]
      | «meta» i => simp [regularUpStore,g,regularUpOps,NativeWord.encodeBlock]
      | work w =>
        cases w <;> simp [regularUpStore,g,regularUpOps,NativeWord.encodeBlock,ha,hb,ht]
    refine ⟨(2*(f (.work .count)).length+3)+1,u,?_,?_⟩
    · dsimp only [regularUpBound]
      omega
    · rw [hfinal,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hd.1,Option.bind_some]
      simpa only [u,putCounter,Bool.false_eq_true,ite_false] using hbranch.1
  | succ k ih =>
    have hpos : 0<binaryValue (f (.work .count)) := by rw [hc]; omega
    obtain ⟨dticks,bits,hdt,hlen,hvalue,hdrun,_⟩ :=
      decrement_positive_action (stagePC (.andUpLoop false)) (.work .count)
        rfl (by decide) f v hf.2.2.1 hpos
    rw [hc] at hvalue
    have hbits : binaryValue bits=k := by omega
    let g := Function.update f (.work .count) bits
    let u := putCounter v (true,none)
    have hg : ScratchClean g :=
      scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
    have hga : g (.work .a)=a.bits := by simp [g,ha]
    have hgb : g (.work .b)=b.bits := by simp [g,hb]
    have hgt : g (.work .target)=target.bits := by simp [g,ht]
    have hva : binaryValue (g (.work .a))=a := by rw [hga,binaryValue_bits]
    have hvb : binaryValue (g (.work .b))=b := by rw [hgb,binaryValue_bits]
    have hvt : binaryValue (g (.work .target))=target := by rw [hgt,binaryValue_bits]
    have hbranch := branch_action (nextPC (stagePC (.andUpLoop false)))
      (.andUpEmit false 0) .central rfl g u
    have hbranchRun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
        ⟨some (.main (nextPC (stagePC (.andUpLoop false)))),u,g⟩=
        some ⟨some (.main (stagePC (.andUpEmit false 0))),u,g⟩ := by
      simpa only [u,putCounter,ite_true] using hbranch.1
    obtain ⟨w,_,hgate⟩ := toffoli_up_execution false g u hg.1
      (by rw [hva]; exact hga) (by rw [hvb]; exact hgb) (by rw [hvt]; exact hgt)
    rw [hva,hvb,hvt] at hgate
    let bytes := NativeWord.encodeBlock
      ((NativeWord.toffoli a b target).map NativeWord.Opcode.adjoint)
    let h := Function.update g (.work .source) (bytes.reverse++f (.work .source))
    have hgs : g (.work .source)=f (.work .source) := by simp [g]
    rw [hgs] at hgate
    have hh : ScratchClean h := scratch_clean_source g hg _
    have hha : h (.work .a)=a.bits := by simp [h,hga]
    have hhb : h (.work .b)=b.bits := by simp [h,hgb]
    have hht : h (.work .target)=target.bits := by simp [h,hgt]
    obtain ⟨nticks,hnt,hnrun⟩ := and_up_next_regular_execution a b target h w hha hhb hht hh
    let q := Function.update
      (Function.update (Function.update h (.work .a) (a+1).bits)
        (.work .b) (b+1).bits) (.work .target) (target+1).bits
    have hq : ScratchClean q :=
      scratch_clean_update _
        (scratch_clean_update _
          (scratch_clean_update h hh _ (by decide) (by decide) (by decide) (by decide) _)
          _ (by decide) (by decide) (by decide) (by decide) _)
        _ (by decide) (by decide) (by decide) (by decide) _
    have hqc : binaryValue (q (.work .count))=k := by simp [q,h,g,hbits]
    have hqwidth : (q (.work .count)).length=(f (.work .count)).length := by
      simpa only [q,h,g,Function.update_of_ne (by decide : Bank.work Work.count≠.work .target),
        Function.update_of_ne (by decide : Bank.work Work.count≠.work .b),
        Function.update_of_ne (by decide : Bank.work Work.count≠.work .a),
        Function.update_of_ne (by decide : Bank.work Work.count≠.work .source),
        Function.update_self] using hlen
    have hqa : q (.work .a)=(a+1).bits := by simp [q]
    have hqb : q (.work .b)=(b+1).bits := by simp [q]
    have hqt : q (.work .target)=(target+1).bits := by simp [q]
    obtain ⟨ticks,z,hticks,hrun⟩ := ih (a+1) (b+1) (target+1) q (putIO w none)
      hqc hqa hqb hqt hq
    rw [hqwidth] at hticks hrun
    have hfinal : regularUpStore q (a+1) (b+1) (target+1) k (f (.work .count)).length=
        regularUpStore f a b target (k+1) (f (.work .count)).length := by
      funext bank
      cases bank with
      | numeric i => simp [regularUpStore,q,h,g]
      | «meta» i => simp [regularUpStore,q,h,g]
      | work w =>
        cases w <;> simp [regularUpStore,q,h,g,regularUpOps,bytes,
          NativeWord.encodeBlock,List.flatMap_append,List.reverse_append,List.append_assoc,
          Nat.add_left_comm,Nat.add_comm]
    have hgatebound : sourcePositionsTicks g true (List.finRange 15)≤
        40*(a.bits.length+b.bits.length+target.bits.length)+156 := by
      rw [toffoli_up_ticks,hga,hgb,hgt]
      omega
    refine ⟨dticks+(1+(sourcePositionsTicks g true (List.finRange 15)+(nticks+ticks))),z,?_,?_⟩
    · dsimp only [regularUpBound]
      omega
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hdrun,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hbranchRun,
        Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hgate,Option.bind_some,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hnrun,Option.bind_some]
      simpa only [hfinal] using hrun

theorem regularUpOps_range (a b target k : ℕ) :
    regularUpOps a b target k=
      (List.range k).flatMap (fun j =>
        (NativeWord.toffoli (a+j) (b+j) (target+j)).map NativeWord.Opcode.adjoint) := by
  induction k generalizing a b target with
  | zero => rfl
  | succ k ih =>
    rw [regularUpOps,List.range_succ_eq_map]
    simp only [List.flatMap_cons,List.flatMap_map,Nat.add_zero]
    rw [ih]
    congr 1
    congr 1
    funext j
    congr 2 <;> omega

theorem upStages_first (n : ℕ) :
    NativeWord.upStages (2+n)=
      (NativeWord.toffoli 0 1 (2+n)).map NativeWord.Opcode.adjoint++
        regularUpOps 2 (2+n) (3+n) n := by
  unfold NativeWord.upStages
  have hm : 2+n-1=n+1 := by omega
  rw [hm,List.range_succ_eq_map,regularUpOps_range]
  simp only [List.flatMap_cons,List.flatMap_map,
    NativeWord.andStage,ite_true]
  congr 1
  congr 1
  funext j
  have hj : j+1≠0 := by omega
  simp only [hj,ite_false]
  congr 2 <;> omega

def upLoopBound (n width : ℕ) : ℕ :=
  (2*width+5)+(40*(1+(2+n).bits.length)+156)+
    (5*(2+n).bits.length+14)+regularUpBound 2 (2+n) (3+n) n width

def upLoopStore (f : Store) (n width : ℕ) : Store :=
  Function.update
    (Function.update (Function.update
      (Function.update (Function.update f (.work .count) (List.replicate width true))
        (.work .a) (2+n).bits) (.work .b) (2+2*n).bits)
          (.work .target) (3+2*n).bits)
    (.work .source)
      ((NativeWord.encodeBlock (NativeWord.upStages (2+n))).reverse++f (.work .source))

/-- The first AND stage uses the two label controls; the actual first-stage
advance then switches to the work ladder before the remaining n stages. -/
theorem up_loop_execution (n : ℕ) (f : Store) (v : Local)
    (hc : binaryValue (f (.work .count))=n+1)
    (hm : f (.work .m)=(2+n).bits)
    (ha : f (.work .a)=[]) (hb : f (.work .b)=(1 : ℕ).bits)
    (ht : f (.work .target)=(2+n).bits) (hf : ScratchClean f) :
    ∃ ticks w,ticks≤upLoopBound n (f (.work .count)).length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC (.andUpLoop true))),v,f⟩=
      some ⟨some (.main (stagePC .central)),w,
        upLoopStore f n (f (.work .count)).length⟩ := by
  have hpos : 0<binaryValue (f (.work .count)) := by rw [hc]; omega
  obtain ⟨dticks,bits,hdt,hlen,hvalue,hdrun,_⟩ :=
    decrement_positive_action (stagePC (.andUpLoop true)) (.work .count)
      rfl (by decide) f v hf.2.2.1 hpos
  rw [hc] at hvalue
  have hbits : binaryValue bits=n := by omega
  let g := Function.update f (.work .count) bits
  let u := putCounter v (true,none)
  have hg : ScratchClean g :=
    scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
  have hga : g (.work .a)=(0 : ℕ).bits := by simp [g,ha]
  have hgb : g (.work .b)=(1 : ℕ).bits := by simp [g,hb]
  have hgt : g (.work .target)=(2+n).bits := by simp [g,ht]
  have hva : binaryValue (g (.work .a))=0 := by rw [hga,binaryValue_bits]
  have hvb : binaryValue (g (.work .b))=1 := by rw [hgb,binaryValue_bits]
  have hvt : binaryValue (g (.work .target))=2+n := by rw [hgt,binaryValue_bits]
  have hbranch := branch_action (nextPC (stagePC (.andUpLoop true)))
    (.andUpEmit true 0) .central rfl g u
  have hbranchRun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
      ⟨some (.main (nextPC (stagePC (.andUpLoop true)))),u,g⟩=
      some ⟨some (.main (stagePC (.andUpEmit true 0))),u,g⟩ := by
    simpa only [u,putCounter,ite_true] using hbranch.1
  obtain ⟨w,_,hgate⟩ := toffoli_up_execution true g u hg.1
    (by rw [hva]; exact hga) (by rw [hvb]; exact hgb) (by rw [hvt]; exact hgt)
  rw [hva,hvb,hvt] at hgate
  let bytes := NativeWord.encodeBlock
    ((NativeWord.toffoli 0 1 (2+n)).map NativeWord.Opcode.adjoint)
  let h := Function.update g (.work .source) (bytes.reverse++f (.work .source))
  have hgs : g (.work .source)=f (.work .source) := by simp [g]
  rw [hgs] at hgate
  have hh : ScratchClean h := scratch_clean_source g hg _
  have hhm : h (.work .m)=(2+n).bits := by simp [h,g,hm]
  have hht : h (.work .target)=(2+n).bits := by simp [h,hgt]
  obtain ⟨nticks,hnt,hnrun⟩ :=
    and_up_next_first_execution (2+n) (2+n) h w hhm hht hh
  have hha : h (.work .a)=[] := by simp [h,g,ha]
  have hhb : h (.work .b)=(1 : ℕ).bits := by simp [h,g,hb]
  rw [hha,hhb] at hnt
  let q := Function.update
    (Function.update (Function.update h (.work .a) (2 : ℕ).bits)
      (.work .b) (2+n).bits) (.work .target) (2+n+1).bits
  have hq : ScratchClean q := by simpa [q,ScratchClean] using hh
  have hqc : binaryValue (q (.work .count))=n := by simp [q,h,g,hbits]
  have hqwidth : (q (.work .count)).length=(f (.work .count)).length := by
    simpa only [q,h,g,Function.update_of_ne (by decide : Bank.work Work.count≠.work .target),
      Function.update_of_ne (by decide : Bank.work Work.count≠.work .b),
      Function.update_of_ne (by decide : Bank.work Work.count≠.work .a),
      Function.update_of_ne (by decide : Bank.work Work.count≠.work .source),
      Function.update_self] using hlen
  have hqa : q (.work .a)=(2 : ℕ).bits := by simp [q]
  have hqb : q (.work .b)=(2+n).bits := by simp [q]
  have hqt : q (.work .target)=(3+n).bits := by
    simp only [q,Function.update_self]
    congr 1
    omega
  obtain ⟨rticks,z,hrt,hrrun⟩ := regular_up_loop_execution 2 (2+n) (3+n) n q
    (putIO w none) hqc hqa hqb hqt hq
  rw [hqwidth] at hrt hrrun
  have hfinal : regularUpStore q 2 (2+n) (3+n) n (f (.work .count)).length=
      upLoopStore f n (f (.work .count)).length := by
    unfold upLoopStore
    rw [upStages_first]
    funext bank
    cases bank with
    | numeric i => simp [regularUpStore,q,h,g]
    | «meta» i => simp [regularUpStore,q,h,g]
    | work wrk =>
      cases wrk <;>
        simp [regularUpStore,q,h,g,bytes,
          NativeWord.encodeBlock,List.flatMap_append,List.reverse_append,List.append_assoc,
          Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,two_mul]
  have hgatebound : sourcePositionsTicks g true (List.finRange 15)≤
      40*(1+(2+n).bits.length)+156 := by
    rw [toffoli_up_ticks,hga,hgb,hgt]
    norm_num
    omega
  refine ⟨dticks+(1+(sourcePositionsTicks g true (List.finRange 15)+(nticks+rticks))),
    z,?_,?_⟩
  · dsimp only [upLoopBound]
    norm_num only [List.length_nil] at hnt
    change nticks≤1+3*(2+n).bits.length+2*(2+n).bits.length+13 at hnt
    omega
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hdrun,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hbranchRun,
      Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hgate,Option.bind_some,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hnrun,Option.bind_some]
    exact hrrun.trans (congrArg (fun store =>
      some (⟨some (.main (stagePC .central)),z,store⟩ : Config)) hfinal)

theorem upLoopBound_le (n width : ℕ) :
    upLoopBound n width≤100000*(n+width+2)^2 := by
  have hregular := regularUpBound_le 2 (2+n) (3+n) n width
  have hbits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (2+n)
  dsimp only [upLoopBound]
  nlinarith only [hregular,hbits,Nat.zero_le n,Nat.zero_le width]

def forwardBasisOps : ℕ → Bits → List NativeWord.Opcode
  | _,[] => []
  | wire,b::bs => (if b then [.x wire] else [])++forwardBasisOps (wire+1) bs

theorem basisScanOps_append (wire : ℕ) (xs ys : Bits) :
    basisScanOps wire (xs++ys)=
      basisScanOps wire xs++basisScanOps (wire-xs.length) ys := by
  induction xs generalizing wire with
  | nil => simp [basisScanOps]
  | cons b bs ih =>
    simp only [List.cons_append,basisScanOps,List.length_cons]
    rw [ih]
    have hsub : (wire-1)-bs.length=wire-(bs.length+1) := by omega
    rw [hsub,List.append_assoc]

theorem basisScanOps_reverse (wire : ℕ) (bits : Bits) :
    basisScanOps (wire+bits.length-1) bits.reverse=(forwardBasisOps wire bits).reverse := by
  induction bits generalizing wire with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons,basisScanOps_append]
    have hstart : wire+(b::bs).length-1=(wire+1)+bs.length-1 := by simp
    rw [hstart,ih]
    have hend' : ((wire+1)+bs.length-1)-bs.reverse.length=wire := by simp
    rw [hend']
    simp only [basisScanOps,forwardBasisOps,List.append_nil,List.reverse_append]
    cases b <;> rfl

theorem forwardBasisOps_ofFn (n wire : ℕ) (i₀ : Fin n→Bool) :
    forwardBasisOps wire (List.ofFn i₀)=
      (List.ofFn (fun i : Fin n =>
        if i₀ i then [NativeWord.Opcode.x (wire+i.val)] else [])).flatten := by
  induction n generalizing wire with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,forwardBasisOps,ih,List.ofFn_succ,List.flatten_cons]
    simp only [Fin.val_zero,Nat.add_zero]
    congr 1
    congr 1
    congr 1
    funext i
    simp only [Fin.val_succ]
    have hwire : wire+1+i.val=wire+(i.val+1) := by omega
    rw [hwire]

theorem sourceFlips_forward (n : ℕ) (i₀ : Reg n) :
    NativeWord.sourceFlips i₀=forwardBasisOps 2 (NativeWord.basisBits i₀) := by
  rw [NativeWord.basisBits,forwardBasisOps_ofFn]
  unfold NativeWord.sourceFlips
  change ((List.ofFn (fun i : Fin n => i)).map
    (fun i => if i₀ i then [NativeWord.Opcode.x (2+i.val)] else [])).flatten=_
  rw [List.map_ofFn]
  rfl

theorem basisScanOps_actual (n : ℕ) (i₀ : Reg n) :
    basisScanOps (n+1) (NativeWord.basisBits i₀).reverse=
      NativeWord.reverseFlips i₀ := by
  have hlen : (NativeWord.basisBits i₀).length=n := by simp [NativeWord.basisBits]
  have hstart : 2+(NativeWord.basisBits i₀).length-1=n+1 := by omega
  rw [←hstart,basisScanOps_reverse,←sourceFlips_forward]
  rfl

theorem and_down_next_execution (a b target : ℕ) (f : Store) (v : Local)
    (ha : f (.work .a)=a.bits) (hb : f (.work .b)=b.bits)
    (ht : f (.work .target)=target.bits) (hf : ScratchClean f) :
    ∃ ticks w,ticks≤5*(a.bits.length+b.bits.length+target.bits.length)+25 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC .andDownNext)),v,f⟩=
      some ⟨some (.main (stagePC .andDownLoop)),w,
        Function.update
          (Function.update (Function.update f (.work .a) (a-1).bits)
            (.work .b) (b-1).bits) (.work .target) (target-1).bits⟩ := by
  let pc := stagePC Stage.andDownNext
  let p₂ := nextPC (nextPC pc)
  let p₄ := nextPC (nextPC p₂)
  let p₆ := nextPC (nextPC p₄)
  obtain ⟨aticks,aw,hat,harun⟩ := canonical_decrement_execution pc (.work .a) a
    rfl rfl (by decide) (by decide) f v ha hf
  let g := Function.update f (.work .a) (a-1).bits
  have hg : ScratchClean g :=
    scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
  have hgb : g (.work .b)=b.bits := by simp [g,hb]
  obtain ⟨bticks,bw,hbt,hbrun⟩ := canonical_decrement_execution p₂ (.work .b) b
    rfl rfl (by decide) (by decide) g aw hgb hg
  let h := Function.update g (.work .b) (b-1).bits
  have hh : ScratchClean h :=
    scratch_clean_update g hg _ (by decide) (by decide) (by decide) (by decide) _
  have hht : h (.work .target)=target.bits := by simp [h,g,ht]
  obtain ⟨tticks,tw,htt,htrun⟩ := canonical_decrement_execution p₄ (.work .target) target
    rfl rfl (by decide) (by decide) h bw hht hh
  let out := Function.update h (.work .target) (target-1).bits
  have hj : current p₆=.jump .andDownLoop := rfl
  have hjump := jump_action p₆ .andDownLoop hj out tw
  refine ⟨aticks+(bticks+(tticks+1)),tw,by omega,?_⟩
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,harun,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hbrun,
    Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,htrun,Option.bind_some]
  exact hjump.1

/-- The positive test branch uses the value produced by the real test-stack
decrement. Normalizing and copying the count are both charged. -/
theorem and_down_test_positive_execution (k : ℕ) (f : Store) (v : Local)
    (hk : 0<k) (hc : binaryValue (f (.work .count))=k) (hf : ScratchClean f) :
    ∃ ticks testBits w,
      ticks≤3*(f (.work .count)).length+5*k.bits.length+(f (.work .test)).length+16 ∧
      testBits.length=k.bits.length ∧ binaryValue testBits+1=k ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC .andDownTest)),v,f⟩=
      some ⟨some (.main (stagePC (.andDownEmit 14))),w,
        Function.update (Function.update f (.work .count) k.bits) (.work .test) testBits⟩ := by
  let pc := stagePC Stage.andDownTest
  let p₁ := nextPC pc
  let p₂ := nextPC p₁
  let p₃ := nextPC p₂
  obtain ⟨nticks,hnt,hnrun,_⟩ := normalize_action pc (.work .count) rfl
    (by decide) f v hf.2.2.2
  rw [hc] at hnrun
  let g := Function.update f (.work .count) k.bits
  let u := putIO v none
  have hg : ScratchClean g :=
    scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
  obtain ⟨cticks,hct,hcrun,_⟩ := copy_action p₁ (.work .count) (.work .test) false
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) g u hg.1 hg.2.1
  have hgc : g (.work .count)=k.bits := by simp [g]
  have hgt : g (.work .test)=f (.work .test) := by simp [g]
  rw [hgc] at hcrun
  simp only [Bool.false_eq_true,ite_false] at hcrun
  rw [hgc,hgt] at hct
  let h := Function.update g (.work .test) k.bits
  let w := putIO u none
  have hh : ScratchClean h :=
    scratch_clean_update g hg _ (by decide) (by decide) (by decide) (by decide) _
  have hht : h (.work .test)=k.bits := by simp [h]
  have hpositive : 0<binaryValue (h (.work .test)) := by rw [hht,binaryValue_bits]; exact hk
  obtain ⟨dticks,bits,hdt,hlen,hval,hdrun,_⟩ := decrement_positive_action p₂
    (.work .test) rfl (by decide) h w hh.2.2.1 hpositive
  rw [hht] at hdt hlen hval
  rw [binaryValue_bits] at hval
  let out := Function.update g (.work .test) bits
  let z := putCounter w (true,none)
  have hstore : Function.update h (.work .test) bits=out := by
    simp only [h,out,Function.update_idem]
  have hdec := hdrun.trans
    (congrArg (fun store => some (⟨some (.main p₃),z,store⟩ : Config)) hstore)
  have hb := branch_action p₃ .andDownRegular .andDownFirst rfl out z
  have hbranch : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main p₃),z,out⟩=
      some ⟨some (.main (stagePC .andDownRegular)),z,out⟩ := by
    simpa only [z,putCounter,ite_true] using hb.1
  have hj := jump_action (stagePC .andDownRegular) (.andDownEmit 14) rfl out z
  refine ⟨nticks+(cticks+(dticks+(1+1))),bits,z,by omega,hlen,hval,?_⟩
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hnrun,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hcrun,
    Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hdec,Option.bind_some,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hbranch,Option.bind_some]
  exact hj.1

/-- The last downward stage is selected by an actual zero test, which resets
the controls and target before the fifteen records are emitted. -/
theorem and_down_test_zero_execution (m : ℕ) (f : Store) (v : Local)
    (hc : binaryValue (f (.work .count))=0)
    (hm : f (.work .m)=m.bits) (hf : ScratchClean f) :
    ∃ ticks w,
      ticks≤3*(f (.work .count)).length+(f (.work .test)).length+
        (f (.work .a)).length+(f (.work .b)).length+
        3*m.bits.length+(f (.work .target)).length+25 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC .andDownTest)),v,f⟩=
      some ⟨some (.main (stagePC (.andDownEmit 14))),w,
        Function.update (Function.update (Function.update
          (Function.update (Function.update f (.work .count) []) (.work .test) [])
            (.work .a) []) (.work .b) (1 : ℕ).bits) (.work .target) m.bits⟩ := by
  let pc := stagePC Stage.andDownTest
  let p₁ := nextPC pc
  let p₂ := nextPC p₁
  let p₃ := nextPC p₂
  obtain ⟨nticks,hnt,hnrun,_⟩ := normalize_action pc (.work .count) rfl
    (by decide) f v hf.2.2.2
  rw [hc] at hnrun
  let g := Function.update f (.work .count) []
  let u := putIO v none
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program nticks ⟨some (.main pc),v,f⟩=
    some ⟨some (.main p₁),u,g⟩ at hnrun
  have hg : ScratchClean g :=
    scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
  obtain ⟨cticks,hct,hcrun,_⟩ := copy_action p₁ (.work .count) (.work .test) false
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) g u hg.1 hg.2.1
  have hgc : g (.work .count)=[] := by simp [g]
  have hgt : g (.work .test)=f (.work .test) := by simp [g]
  rw [hgc] at hcrun
  simp only [Bool.false_eq_true,ite_false] at hcrun
  rw [hgc,hgt] at hct
  let h := Function.update g (.work .test) []
  let w := putIO u none
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program cticks ⟨some (.main p₁),u,g⟩=
    some ⟨some (.main p₂),w,h⟩ at hcrun
  have hh : ScratchClean h :=
    scratch_clean_update g hg _ (by decide) (by decide) (by decide) (by decide) _
  have hht : h (.work .test)=[] := by simp [h]
  have hz : binaryValue (h (.work .test))=0 := by simp [hht,binaryValue]
  have hdec := decrement_zero_action p₂ (.work .test) rfl (by decide)
    h w hh.2.2.1 hz
  have hframe : Function.update h (.work .test)
      (List.replicate (h (.work .test)).length true)=h := by
    simp only [hht,List.length_nil,List.replicate_zero]
    exact store_update_same h _ [] hht
  rw [hframe] at hdec
  simp only [hht,List.length_nil,Nat.mul_zero,Nat.zero_add] at hdec
  let z := putCounter w (false,none)
  have hb := branch_action p₃ .andDownRegular .andDownFirst rfl h z
  have hbranch : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main p₃),z,h⟩=
      some ⟨some (.main (stagePC .andDownFirst)),z,h⟩ := by
    simpa [z,putCounter] using hb.1
  let q₀ := stagePC Stage.andDownFirst
  let q₁ := nextPC q₀
  let q₂ := nextPC q₁
  let q₃ := nextPC q₂
  have haset := set_action q₀ (.work .a) 0 rfl h z
  let i := Function.update h (.work .a) []
  let iLocal := putIO z none
  have harun := haset.1
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((h (.work .a)).length+2)
    ⟨some (.main q₀),z,h⟩=some ⟨some (.main q₁),iLocal,i⟩ at harun
  have hbset := set_action q₁ (.work .b) 1 rfl i iLocal
  let j := Function.update i (.work .b) (1 : ℕ).bits
  let jLocal := putIO iLocal none
  have hbrun := hbset.1
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ((i (.work .b)).length+2)
    ⟨some (.main q₁),iLocal,i⟩=some ⟨some (.main q₂),jLocal,j⟩ at hbrun
  have hi : ScratchClean i :=
    scratch_clean_update h hh _ (by decide) (by decide) (by decide) (by decide) _
  have hj : ScratchClean j :=
    scratch_clean_update i hi _ (by decide) (by decide) (by decide) (by decide) _
  obtain ⟨tticks,htt,htrun,_⟩ := copy_action q₂ (.work .m) (.work .target) false
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    j jLocal hj.1 hj.2.1
  have hjm : j (.work .m)=m.bits := by simp [j,i,h,g,hm]
  have hjt : j (.work .target)=f (.work .target) := by simp [j,i,h,g]
  rw [hjm] at htrun
  simp only [Bool.false_eq_true,ite_false] at htrun
  rw [hjm,hjt] at htt
  let out := Function.update j (.work .target) m.bits
  let outLocal := putIO jLocal none
  have hjump := jump_action q₃ (.andDownEmit 14) rfl out outLocal
  have hha : h (.work .a)=f (.work .a) := by simp [h,g]
  have hib : i (.work .b)=f (.work .b) := by simp [i,h,g]
  refine ⟨nticks+(cticks+(3+(1+((h (.work .a)).length+2+
    ((i (.work .b)).length+2+(tticks+1)))))),outLocal,?_,?_⟩
  · simp only [hha,hib,List.length_nil] at *
    omega
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hnrun,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hcrun,
      Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hdec.1,Option.bind_some,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hbranch,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,harun,
      Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hbrun,Option.bind_some,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,htrun,Option.bind_some]
    exact hjump.1

theorem and_down_test_execution (m a b target k : ℕ) (f : Store) (v : Local)
    (hc : binaryValue (f (.work .count))=k)
    (hm : f (.work .m)=m.bits) (ha : f (.work .a)=a.bits)
    (hb : f (.work .b)=b.bits) (ht : f (.work .target)=target.bits)
    (hf : ScratchClean f) :
    ∃ ticks testBits w,
      ticks≤3*(f (.work .count)).length+5*k.bits.length+(f (.work .test)).length+
        a.bits.length+b.bits.length+3*m.bits.length+target.bits.length+25 ∧
      testBits.length=k.bits.length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC .andDownTest)),v,f⟩=
      some ⟨some (.main (stagePC (.andDownEmit 14))),w,
        Function.update (Function.update (Function.update
          (Function.update (Function.update f (.work .count) k.bits) (.work .test) testBits)
            (.work .a) (if k=0 then 0 else a).bits)
          (.work .b) (if k=0 then 1 else b).bits)
          (.work .target) (if k=0 then m else target).bits⟩ := by
  by_cases hz : k=0
  · rcases hz with rfl
    obtain ⟨ticks,w,hticks,hr⟩ := and_down_test_zero_execution m f v hc hm hf
    rw [ha,hb,ht] at hticks
    exact ⟨ticks,[],w,by simpa using hticks,rfl,by simpa using hr⟩
  · obtain ⟨ticks,bits,w,hticks,hlen,_,hr⟩ :=
      and_down_test_positive_execution k f v (by omega) hc hf
    let g := Function.update (Function.update f (.work .count) k.bits) (.work .test) bits
    have hga : g (.work .a)=a.bits := by simp [g,ha]
    have hgb : g (.work .b)=b.bits := by simp [g,hb]
    have hgt : g (.work .target)=target.bits := by simp [g,ht]
    have hs : Function.update (Function.update (Function.update g (.work .a) a.bits)
        (.work .b) b.bits) (.work .target) target.bits=g := by
      rw [store_update_same g _ _ hga,store_update_same g _ _ hgb,
        store_update_same g _ _ hgt]
    refine ⟨ticks,bits,w,by omega,hlen,?_⟩
    have hrg : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC .andDownTest)),v,f⟩=
        some ⟨some (.main (stagePC (.andDownEmit 14))),w,g⟩ := hr
    simpa only [hz,ite_false] using hrg.trans
      (congrArg (fun out => some
        (⟨some (.main (stagePC (.andDownEmit 14))),w,out⟩ : Config)) hs.symm)

theorem toffoli_down_ticks (f : Store) :
    sourcePositionsTicks f false (List.finRange 15).reverse=
      20*(f (.work .a)).length+24*(f (.work .b)).length+
        40*(f (.work .target)).length+156 := by
  simp only [sourcePositionsTicks,List.map_reverse,List.sum_reverse,
    List.finRange,List.ofFn_succ,List.ofFn_zero,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    toffoliFields,oneFields,cxFields,Field.ticks]
  norm_num [Fin.val_succ,Field.ticks]; omega

def downLoopOps (m a b target : ℕ) : ℕ → List NativeWord.Opcode
  | 0 => []
  | k+1 =>
    let aa := if k=0 then 0 else a
    let bb := if k=0 then 1 else b
    let tt := if k=0 then m else target
    (NativeWord.toffoli aa bb tt).reverse ++
      downLoopOps m (aa-1) (bb-1) (tt-1) k

def downLoopBound (m a b target : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 4
  | k+1,testLen =>
    let aa := if k=0 then 0 else a
    let bb := if k=0 then 1 else b
    let tt := if k=0 then m else target
    (5*(k+1).bits.length+5*k.bits.length+testLen+
      a.bits.length+b.bits.length+3*m.bits.length+target.bits.length+30)+
    (40*(aa.bits.length+bb.bits.length+tt.bits.length)+156)+
    (5*(aa.bits.length+bb.bits.length+tt.bits.length)+25)+
    downLoopBound m (aa-1) (bb-1) (tt-1) k k.bits.length

def downLoopStore (f : Store) (m a b target k : ℕ) : Store :=
  if k=0 then f else
    Function.update (Function.update (Function.update
      (Function.update (Function.update
        (Function.update f (.work .count) []) (.work .test) [])
          (.work .a) []) (.work .b) []) (.work .target) (m-1).bits)
        (.work .source) ((NativeWord.encodeBlock (downLoopOps m a b target k)).reverse++
          f (.work .source))

theorem downLoopBound_le (m a b target k testLen : ℕ) :
    downLoopBound m a b target k testLen≤
      testLen+10000*(k+1)*(m+a+b+target+k+2) := by
  induction k generalizing a b target testLen with
  | zero =>
    simp only [downLoopBound]
    omega
  | succ k ih =>
    have ha := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le a
    have hb := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le b
    have ht := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le target
    have hm := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le m
    cases k with
    | zero =>
      norm_num only [downLoopBound,ite_true]
      simp only [show (0 : ℕ).bits.length=0 from rfl,
        show (1 : ℕ).bits.length=1 from rfl]
      nlinarith only [ha,hb,ht,hm,Nat.zero_le a,Nat.zero_le b,
        Nat.zero_le target,Nat.zero_le m,Nat.zero_le testLen]
    | succ k =>
      have hk := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (k+1)
      have hks := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (k+1+1)
      have hrec := ih (a-1) (b-1) (target-1) (k+1).bits.length
      have htail : downLoopBound m (a-1) (b-1) (target-1) (k+1)
          (k+1).bits.length≤
          (k+1).bits.length+10000*(k+1+1)*(m+a+b+target+(k+1)+2) := by
        apply hrec.trans
        gcongr <;> omega
      rw [downLoopBound]
      simp only [Nat.succ_ne_zero,ite_false]
      nlinarith only [ha,hb,ht,hm,hk,hks,htail,Nat.zero_le a,Nat.zero_le b,
        Nat.zero_le target,Nat.zero_le m,Nat.zero_le testLen,Nat.zero_le k]

theorem down_loop_execution (m a b target k : ℕ) (f : Store) (v : Local)
    (hc : f (.work .count)=k.bits) (hm : f (.work .m)=m.bits)
    (ha : f (.work .a)=a.bits) (hb : f (.work .b)=b.bits)
    (ht : f (.work .target)=target.bits) (hf : ScratchClean f) :
    ∃ ticks w,ticks≤downLoopBound m a b target k (f (.work .test)).length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC .andDownLoop)),v,f⟩=
      some ⟨some (.main (stagePC (.flipStart true))),w,
        downLoopStore f m a b target k⟩ := by
  induction k generalizing a b target f v with
  | zero =>
    have hcount : f (.work .count)=[] := hc
    have hvalue : binaryValue (f (.work .count))=0 := by simp [hcount,binaryValue]
    have hd := decrement_zero_action (stagePC .andDownLoop) (.work .count)
      rfl (by decide) f v hf.2.2.1 hvalue
    have hframe : Function.update f (.work .count)
        (List.replicate (f (.work .count)).length true)=f := by
      simp only [hcount,List.length_nil,List.replicate_zero]
      exact store_update_same f _ [] hcount
    rw [hframe] at hd
    simp only [hcount,List.length_nil,Nat.mul_zero,Nat.zero_add] at hd
    let u := putCounter v (false,none)
    have hb := branch_action (nextPC (stagePC .andDownLoop))
      .andDownTest (.flipStart true) rfl f u
    have hbr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
        ⟨some (.main (nextPC (stagePC .andDownLoop))),u,f⟩=
        some ⟨some (.main (stagePC (.flipStart true))),u,f⟩ := by
      simpa only [u,putCounter,Bool.false_eq_true,ite_false] using hb.1
    refine ⟨3+1,u,by simp only [downLoopBound,Nat.le_refl],?_⟩
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hd.1,Option.bind_some]
    simpa only [downLoopStore,ite_true] using hbr
  | succ k ih =>
    have hpositive : 0<binaryValue (f (.work .count)) := by
      rw [hc,binaryValue_bits]; omega
    obtain ⟨dticks,countBits,hdt,hlen,hval,hdrun,_⟩ :=
      decrement_positive_action (stagePC .andDownLoop) (.work .count)
        rfl (by decide) f v hf.2.2.1 hpositive
    rw [hc,binaryValue_bits] at hval
    have hv : binaryValue countBits=k := by omega
    let g := Function.update f (.work .count) countBits
    let u := putCounter v (true,none)
    have hg : ScratchClean g := by simpa [g,ScratchClean] using hf
    have hb₀ := branch_action (nextPC (stagePC .andDownLoop))
      .andDownTest (.flipStart true) rfl g u
    have hbranch : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1
        ⟨some (.main (nextPC (stagePC .andDownLoop))),u,g⟩=
        some ⟨some (.main (stagePC .andDownTest)),u,g⟩ := by
      simpa only [u,putCounter,ite_true] using hb₀.1
    have hgc : binaryValue (g (.work .count))=k := by simp [g,hv]
    have hgm : g (.work .m)=m.bits := by simp [g,hm]
    have hga : g (.work .a)=a.bits := by simp [g,ha]
    have hgb : g (.work .b)=b.bits := by simp [g,hb]
    have hgt : g (.work .target)=target.bits := by simp [g,ht]
    obtain ⟨tticks,testBits,w,htt,htlen,htrun⟩ :=
      and_down_test_execution m a b target k g u hgc hgm hga hgb hgt hg
    let aa := if k=0 then 0 else a
    let bb := if k=0 then 1 else b
    let target' := if k=0 then m else target
    let h := Function.update (Function.update (Function.update
      (Function.update (Function.update g (.work .count) k.bits)
        (.work .test) testBits) (.work .a) aa.bits) (.work .b) bb.bits)
          (.work .target) target'.bits
    have hh : ScratchClean h := by simpa [h,ScratchClean] using hg
    have hha : h (.work .a)=aa.bits := by simp [h]
    have hhb : h (.work .b)=bb.bits := by simp [h]
    have hht : h (.work .target)=target'.bits := by simp [h]
    have hca : h (.work .a)=(binaryValue (h (.work .a))).bits := by
      simp only [hha,binaryValue_bits]
    have hcb : h (.work .b)=(binaryValue (h (.work .b))).bits := by
      simp only [hhb,binaryValue_bits]
    have hct : h (.work .target)=(binaryValue (h (.work .target))).bits := by
      simp only [hht,binaryValue_bits]
    obtain ⟨z,_,hemit⟩ := toffoli_down_execution h w hh.1 hca hcb hct
    rw [hha,hhb,hht,binaryValue_bits,binaryValue_bits,binaryValue_bits] at hemit
    let bytes := NativeWord.encodeBlock ((NativeWord.toffoli aa bb target').reverse)
    let j := Function.update h (.work .source) (bytes.reverse++h (.work .source))
    have hj : ScratchClean j := by simpa [j,ScratchClean] using hh
    have hja : j (.work .a)=aa.bits := by simp [j,hha]
    have hjb : j (.work .b)=bb.bits := by simp [j,hhb]
    have hjt : j (.work .target)=target'.bits := by simp [j,hht]
    obtain ⟨nticks,q,hnt,hnrun⟩ := and_down_next_execution aa bb target' j z
      hja hjb hjt hj
    let out := Function.update (Function.update (Function.update j (.work .a)
      (aa-1).bits) (.work .b) (bb-1).bits) (.work .target) (target'-1).bits
    have hout : ScratchClean out := by simpa [out,ScratchClean] using hj
    have houtc : out (.work .count)=k.bits := by simp [out,j,h]
    have houtm : out (.work .m)=m.bits := by simp [out,j,h,g,hm]
    have houta : out (.work .a)=(aa-1).bits := by simp [out]
    have houtb : out (.work .b)=(bb-1).bits := by simp [out]
    have houtt : out (.work .target)=(target'-1).bits := by simp [out]
    obtain ⟨rticks,r,hrt,hrrun⟩ := ih (aa-1) (bb-1) (target'-1) out q
      houtc houtm houta houtb houtt hout
    have houttest : out (.work .test)=testBits := by simp [out,j,h]
    rw [houttest,htlen] at hrt
    have hfinal : downLoopStore out m (aa-1) (bb-1) (target'-1) k=
        downLoopStore f m a b target (k+1) := by
      by_cases hk : k=0
      · have htestzero : testBits=[] := by simpa [hk] using htlen
        funext bank
        cases bank with
        | numeric i => simp [downLoopStore,out,j,h,g,hk]
        | «meta» i => simp [downLoopStore,out,j,h,g,hk]
        | work wrk =>
          cases wrk <;>
            simp [downLoopStore,out,j,h,g,aa,bb,target',hk,htestzero,
              downLoopOps,bytes,NativeWord.encodeBlock]
      · funext bank
        cases bank with
        | numeric i => simp [downLoopStore,out,j,h,g,hk]
        | «meta» i => simp [downLoopStore,out,j,h,g,hk]
        | work wrk =>
          cases wrk <;>
            simp [downLoopStore,out,j,h,g,hk,aa,bb,target',downLoopOps,bytes,
              NativeWord.encodeBlock,List.flatMap_append,List.reverse_append,
              List.append_assoc]
    have hlen' : (g (.work .count)).length=(k+1).bits.length := by
      simpa only [g,Function.update_self,hc] using hlen
    have htest : g (.work .test)=f (.work .test) := by simp [g]
    rw [hlen',htest] at htt
    rw [hc] at hdt
    have hcost := toffoli_down_ticks h
    rw [hha,hhb,hht] at hcost
    refine ⟨dticks+(1+(tticks+(sourcePositionsTicks h false
      (List.finRange 15).reverse+(nticks+rticks)))),r,?_,?_⟩
    · simp only [downLoopBound]
      rw [hcost]
      dsimp only [aa,bb,target'] at hnt hrt ⊢
      omega
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hdrun,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hbranch,
        Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,htrun,Option.bind_some,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hemit,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hnrun,
        Option.bind_some]
      exact hrrun.trans (congrArg (fun store =>
        some (⟨some (.main (stagePC (.flipStart true))),r,store⟩ : Config)) hfinal)

theorem downLoopOps_range (m k : ℕ) :
    downLoopOps m k (m+k-2) (m+k-1) k=
      (List.range k).reverse.flatMap (fun j => (NativeWord.andStage m j).reverse) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [downLoopOps,List.range_succ,List.reverse_append]
    simp only [List.reverse_singleton,List.singleton_append,List.flatMap_cons]
    by_cases hk : k=0
    · subst k
      simp [NativeWord.andStage,downLoopOps]
    · simp only [hk,ite_false]
      have hhead : NativeWord.toffoli (k+1) (m+(k+1)-2) (m+(k+1)-1)=
          NativeWord.andStage m k := by
        rw [NativeWord.andStage,if_neg hk]
        congr 1
      have ha : k+1-1=k := by omega
      have hb : (m+(k+1)-2)-1=m+k-2 := by omega
      have ht : (m+(k+1)-1)-1=m+k-1 := by omega
      rw [hhead,ha,hb,ht,ih]

theorem downStages_actual (n : ℕ) :
    downLoopOps (2+n) (n+1) (2*n+1) (2*n+2) (n+1)=
      NativeWord.downStages (2+n) := by
  have h := downLoopOps_range (2+n) (n+1)
  have hb : 2+n+(n+1)-2=2*n+1 := by omega
  have ht : 2+n+(n+1)-1=2*n+2 := by omega
  have hk : 2+n-1=n+1 := by omega
  simpa only [hb,ht,NativeWord.downStages,hk] using h

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilder
