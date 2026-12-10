import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilderExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordCodecModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilder
open Turing



attribute [local simp] axis_value_normal axis_value_reverse

def pauliFields (second : Bool) : List Field :=
  [.literal 8,.literal (if second then 1 else 0),.natural (.work .wire)]

def pauliBytes (adj second : Bool) (wire : ℕ) (v : Local) : Bits :=
  natBits 8 ++ natBits (if second then 1 else 0) ++ natBits wire ++
    natBits (axisValue (!adj) v.first v.second)

theorem out_word_ne_wire (adj : Bool) : outWord adj≠.work .wire := by
  cases adj <;> decide

theorem out_word_ne_restore (adj : Bool) : outWord adj≠.work .restore := by
  cases adj <;> decide

/-- The Pauli record prefix is four actual actions. The saved pair of scan
bits survives the restoring natural-field emitter until the axis is emitted. -/
theorem pauli_record_execution (adj second : Bool) (wire : ℕ)
    (f : Store) (v : Local) (hn : f (.work .wire)=wire.bits)
    (hf : f (.work .restore)=[]) :
    ∃ w,SameControl v w ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (4*wire.bits.length+9)
        ⟨some (.main (stagePC (.pauliEmit adj second))),v,f⟩=
        some ⟨some (.main (after (stagePC (.pauliEmit adj second)) 4)),w,
          Function.update f (outWord adj)
            ((pauliBytes adj second wire v).reverse++f (outWord adj))⟩ := by
  let pc := stagePC (Stage.pauliEmit adj second)
  let out := outWord adj
  let fields := pauliFields second
  have hcode : ∀ i : Fin fields.length,
      current (after pc i.val)=(fields[i]).toAction out := by
    intro i
    cases adj <;> cases second <;> fin_cases i <;> rfl
  have hs : ∀ field ∈ fields,field.Safe out := by
    intro field h
    simp only [fields,pauliFields,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · trivial
    · trivial
    · exact ⟨Ne.symm (out_word_ne_wire adj),by decide⟩
  have hc : ∀ field ∈ fields,field.Canonical f := by
    intro field h
    simp only [fields,pauliFields,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · trivial
    · trivial
    · change f (.work .wire)=(binaryValue (f (.work .wire))).bits
      rw [hn,binaryValue_bits]
  obtain ⟨w,hw,hr,_⟩ := fields_execution pc out fields hcode
    (out_word_ne_restore adj) hs f v hf hc
  let g := Function.update f out ((fieldBytes f fields).reverse++f out)
  have hticks : (fields.map (Field.ticks f)).sum=4*wire.bits.length+8 := by
    simp [fields,pauliFields,Field.ticks,hn]
    omega
  have hlen : fields.length=3 := rfl
  have haxis : current (after pc 3)=.axis (!adj) out := by
    cases adj <;> cases second <;> rfl
  have ha := axis_action (after pc 3) (!adj) out haxis g w
  have hbytes : fieldBytes f fields=
      natBits 8 ++ natBits (if second then 1 else 0) ++ natBits wire := by
    cases second <;> simp [fieldBytes,fields,pauliFields,Field.value,hn,binaryValue_bits]
  have hp : Function.update g out
      ((natBits (axisValue (!adj) w.first w.second)).reverse++g out)=
      Function.update f out ((pauliBytes adj second wire v).reverse++f out) := by
    rw [hw.1,hw.2.1]
    simp only [g,Function.update_self,Function.update_idem,hbytes,pauliBytes,
      List.reverse_append,List.append_assoc]
  refine ⟨w,hw,?_⟩
  rw [hticks,hlen] at hr
  rw [show 4*wire.bits.length+9=(4*wire.bits.length+8)+1 from by omega,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr,Option.bind_some]
  have hnext : nextPC (after pc 3)=after pc 4 := rfl
  simpa only [hp,hnext] using ha

theorem pauli_emit_execution (adj second : Bool) (wire : ℕ)
    (f : Store) (v : Local) (hn : f (.work .wire)=wire.bits)
    (hf : ScratchClean f) (hpos : adj=false → 0<wire) :
    ∃ ticks w,ticks≤10*wire.bits.length+20 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC (.pauliEmit adj second))),v,f⟩=
        some ⟨some (.main (stagePC (.pauliLoop adj second))),w,
          Function.update
            (Function.update f (outWord adj)
              ((pauliBytes adj second wire v).reverse++f (outWord adj)))
            (.work .wire) (if adj then (wire+1).bits else (wire-1).bits)⟩ := by
  obtain ⟨w,_,hrecord⟩ := pauli_record_execution adj second wire f v hn hf.1
  let pc := stagePC (Stage.pauliEmit adj second)
  let g := Function.update f (outWord adj)
    ((pauliBytes adj second wire v).reverse++f (outWord adj))
  have hgclean : ScratchClean g := scratch_clean_out_word f hf adj _
  have hgn : g (.work .wire)=wire.bits := by
    simp only [g,Function.update_of_ne (Ne.symm (out_word_ne_wire adj)),hn]
  cases adj with
  | true =>
    have hi : current (after pc 4)=.increment (.work .wire) := rfl
    obtain ⟨ticks,ht,hr,_⟩ := increment_action (after pc 4) (.work .wire) hi
      (by decide) g w wire hgn hgclean.2.2.1
    let h := Function.update g (.work .wire) (wire+1).bits
    let z := putIO w none
    have hj : current (after pc 5)=.jump (.pauliLoop true second) := rfl
    have hjump := jump_action (after pc 5) (.pauliLoop true second) hj h z
    have hnext : nextPC (after pc 4)=after pc 5 := rfl
    rw [hnext] at hr
    refine ⟨(4*wire.bits.length+9)+ticks+1,z,by omega,?_⟩
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hrecord,Option.bind_some,hr,
      Option.bind_some]
    exact hjump.1
  | false =>
    have hpositive : 0<binaryValue (g (.work .wire)) := by
      rw [hgn,binaryValue_bits]
      exact hpos rfl
    have hd : current (after pc 4)=.decrement (.work .wire) := rfl
    obtain ⟨ticks,bits,ht,hlen,hval,hr,_⟩ :=
      decrement_positive_action (after pc 4) (.work .wire) hd (by decide)
        g w hgclean.2.2.1 hpositive
    rw [hgn,binaryValue_bits] at hval
    have hbits : binaryValue bits=wire-1 := by omega
    have hl : bits.length=wire.bits.length := by simpa only [hgn] using hlen
    let h := Function.update g (.work .wire) bits
    let z := putCounter w (true,none)
    have hclean := scratch_clean_wire g hgclean bits
    have hnorm : current (after pc 5)=.normalize (.work .wire) := rfl
    obtain ⟨nticks,hncost,hnrun,_⟩ := normalize_action (after pc 5) (.work .wire)
      hnorm (by decide) h z hclean.2.2.2
    have hvalue : h (.work .wire)=bits := by simp [h]
    rw [hvalue,hbits,Function.update_idem] at hnrun
    let finalStore := Function.update g (.work .wire) (wire-1).bits
    let finalLocal := putIO z none
    have hj : current (after pc 6)=.jump (.pauliLoop false second) := rfl
    have hjump := jump_action (after pc 6) (.pauliLoop false second) hj finalStore finalLocal
    have hnext₁ : nextPC (after pc 4)=after pc 5 := rfl
    have hnext₂ : nextPC (after pc 5)=after pc 6 := rfl
    rw [hnext₁] at hr
    rw [hnext₂] at hnrun
    refine ⟨(4*wire.bits.length+9)+(ticks+nticks)+1,finalLocal,?_,?_⟩
    · rw [hgn] at ht
      rw [hvalue,hl] at hncost
      omega
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hrecord,Option.bind_some,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr,Option.bind_some,hnrun,Option.bind_some]
      exact hjump.1

def axisScan (adj : Bool) (axes : List (Fin 4)) : Bits :=
  axes.flatMap (fun a => if adj then [a.val.testBit 0,a.val.testBit 1]
    else [a.val.testBit 1,a.val.testBit 0])

def scanWire (adj : Bool) (wire : ℕ) : ℕ := if adj then wire+1 else wire-1

def pauliScanOps (adj second : Bool) : ℕ → List (Fin 4) → List NativeWord.Opcode
  | _,[] => []
  | wire,a::axes => .pauli (if second then 1 else 0) wire a ::
      pauliScanOps adj second (scanWire adj wire) axes

theorem pair_pauli_bytes (adj second : Bool) (wire : ℕ) (axis : Fin 4) (v : Local) :
    pauliBytes adj second wire
      (putPair v (if adj then axis.val.testBit 0 else axis.val.testBit 1)
        (if adj then axis.val.testBit 1 else axis.val.testBit 0))=
      NativeWord.encodeOpcode (.pauli (if second then 1 else 0) wire axis) := by
  fin_cases axis <;> cases adj <;> cases second <;>
    simp [pauliBytes,putPair,axisValue,NativeWord.encodeOpcode,
      NativeWord.Opcode.fields,List.append_assoc]
  all_goals decide

theorem pauli_scan_execution (adj second : Bool) (axes : List (Fin 4))
    (wire : ℕ) (f : Store) (v : Local)
    (hs : f (.work .scan)=axisScan adj axes)
    (hn : f (.work .wire)=wire.bits) (hf : ScratchClean f)
    (hpos : adj=false → axes.length<wire) :
    ∃ ticks w,ticks≤100*(axes.length+1)*(wire+axes.length+2) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC (.pauliLoop adj second))),v,f⟩=
        some ⟨some (.main (stagePC (.pauliDone adj second))),w,
          Function.update
            (Function.update
              (Function.update f (.work .scan) []) (outWord adj)
                ((NativeWord.encodeBlock (pauliScanOps adj second wire axes)).reverse++
                  f (outWord adj)))
            (.work .wire)
              (if adj then (wire+axes.length).bits else (wire-axes.length).bits)⟩ := by
  induction axes generalizing wire f v with
  | nil =>
    have hscan : f (.work .scan)=[] := by simpa only [axisScan,List.flatMap_nil] using hs
    have he := pair_empty_action (stagePC (.pauliLoop adj second)) (.work .scan)
      (.pauliEmit adj second) (.pauliDone adj second) rfl f v hscan
    have hp : Function.update
        (Function.update (Function.update f (.work .scan) []) (outWord adj)
          ((NativeWord.encodeBlock (pauliScanOps adj second wire [])).reverse++f (outWord adj)))
        (.work .wire) (if adj then (wire+0).bits else (wire-0).bits)=f := by
      simp only [pauliScanOps,NativeWord.encodeBlock,List.flatMap_nil,List.reverse_nil,
        List.nil_append,Nat.add_zero,Nat.sub_zero,ite_self]
      rw [store_update_same f (.work .scan) [] hscan,
        store_update_same f (outWord adj) (f (outWord adj)) rfl,
        store_update_same f (.work .wire) wire.bits hn]
    refine ⟨1,putIO v none,by simp; omega,?_⟩
    simp only [List.length_nil]
    rw [hp]
    exact he.1
  | cons axis axes ih =>
    let a := if adj then axis.val.testBit 0 else axis.val.testBit 1
    let b := if adj then axis.val.testBit 1 else axis.val.testBit 0
    have hscan : f (.work .scan)=a::b::axisScan adj axes := by
      rw [hs]
      cases adj <;> rfl
    have hp := pair_cons_action (stagePC (.pauliLoop adj second)) (.work .scan)
      (.pauliEmit adj second) (.pauliDone adj second) rfl f v a b _ hscan
    let g := Function.update f (.work .scan) (axisScan adj axes)
    let u := putPair v a b
    have hg : ScratchClean g :=
      scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
    have hgn : g (.work .wire)=wire.bits := by simp [g,hn]
    obtain ⟨eticks,ew,het,herun⟩ := pauli_emit_execution adj second wire g u hgn hg
      (fun hadj => by have h := hpos hadj; simp only [List.length_cons] at h; omega)
    let out := outWord adj
    let bytes := NativeWord.encodeOpcode (.pauli (if second then 1 else 0) wire axis)
    have hbytes : pauliBytes adj second wire u=bytes := pair_pauli_bytes adj second wire axis v
    let h := Function.update (Function.update g out (bytes.reverse++g out))
      (.work .wire) (scanWire adj wire).bits
    have hh : ScratchClean h := scratch_clean_wire _ (scratch_clean_out_word g hg adj _) _
    have hhs : h (.work .scan)=axisScan adj axes := by
      cases adj <;> simp [h,out,g,outWord]
    have hhn : h (.work .wire)=(scanWire adj wire).bits := by simp [h]
    have hnextpos : adj=false → axes.length<scanWire adj wire := by
      intro hadj
      have h := hpos hadj
      simp only [List.length_cons] at h
      simp only [scanWire,hadj,Bool.false_eq_true,ite_false]
      omega
    obtain ⟨ticks,w,ht,hr⟩ := ih (scanWire adj wire) h ew hhs hhn hh hnextpos
    have hstep : (if adj then (wire+1).bits else (wire-1).bits)=(scanWire adj wire).bits := by
      cases adj <;> rfl
    rw [hbytes,hstep] at herun
    have hfinal : Function.update
        (Function.update (Function.update h (.work .scan) []) out
          ((NativeWord.encodeBlock (pauliScanOps adj second (scanWire adj wire) axes)).reverse++h out))
        (.work .wire)
          (if adj then (scanWire adj wire+axes.length).bits else
            (scanWire adj wire-axes.length).bits)=
        Function.update
          (Function.update (Function.update f (.work .scan) []) out
            ((NativeWord.encodeBlock (pauliScanOps adj second wire (axis::axes))).reverse++f out))
          (.work .wire)
            (if adj then (wire+(axis::axes).length).bits else (wire-(axis::axes).length).bits) := by
      have hwire : (if adj then (scanWire adj wire+axes.length).bits else
          (scanWire adj wire-axes.length).bits)=
          (if adj then (wire+(axis::axes).length).bits else (wire-(axis::axes).length).bits) := by
        cases adj <;> simp only [scanWire,List.length_cons,Bool.false_eq_true,ite_false,ite_true]
        · congr 1; omega
        · congr 1; omega
      rw [hwire]
      funext j
      by_cases hjw : j=.work .wire
      · subst j; simp
      · by_cases hjo : j=out
        · subst j
          cases adj <;>
            simp [h,g,out,outWord,NativeWord.encodeBlock,pauliScanOps,bytes,
              List.reverse_append,List.append_assoc]
        · by_cases hjs : j=.work .scan
          · subst j
            cases adj <;> simp [out,outWord]
          · simp [h,g,hjw,hjo,hjs]
    dsimp only [out] at hfinal
    rw [hfinal] at hr
    refine ⟨1+(eticks+ticks),w,?_,?_⟩
    · have hbits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le wire
      have hsize : scanWire adj wire+axes.length+2≤wire+(axis::axes).length+2 := by
        cases adj <;>
          simp only [scanWire,List.length_cons,Bool.false_eq_true,ite_false,ite_true] <;> omega
      have hrecursive := ht.trans (Nat.mul_le_mul_left (100*(axes.length+1)) hsize)
      simp only [List.length_cons] at hrecursive ⊢
      nlinarith only [hrecursive,het,hbits,Nat.zero_le wire,Nat.zero_le axes.length]
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hp.1,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,herun,Option.bind_some]
      exact hr

/-- The phase selector is read from its real fixed-width numeric bank. COPY
and normalization are paid before canonical natural emission. -/
theorem normalized_numeric_field (pc : PC) (port : Fin 191) (adj : Bool)
    (hcopy : current pc=.copy (.numeric port) (.work .code) false)
    (hnorm : current (nextPC pc)=.normalize (.work .code))
    (hemit : current (nextPC (nextPC pc))=.emitNat (.work .code) (outWord adj))
    (f : Store) (v : Local) (hf : ScratchClean f) :
    ∃ ticks,ticks≤10*(f (.numeric port)).length+(f (.work .code)).length+16 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main pc),v,f⟩=
        some ⟨some (.main (nextPC (nextPC (nextPC pc)))),putIO v none,
          Function.update
            (Function.update f (.work .code) (binaryValue (f (.numeric port))).bits)
            (outWord adj)
              ((natBits (binaryValue (f (.numeric port)))).reverse++f (outWord adj))⟩ := by
  obtain ⟨cticks,hct,hcrun,_⟩ := copy_action pc (.numeric port) (.work .code) false
    hcopy (by simp) (by simp) (by decide) (by simp) (by decide)
    f v hf.1 hf.2.1
  simp only [Bool.false_eq_true,ite_false] at hcrun
  let g := Function.update f (.work .code) (f (.numeric port))
  let u := putIO v none
  have hg : ScratchClean g :=
    scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
  have hgc : g (.work .code)=f (.numeric port) := by simp [g]
  obtain ⟨nticks,hnt,hnrun,_⟩ := normalize_action (nextPC pc) (.work .code)
    hnorm (by decide) g u hg.2.2.2
  let n := binaryValue (f (.numeric port))
  let h := Function.update f (.work .code) n.bits
  have hnormframe : Function.update g (.work .code) (binaryValue (g (.work .code))).bits=h := by
    simp only [hgc,g,h,n,Function.update_idem]
  rw [hnormframe] at hnrun
  have hh : ScratchClean h :=
    scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
  have hnc : h (.work .code)=n.bits := by simp [h]
  have hc_out : Bank.work Work.code≠outWord adj := by cases adj <;> decide
  have hou : h (outWord adj)=f (outWord adj) := by simp [h,Ne.symm hc_out]
  have herun := emit_nat_action (nextPC (nextPC pc)) (.work .code) (outWord adj)
    hemit (by decide) (out_word_ne_restore adj) hc_out h (putIO u none) n hnc hh.1
  rw [hou] at herun
  have hlen : n.bits.length≤(f (.numeric port)).length :=
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.canonical_length (f (.numeric port))
  refine ⟨cticks+(nticks+(4*n.bits.length+6)),?_,?_⟩
  · rw [hgc] at hnt
    omega
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hcrun,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hnrun,Option.bind_some]
    simpa only [u,put_io_put_io] using herun

def phaseBytes (f : Store) (inv : Bool) : Bits :=
  natBits 9 ++ natBits (binaryValue (f (.numeric 123))) ++
    natBits (binaryValue (f (.numeric 124))) ++ natBits (binaryValue (f (.numeric 125))) ++
    natBits (if inv then 1 else 0)

def phaseStore (f : Store) (adj inv : Bool) : Store :=
  Function.update
    (Function.update f (.work .code) (binaryValue (f (.numeric 125))).bits)
    (outWord adj) ((phaseBytes f inv).reverse++f (outWord adj))

/-- The full phase template reads and canonicalizes all three actual
fixed-width codes. Its premise identifies only the fixed eleven source
instructions, not a runtime trace or a supplied numerical result. -/
theorem phase_execution (pc : PC) (adj inv : Bool)
    (hcode : ∀ i : Fin 11,current (after pc i.val)=(phase (outWord adj) inv)[i])
    (f : Store) (v : Local) (hf : ScratchClean f) :
    ∃ ticks,ticks≤100*(1+(f (.numeric 123)).length+(f (.numeric 124)).length+
        (f (.numeric 125)).length+(f (.work .code)).length) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main pc),v,f⟩=
        some ⟨some (.main (after pc 11)),putIO v none,phaseStore f adj inv⟩ := by
  let out := outWord adj
  let f₁ := Function.update f out ((natBits 9).reverse++f out)
  have h₀ := literal_action pc out 9 (by
    simpa [phase,Fin.coe_ofNat_eq_mod,after_zero,out] using hcode 0) f v
  have hclean₁ : ScratchClean f₁ := scratch_clean_out_word f hf adj _
  have hc₁ : current (after pc 1)=.copy (.numeric 123) (.work .code) false := hcode 1
  have hn₁ : current (nextPC (after pc 1))=.normalize (.work .code) := by
    simpa [phase,Fin.coe_ofNat_eq_mod,next_after] using hcode 2
  have he₁ : current (nextPC (nextPC (after pc 1)))=.emitNat (.work .code) out := by
    simpa [phase,Fin.coe_ofNat_eq_mod,next_after,out] using hcode 3
  obtain ⟨ticks₁,ht₁,hr₁⟩ := normalized_numeric_field (after pc 1) 123 adj
    hc₁ hn₁ he₁ f₁ v hclean₁
  let f₂ := Function.update
    (Function.update f₁ (.work .code) (binaryValue (f₁ (.numeric 123))).bits) out
      ((natBits (binaryValue (f₁ (.numeric 123)))).reverse++f₁ out)
  have hclean₂ : ScratchClean f₂ := scratch_clean_out_word _
    (scratch_clean_update f₁ hclean₁ _ (by decide) (by decide) (by decide) (by decide) _) adj _
  have hc₂ : current (after pc 4)=.copy (.numeric 124) (.work .code) false := hcode 4
  have hn₂ : current (nextPC (after pc 4))=.normalize (.work .code) := by
    simpa [phase,Fin.coe_ofNat_eq_mod,next_after] using hcode 5
  have he₂ : current (nextPC (nextPC (after pc 4)))=.emitNat (.work .code) out := by
    simpa [phase,Fin.coe_ofNat_eq_mod,next_after,out] using hcode 6
  obtain ⟨ticks₂,ht₂,hr₂⟩ := normalized_numeric_field (after pc 4) 124 adj
    hc₂ hn₂ he₂ f₂ (putIO v none) hclean₂
  let f₃ := Function.update
    (Function.update f₂ (.work .code) (binaryValue (f₂ (.numeric 124))).bits) out
      ((natBits (binaryValue (f₂ (.numeric 124)))).reverse++f₂ out)
  have hclean₃ : ScratchClean f₃ := scratch_clean_out_word _
    (scratch_clean_update f₂ hclean₂ _ (by decide) (by decide) (by decide) (by decide) _) adj _
  have hc₃ : current (after pc 7)=.copy (.numeric 125) (.work .code) false := hcode 7
  have hn₃ : current (nextPC (after pc 7))=.normalize (.work .code) := by
    simpa [phase,Fin.coe_ofNat_eq_mod,next_after] using hcode 8
  have he₃ : current (nextPC (nextPC (after pc 7)))=.emitNat (.work .code) out := by
    simpa [phase,Fin.coe_ofNat_eq_mod,next_after,out] using hcode 9
  obtain ⟨ticks₃,ht₃,hr₃⟩ := normalized_numeric_field (after pc 7) 125 adj
    hc₃ hn₃ he₃ f₃ (putIO (putIO v none) none) hclean₃
  let f₄ := Function.update
    (Function.update f₃ (.work .code) (binaryValue (f₃ (.numeric 125))).bits) out
      ((natBits (binaryValue (f₃ (.numeric 125)))).reverse++f₃ out)
  have hlast : current (after pc 10)=.literal out (if inv then 1 else 0) := hcode 10
  have h₄ := literal_action (after pc 10) out (if inv then 1 else 0) hlast f₄
    (putIO (putIO (putIO v none) none) none)
  have hfinal : Function.update f₄ out
      ((natBits (if inv then 1 else 0)).reverse++f₄ out)=phaseStore f adj inv := by
    funext j
    by_cases hj : j=out
    · subst j
      cases adj <;>
        simp [f₄,f₃,f₂,f₁,out,outWord,phaseStore,phaseBytes,
          List.reverse_append,List.append_assoc]
    · by_cases hc : j=.work .code
      · subst j
        cases adj <;> simp [f₄,f₃,f₂,f₁,out,outWord,phaseStore]
      · simp [f₄,f₃,f₂,f₁,out,phaseStore,hj,hc]
  have hnumeric₁ : ∀ i,f₁ (.numeric i)=f (.numeric i) := by
    intro i; cases adj <;> simp [f₁,out,outWord]
  have hnumeric₂ : ∀ i,f₂ (.numeric i)=f (.numeric i) := by
    intro i; cases adj <;> simp [f₂,f₁,out,outWord]
  have hnumeric₃ : ∀ i,f₃ (.numeric i)=f (.numeric i) := by
    intro i; cases adj <;> simp [f₃,f₂,f₁,out,outWord]
  have hcode₁ : f₁ (.work .code)=f (.work .code) := by
    cases adj <;> simp [f₁,out,outWord]
  have hcode₂ : f₂ (.work .code)=(binaryValue (f (.numeric 123))).bits := by
    cases adj <;> simp [f₂,f₁,out,outWord]
  have hcode₃ : f₃ (.work .code)=(binaryValue (f (.numeric 124))).bits := by
    cases adj <;> simp [f₃,f₂,f₁,out,outWord]
  refine ⟨1+(ticks₁+(ticks₂+(ticks₃+1))),?_,?_⟩
  · rw [hnumeric₁,hcode₁] at ht₁
    rw [hnumeric₂,hcode₂] at ht₂
    rw [hnumeric₃,hcode₃] at ht₃
    have hl₁ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.canonical_length (f (.numeric 123))
    have hl₂ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.canonical_length (f (.numeric 124))
    omega
  · have hrun₀ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1 ⟨some (.main pc),v,f⟩=
        some ⟨some (.main (after pc 1)),v,f₁⟩ := h₀.1
    have hrun₁ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks₁ ⟨some (.main (after pc 1)),v,f₁⟩=
        some ⟨some (.main (after pc 4)),putIO v none,f₂⟩ := hr₁
    have hrun₂ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks₂
        ⟨some (.main (after pc 4)),putIO v none,f₂⟩=
        some ⟨some (.main (after pc 7)),putIO (putIO v none) none,f₃⟩ := hr₂
    have hrun₃ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks₃
        ⟨some (.main (after pc 7)),putIO (putIO v none) none,f₃⟩=
        some ⟨some (.main (after pc 10)),putIO (putIO (putIO v none) none) none,f₄⟩ := hr₃
    have hcast : ((if inv then 1 else 0 : Fin 16) : ℕ)=(if inv then 1 else 0 : ℕ) := by
      cases inv <;> rfl
    have hrun₄ := h₄.1
    rw [hcast,hfinal] at hrun₄
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hrun₀,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hrun₁,
      Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hrun₂,Option.bind_some,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hrun₃,Option.bind_some]
    simpa only [next_after,put_io_put_io] using hrun₄

def rotationBank (j : Fin 2) (field : Fin 3) : Bank :=
  .numeric (![if j=0 then 89 else 100,if j=0 then 90 else 101,
    if j=0 then 91 else 102] field)

def RotationCanonical (f : Store) : Prop :=
  ∀ j field,f (rotationBank j field)=(binaryValue (f (rotationBank j field))).bits

theorem rotation_execution (pc : PC) (adj : Bool) (j : Fin 2) (inv : Bool)
    (hcode : ∀ i : Fin 6,
      current (after pc i.val)=(rotation (outWord adj) j inv)[i])
    (f : Store) (v : Local) (hf : f (.work .restore)=[])
    (hcanon : RotationCanonical f) :
    ∃ w,SameControl v w ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (((rotationFields j inv).map (Field.ticks f)).sum)
        ⟨some (.main pc),v,f⟩=
        some ⟨some (.main (after pc 6)),w,
          Function.update f (outWord adj)
            ((NativeWord.encodeOpcode
              (NativeWord.rotationFrom (fun i => f (.numeric i)) j inv)).reverse++f (outWord adj))⟩ := by
  have hc : ∀ i : Fin (rotationFields j inv).length,
      current (after pc i.val)=((rotationFields j inv)[i]).toAction (outWord adj) := by
    intro i
    fin_cases i <;> exact hcode _
  have hs : ∀ field ∈ rotationFields j inv,field.Safe (outWord adj) := by
    intro field h
    simp only [rotationFields,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · cases adj <;> simp [Field.Safe,outWord]
    · cases adj <;> simp [Field.Safe,outWord]
    · cases adj <;> simp [Field.Safe,outWord]
    · trivial
  have hC := hcanon j 0
  have hS := hcanon j 1
  have hD := hcanon j 2
  have hcanonical : ∀ field ∈ rotationFields j inv,field.Canonical f := by
    intro field h
    simp only [rotationFields,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · exact hC
    · exact hS
    · exact hD
    · trivial
  obtain ⟨w,hw,hr,_⟩ := fields_execution pc (outWord adj) (rotationFields j inv)
    hc (out_word_ne_restore adj) hs f v hf hcanonical
  have hbytes : fieldBytes f (rotationFields j inv)=
      NativeWord.encodeOpcode (NativeWord.rotationFrom (fun i => f (.numeric i)) j inv) := by
    cases inv <;> fin_cases j <;>
      simp [fieldBytes,rotationFields,Field.value,NativeWord.encodeOpcode,
        NativeWord.Opcode.fields,NativeWord.rotationFrom,NativeWord.payload]
  rw [hbytes] at hr
  exact ⟨w,hw,hr⟩

theorem rotation_ticks_bound (f : Store) (j : Fin 2) (inv : Bool) (B : ℕ)
    (hB : ∀ field,(f (rotationBank j field)).length≤B) :
    ((rotationFields j inv).map (Field.ticks f)).sum≤12*B+21 := by
  have hC := hB 0
  have hS := hB 1
  have hD := hB 2
  change (f (.numeric (if j=0 then 89 else 100))).length≤B at hC
  change (f (.numeric (if j=0 then 90 else 101))).length≤B at hS
  change (f (.numeric (if j=0 then 91 else 102))).length≤B at hD
  simp only [rotationFields,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Field.ticks]
  omega

def numericView (f : Store) : Fin 191 → Bits := fun i => f (.numeric i)

def blockStore (f : Store) (out : Bank) (ops : List NativeWord.Opcode) : Store :=
  Function.update f out ((NativeWord.encodeBlock ops).reverse++f out)

theorem encode_block_append (xs ys : List NativeWord.Opcode) :
    NativeWord.encodeBlock (xs++ys)=NativeWord.encodeBlock xs++NativeWord.encodeBlock ys := by
  simp only [NativeWord.encodeBlock,List.flatMap_append]

theorem block_store_append (f : Store) (out : Bank) (xs ys : List NativeWord.Opcode) :
    blockStore (blockStore f out xs) out ys=blockStore f out (xs++ys) := by
  simp only [blockStore,Function.update_self,Function.update_idem,encode_block_append,
    List.reverse_append,List.append_assoc]

theorem block_store_singleton (f : Store) (out : Bank) (op : NativeWord.Opcode) :
    blockStore f out [op]=
      Function.update f out ((NativeWord.encodeOpcode op).reverse++f out) := by
  simp only [blockStore,NativeWord.encodeBlock,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem numeric_view_work_update (f : Store) (w : Work) (bits : Bits) :
    numericView (Function.update f (.work w) bits)=numericView f := by
  funext i
  simp [numericView]

theorem numeric_view_block (f : Store) (adj : Bool) (ops : List NativeWord.Opcode) :
    numericView (blockStore f (outWord adj) ops)=numericView f := by
  cases adj <;> exact numeric_view_work_update f _ _

theorem rotation_canonical_work_update (f : Store) (hf : RotationCanonical f)
    (w : Work) (bits : Bits) : RotationCanonical (Function.update f (.work w) bits) := by
  intro j field
  simpa [rotationBank] using hf j field

theorem rotation_canonical_block (f : Store) (hf : RotationCanonical f)
    (adj : Bool) (ops : List NativeWord.Opcode) :
    RotationCanonical (blockStore f (outWord adj) ops) := by
  cases adj <;> exact rotation_canonical_work_update f hf _ _

theorem scratch_clean_block (f : Store) (hf : ScratchClean f)
    (adj : Bool) (ops : List NativeWord.Opcode) :
    ScratchClean (blockStore f (outWord adj) ops) := scratch_clean_out_word f hf adj _

def PhaseSmall (f : Store) : Prop :=
  binaryValue (f (.numeric 123))<4 ∧ binaryValue (f (.numeric 124))<4 ∧
    binaryValue (f (.numeric 125))<4

theorem phase_bytes_eq (f : Store) (inv : Bool) (hf : PhaseSmall f) :
    phaseBytes f inv=NativeWord.encodeOpcode (NativeWord.phaseFrom (numericView f) inv) := by
  rcases hf with ⟨h₀,h₁,h₂⟩
  cases inv <;>
    simp [phaseBytes,NativeWord.encodeOpcode,NativeWord.Opcode.fields,
      NativeWord.phaseFrom,NativeWord.phaseCode,NativeWord.payload,numericView,
      Nat.mod_eq_of_lt h₀,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂,List.append_assoc]

theorem phase_small_block (f : Store) (hf : PhaseSmall f)
    (adj : Bool) (ops : List NativeWord.Opcode) : PhaseSmall (blockStore f (outWord adj) ops) := by
  cases adj <;> simpa [PhaseSmall,blockStore,outWord] using hf

def wordPrefixOps (f : Store) (adj : Bool) : List NativeWord.Opcode :=
  [NativeWord.rotationFrom (numericView f) 0 true,NativeWord.rotationFrom (numericView f) 1 true]++
    (if adj then [] else [NativeWord.phaseFrom (numericView f) false])

def wordPrefixStore (f : Store) (adj : Bool) : Store :=
  blockStore (if adj then f else
    Function.update f (.work .code) (binaryValue (f (.numeric 125))).bits)
    (outWord adj) (wordPrefixOps f adj)

theorem axis_scan_length (adj : Bool) (axes : List (Fin 4)) :
    (axisScan adj axes).length=2*axes.length := by
  induction axes with
  | nil => rfl
  | cons axis axes ih => cases adj <;> simp [axisScan] at ih ⊢ <;> omega

theorem axis_scan_reverse (axes : List (Fin 4)) :
    (axisScan true axes).reverse=axisScan false axes.reverse := by
  induction axes with
  | nil => rfl
  | cons axis axes ih =>
    simpa [axisScan,List.flatMap_append,List.reverse_append,List.reverse_cons,
      List.append_assoc] using congrArg (fun bits => bits++[axis.val.testBit 1,axis.val.testBit 0]) ih

def orderedAxes (adj : Bool) (axes : List (Fin 4)) : List (Fin 4) :=
  if adj then axes else axes.reverse

def initialWire (adj : Bool) (n : ℕ) : ℕ := if adj then 2 else n+1

def pauliStartStore (f : Store) (adj : Bool) (axes : List (Fin 4)) : Store :=
  Function.update (Function.update f (.work .scan) (axisScan adj (orderedAxes adj axes)))
    (.work .wire) (initialWire adj axes.length).bits

theorem pauli_start_execution (adj second : Bool) (axes : List (Fin 4))
    (f : Store) (v : Local)
    (hn : f (.meta 0)=axes.length.bits)
    (hp : f (.meta (if second then 2 else 1))=axisScan true axes)
    (hf : ScratchClean f) :
    ∃ ticks w,ticks≤20*(axes.length+(f (.work .scan)).length+(f (.work .wire)).length+1) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC (.pauliStart adj second))),v,f⟩=
        some ⟨some (.main (stagePC (.pauliLoop adj second))),w,pauliStartStore f adj axes⟩ := by
  let pc := stagePC (Stage.pauliStart adj second)
  have hc : current pc=.copy (.meta (if second then 2 else 1)) (.work .scan) (!adj) := rfl
  obtain ⟨cticks,hct,hcrun,_⟩ := copy_action pc (.meta (if second then 2 else 1))
    (.work .scan) (!adj) hc (by simp) (by simp) (by decide) (by simp) (by decide)
      f v hf.1 hf.2.1
  have hcopied : (if !adj then (f (.meta (if second then 2 else 1))).reverse
      else f (.meta (if second then 2 else 1)))=axisScan adj (orderedAxes adj axes) := by
    rw [hp]
    cases adj <;> simp [orderedAxes,axis_scan_reverse]
  rw [hcopied] at hcrun
  let g := Function.update f (.work .scan) (axisScan adj (orderedAxes adj axes))
  let u := putIO v none
  have hg : ScratchClean g :=
    scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
  rw [hp,axis_scan_length] at hct
  have hgw : g (.work .wire)=f (.work .wire) := by simp [g]
  cases adj with
  | true =>
    have hs : current (nextPC pc)=.set (.work .wire) 2 := rfl
    have hset := set_action (nextPC pc) (.work .wire) 2 hs g u
    let h := Function.update g (.work .wire) (2:ℕ).bits
    have hj : current (nextPC (nextPC pc))=.jump (.pauliLoop true second) := rfl
    have hjump := jump_action (nextPC (nextPC pc)) (.pauliLoop true second) hj h (putIO u none)
    refine ⟨cticks+((g (.work .wire)).length+2)+1,putIO u none,?_,?_⟩
    · rw [hgw]
      omega
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hcrun,Option.bind_some,hset.1,Option.bind_some]
      exact hjump.1
  | false =>
    have hmeta : g (.meta 0)=axes.length.bits := by simp [g,hn]
    have hwirecopy : current (nextPC pc)=.copy (.meta 0) (.work .wire) false := rfl
    obtain ⟨wticks,hwt,hwrun,_⟩ := copy_action (nextPC pc) (.meta 0) (.work .wire) false
      hwirecopy (by decide) (by decide) (by decide) (by decide) (by decide)
        g u hg.1 hg.2.1
    simp only [Bool.false_eq_true,ite_false,hmeta] at hwrun
    let h := Function.update g (.work .wire) axes.length.bits
    have hh : ScratchClean h := scratch_clean_wire g hg _
    have hhn : h (.work .wire)=axes.length.bits := by simp [h]
    have hi : current (nextPC (nextPC pc))=.increment (.work .wire) := rfl
    obtain ⟨iticks,hit,hirun,_⟩ := increment_action (nextPC (nextPC pc)) (.work .wire)
      hi (by decide) h (putIO u none) axes.length hhn hh.2.2.1
    let final := Function.update h (.work .wire) (axes.length+1).bits
    let w := putIO (putIO u none) none
    have hj : current (nextPC (nextPC (nextPC pc)))=.jump (.pauliLoop false second) := rfl
    have hjump := jump_action (nextPC (nextPC (nextPC pc))) (.pauliLoop false second) hj final w
    refine ⟨cticks+(wticks+iticks)+1,w,?_,?_⟩
    · rw [hmeta,hgw] at hwt
      have hl := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le axes.length
      omega
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hcrun,Option.bind_some,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hwrun,Option.bind_some,hirun,Option.bind_some]
      simpa only [final,h,w,put_io_put_io,Function.update_idem,
        pauliStartStore,initialWire,g,orderedAxes,Bool.false_eq_true,ite_false] using hjump.1

def pauliStringOps (adj second : Bool) (axes : List (Fin 4)) : List NativeWord.Opcode :=
  pauliScanOps adj second (initialWire adj axes.length) (orderedAxes adj axes)

def pauliStringStore (f : Store) (adj second : Bool) (axes : List (Fin 4)) : Store :=
  Function.update
    (Function.update (Function.update f (.work .scan) []) (.work .wire)
      (if adj then (axes.length+2).bits else (1:ℕ).bits))
    (outWord adj)
      ((NativeWord.encodeBlock (pauliStringOps adj second axes)).reverse++f (outWord adj))

def pauliSuccessor (adj second : Bool) : Stage :=
  if second=adj then .wordFinish adj else .pauliStart adj (!second)

/-- One complete metadata string includes paid COPY, real pair scanning,
address arithmetic and the final control decision. -/
theorem pauli_string_execution (adj second : Bool) (axes : List (Fin 4))
    (f : Store) (v : Local) (hn : f (.meta 0)=axes.length.bits)
    (hp : f (.meta (if second then 2 else 1))=axisScan true axes)
    (hf : ScratchClean f) :
    ∃ ticks w,ticks≤500*(axes.length+1)*
        (axes.length+(f (.work .scan)).length+(f (.work .wire)).length+5) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC (.pauliStart adj second))),v,f⟩=
        some ⟨some (.main (stagePC (pauliSuccessor adj second))),w,
          pauliStringStore f adj second axes⟩ := by
  obtain ⟨st,svar,hst,hsrun⟩ := pauli_start_execution adj second axes f v hn hp hf
  let g := pauliStartStore f adj axes
  have hg : ScratchClean g := scratch_clean_wire _
    (scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _) _
  have hgs : g (.work .scan)=axisScan adj (orderedAxes adj axes) := by
    simp [g,pauliStartStore]
  have hgw : g (.work .wire)=(initialWire adj axes.length).bits := by
    simp [g,pauliStartStore]
  have hpositive : adj=false → (orderedAxes adj axes).length < initialWire adj axes.length := by
    intro h
    simp [h,orderedAxes,initialWire]
  obtain ⟨lt,lvar,hlt,hlrun⟩ := pauli_scan_execution adj second (orderedAxes adj axes)
    (initialWire adj axes.length) g svar hgs hgw hg hpositive
  let last := Function.update
    (Function.update (Function.update g (.work .scan) []) (outWord adj)
      ((NativeWord.encodeBlock (pauliStringOps adj second axes)).reverse++g (outWord adj)))
    (.work .wire)
      (if adj then (initialWire adj axes.length+(orderedAxes adj axes).length).bits
        else (initialWire adj axes.length-(orderedAxes adj axes).length).bits)
  have hj : current (stagePC (.pauliDone adj second))=.jump (pauliSuccessor adj second) := rfl
  have hjump := jump_action (stagePC (.pauliDone adj second)) (pauliSuccessor adj second) hj last lvar
  have hlast : last=pauliStringStore f adj second axes := by
    funext j
    by_cases hw : j=.work .wire
    · subst j
      cases adj <;>
        simp [last,pauliStringStore,g,pauliStartStore,orderedAxes,initialWire,outWord,Nat.add_comm]
    · by_cases ho : j=outWord adj
      · subst j
        cases adj <;>
          simp [last,pauliStringStore,g,pauliStartStore,orderedAxes,initialWire,outWord]
      · by_cases hs : j=.work .scan
        · subst j
          cases adj <;>
            simp_all [last,pauliStringStore,g,pauliStartStore,orderedAxes,initialWire,outWord]
        · simp_all [last,pauliStringStore,g,pauliStartStore]
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program lt
    ⟨some (.main (stagePC (.pauliLoop adj second))),svar,g⟩=
    some ⟨some (.main (stagePC (.pauliDone adj second))),lvar,last⟩ at hlrun
  rw [hlast] at hlrun
  have hend := hjump.1
  rw [hlast] at hend
  refine ⟨st+lt+1,lvar,?_,?_⟩
  · have hlength : (orderedAxes adj axes).length=axes.length := by
      cases adj <;> simp [orderedAxes]
    rw [hlength] at hlt
    have hwbound : initialWire adj axes.length≤axes.length+2 := by
      cases adj <;> simp only [initialWire,ite_true,ite_false,Bool.false_eq_true] <;> omega
    have hlt' := hlt.trans (Nat.mul_le_mul_left (100*(axes.length+1))
      (show initialWire adj axes.length+axes.length+2≤2*axes.length+4 by omega))
    nlinarith only [hst,hlt',Nat.zero_le axes.length,
      Nat.zero_le (f (.work .scan)).length,Nat.zero_le (f (.work .wire)).length]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hsrun,Option.bind_some,hlrun,Option.bind_some]
    exact hend

theorem pauli_string_numeric (f : Store) (adj second : Bool) (axes : List (Fin 4)) :
    numericView (pauliStringStore f adj second axes)=numericView f := by
  funext i
  cases adj <;> simp [numericView,pauliStringStore,outWord]

theorem pauli_string_metadata (f : Store) (adj second : Bool) (axes : List (Fin 4)) (i : Fin 5) :
    pauliStringStore f adj second axes (.meta i)=f (.meta i) := by
  cases adj <;> simp [pauliStringStore,outWord]

theorem pauli_string_scratch_clean (f : Store) (hf : ScratchClean f)
    (adj second : Bool) (axes : List (Fin 4)) :
    ScratchClean (pauliStringStore f adj second axes) := by
  apply scratch_clean_out_word
  apply scratch_clean_wire
  exact scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) []

theorem pauli_string_rotation_canonical (f : Store) (hf : RotationCanonical f)
    (adj second : Bool) (axes : List (Fin 4)) :
    RotationCanonical (pauliStringStore f adj second axes) := by
  intro j field
  have hn := congrFun (pauli_string_numeric f adj second axes)
  have hbank : pauliStringStore f adj second axes (rotationBank j field)=
      f (rotationBank j field) := hn _
  simpa only [hbank] using hf j field

theorem pauli_string_phase_small (f : Store) (hf : PhaseSmall f)
    (adj second : Bool) (axes : List (Fin 4)) :
    PhaseSmall (pauliStringStore f adj second axes) := by
  change binaryValue (numericView (pauliStringStore f adj second axes) 123)<4 ∧
    binaryValue (numericView (pauliStringStore f adj second axes) 124)<4 ∧
    binaryValue (numericView (pauliStringStore f adj second axes) 125)<4
  rw [pauli_string_numeric]
  exact hf

theorem pauli_string_other_work (f : Store) (adj second : Bool) (axes : List (Fin 4))
    (work : Work) (hscan : work≠.scan) (hwire : work≠.wire)
    (hout : Bank.work work≠outWord adj) :
    pauliStringStore f adj second axes (.work work)=f (.work work) := by
  simp only [pauliStringStore,Function.update_of_ne hout,
    Function.update_of_ne (show Bank.work work≠.work .wire from by simpa using hwire),
    Function.update_of_ne (show Bank.work work≠.work .scan from by simpa using hscan)]

theorem pair_rotation_execution (pc : PC) (adj : Bool) (a b : Fin 2) (ia ib : Bool)
    (ha : ∀i : Fin 6,current (after pc i.val)=(rotation (outWord adj) a ia)[i])
    (hb : ∀i : Fin 6,current (after (after pc 6) i.val)=(rotation (outWord adj) b ib)[i])
    (f : Store) (v : Local) (hf : ScratchClean f) (hc : RotationCanonical f)
    (B : ℕ) (hB : ∀j field,(f (rotationBank j field)).length≤B) :
    ∃ ticks w,ticks≤24*B+42 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main pc),v,f⟩=
        some ⟨some (.main (after pc 12)),w,blockStore f (outWord adj)
          [NativeWord.rotationFrom (numericView f) a ia,
            NativeWord.rotationFrom (numericView f) b ib]⟩ := by
  obtain ⟨u,_,h₀⟩ := rotation_execution pc adj a ia ha f v hf.1 hc
  let f₁ := blockStore f (outWord adj) [NativeWord.rotationFrom (numericView f) a ia]
  rw [← block_store_singleton] at h₀
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (((rotationFields a ia).map (Field.ticks f)).sum)
    ⟨some (.main pc),v,f⟩=some ⟨some (.main (after pc 6)),u,f₁⟩ at h₀
  have hf₁ : ScratchClean f₁ := scratch_clean_block f hf adj _
  have hc₁ : RotationCanonical f₁ := rotation_canonical_block f hc adj _
  obtain ⟨w,_,h₁⟩ := rotation_execution (after pc 6) adj b ib hb f₁ u hf₁.1 hc₁
  have hnum : numericView f₁=numericView f := numeric_view_block f adj _
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (((rotationFields b ib).map (Field.ticks f₁)).sum)
    ⟨some (.main (after pc 6)),u,f₁⟩=
    some ⟨some (.main (after pc 12)),w,
      Function.update f₁ (outWord adj)
        ((NativeWord.encodeOpcode (NativeWord.rotationFrom (numericView f₁) b ib)).reverse++f₁ (outWord adj))⟩ at h₁
  rw [hnum,← block_store_singleton] at h₁
  have hbound₀ := rotation_ticks_bound f a ia B (hB a)
  have hbound₁ : ((rotationFields b ib).map (Field.ticks f₁)).sum≤12*B+21 := by
    apply rotation_ticks_bound f₁ b ib B
    intro field
    have heq : f₁ (rotationBank b field)=f (rotationBank b field) := by
      cases adj <;> simp [f₁,blockStore,outWord,rotationBank]
    rw [heq]
    exact hB b field
  refine ⟨((rotationFields a ia).map (Field.ticks f)).sum+
    ((rotationFields b ib).map (Field.ticks f₁)).sum,w,by omega,?_⟩
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,h₀,Option.bind_some,h₁]
  rw [show blockStore f₁ (outWord adj) [NativeWord.rotationFrom (numericView f) b ib]=
      blockStore f (outWord adj)
        [NativeWord.rotationFrom (numericView f) a ia,NativeWord.rotationFrom (numericView f) b ib] from
      block_store_append f (outWord adj) _ _]

def wordSuffixOps (f : Store) (adj : Bool) : List NativeWord.Opcode :=
  (if adj then [NativeWord.phaseFrom (numericView f) true] else [])++
    [NativeWord.rotationFrom (numericView f) 1 false,NativeWord.rotationFrom (numericView f) 0 false]

def wordSuffixStore (f : Store) (adj : Bool) : Store :=
  blockStore (if adj then Function.update f (.work .code) (binaryValue (f (.numeric 125))).bits else f)
    (outWord adj) (wordSuffixOps f adj)

attribute [local irreducible] program Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun

theorem after_after (pc : PC) (a b : ℕ) :
    after (after pc a) b=after pc (a+b) := by
  simpa only [after,Nat.add_comm] using
    (Function.iterate_add_apply nextPC b a pc).symm

theorem after_stage_pc (stage : Stage) (n : ℕ) (hn : n<32) :
    after (stagePC stage) n=(stage,⟨n,hn⟩) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← next_after,ih (by omega)]
    apply Prod.ext
    · rfl
    · apply Fin.ext
      exact Nat.mod_eq_of_lt hn

theorem word_start_phase_code (i : Fin 11) :
    current (after (after (stagePC (.wordStart false)) 12) i.val)=
      (phase (outWord false) false)[i] := by
  rw [after_after,after_stage_pc _ _ (by omega)]
  fin_cases i <;> rfl

theorem pauli_scan_forward_ofFn (n : ℕ) (p : Fin n → Fin 4) (second : Bool) (wire : ℕ) :
    pauliScanOps true second wire (List.ofFn p)=
      List.ofFn (fun i : Fin n => NativeWord.Opcode.pauli
        (if second then 1 else 0) (wire+i.val) (p i)) := by
  induction n generalizing wire with
  | zero => simp [pauliScanOps]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    simp only [pauliScanOps,scanWire,ite_true]
    rw [ih]
    congr 1
    apply congrArg List.ofFn
    funext i
    congr 1
    simp only [Fin.val_succ]
    omega

theorem pauli_scan_reverse_ofFn (n : ℕ) (p : Fin n → Fin 4) (second : Bool) (wire : ℕ) :
    pauliScanOps false second (wire+n-1) (List.ofFn p).reverse=
      (List.ofFn (fun i : Fin n => NativeWord.Opcode.pauli
        (if second then 1 else 0) (wire+i.val) (p i))).reverse := by
  induction n generalizing wire with
  | zero => simp [pauliScanOps]
  | succ n ih =>
    conv_lhs => rw [List.ofFn_succ_last,List.reverse_concat]
    conv_rhs => rw [List.ofFn_succ_last,List.reverse_concat]
    have hw : wire+(n+1)-1=wire+n := by omega
    rw [pauliScanOps,hw]
    simp only [scanWire,Bool.false_eq_true,ite_false,Fin.val_last,Fin.val_castSucc]
    rw [ih]

theorem pauli_string_ops_ofFn (adj second : Bool) (n : ℕ) (p : Fin n → Fin 4) :
    pauliStringOps adj second (List.ofFn p)=
      if adj then List.ofFn (fun i : Fin n => NativeWord.Opcode.pauli
          (if second then 1 else 0) (2+i.val) (p i))
      else (List.ofFn (fun i : Fin n => NativeWord.Opcode.pauli
          (if second then 1 else 0) (2+i.val) (p i))).reverse := by
  cases adj
  · have hw : n+1=2+n-1 := by omega
    simpa only [pauliStringOps,initialWire,orderedAxes,Bool.false_eq_true,ite_false,
      List.length_ofFn,hw] using pauli_scan_reverse_ofFn n p second 2
  · simpa only [pauliStringOps,initialWire,orderedAxes,ite_true] using
      pauli_scan_forward_ofFn n p second 2

def oneWordOps {n : ℕ} (f : Store) (adj : Bool) (p q : Fin n → Fin 4) : List NativeWord.Opcode :=
  wordPrefixOps f adj ++
    pauliStringOps adj (!adj) (List.ofFn (if adj then p else q)) ++
    pauliStringOps adj adj (List.ofFn (if adj then q else p)) ++ wordSuffixOps f adj

theorem rotation_from_adjoint (f : Store) (j : Fin 2) (inv : Bool) :
    (NativeWord.rotationFrom (numericView f) j inv).adjoint=
      NativeWord.rotationFrom (numericView f) j (!inv) := rfl

theorem phase_from_adjoint (f : Store) (inv : Bool) :
    (NativeWord.phaseFrom (numericView f) inv).adjoint=
      NativeWord.phaseFrom (numericView f) (!inv) := rfl

theorem one_word_ops_eq {n : ℕ} (f : Store) (adj : Bool) (p q : Fin n → Fin 4) :
    oneWordOps f adj p q=
      if adj then NativeWord.adjoint (NativeWord.expectedW (numericView f) p q)
      else NativeWord.expectedW (numericView f) p q := by
  cases adj <;>
    simp [oneWordOps,wordPrefixOps,wordSuffixOps,pauli_string_ops_ofFn,
      NativeWord.expectedW,NativeWord.adjoint,List.reverse_append,List.map_append,
      List.map_ofFn,Function.comp_def,NativeWord.Opcode.adjoint,
      NativeWord.rotationFrom,NativeWord.phaseFrom,List.append_assoc]

theorem phase_store_block (f : Store) (adj inv : Bool) (hf : PhaseSmall f) :
    phaseStore f adj inv=
      blockStore (Function.update f (.work .code) (binaryValue (f (.numeric 125))).bits)
        (outWord adj) [NativeWord.phaseFrom (numericView f) inv] := by
  have hbytes := phase_bytes_eq f inv hf
  cases adj <;>
    simp [phaseStore,hbytes,blockStore,NativeWord.encodeBlock,outWord]

theorem phase_store_numeric (f : Store) (adj inv : Bool) :
    numericView (phaseStore f adj inv)=numericView f := by
  funext i
  cases adj <;> simp [numericView,phaseStore,outWord]

theorem phase_store_scratch (f : Store) (hf : ScratchClean f) (adj inv : Bool) :
    ScratchClean (phaseStore f adj inv) := by
  apply scratch_clean_out_word
  exact scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _

theorem phase_store_canonical (f : Store) (hf : RotationCanonical f) (adj inv : Bool) :
    RotationCanonical (phaseStore f adj inv) := by
  intro j field
  have hn := congrFun (phase_store_numeric f adj inv)
  have hbank : phaseStore f adj inv (rotationBank j field)=f (rotationBank j field) := hn _
  simpa only [hbank] using hf j field

theorem word_finish_execution (adj : Bool) (f : Store) (v : Local)
    (hf : ScratchClean f) (hc : RotationCanonical f) (hp : PhaseSmall f)
    (B : ℕ) (hB : ∀ bank,(f bank).length≤B) :
    ∃ ticks w,ticks≤1000*(B+1) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main (stagePC (.wordFinish adj))),v,f⟩=
        some ⟨some (.main (stagePC (if adj then .sourceStart else .wordStart true))),w,
          wordSuffixStore f adj⟩ := by
  let pc := stagePC (Stage.wordFinish adj)
  cases adj with
  | false =>
    have hcode₀ : ∀i : Fin 6,current (after pc i.val)=(rotation (outWord false) 1 false)[i] := by
      intro i
      rw [after_stage_pc _ _ (by omega)]
      fin_cases i <;> rfl
    have hcode₁ : ∀i : Fin 6,current (after (after pc 6) i.val)=(rotation (outWord false) 0 false)[i] := by
      intro i
      rw [after_after,after_stage_pc _ _ (by omega)]
      fin_cases i <;> rfl
    obtain ⟨ticks,w,ht,hr⟩ := pair_rotation_execution pc false 1 0 false false hcode₀ hcode₁
      f v hf hc B (fun _ _ => hB _)
    let g := blockStore f (outWord false)
      [NativeWord.rotationFrom (numericView f) 1 false,NativeWord.rotationFrom (numericView f) 0 false]
    have hj : current (after pc 12)=.jump (.wordStart true) := by
      rw [after_stage_pc _ _ (by decide)]
      rfl
    have hjump := jump_action (after pc 12) (.wordStart true) hj g w
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main pc),v,f⟩=
      some ⟨some (.main (after pc 12)),w,g⟩ at hr
    refine ⟨ticks+1,w,by omega,?_⟩
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr,Option.bind_some]
    simpa only [wordSuffixStore,wordSuffixOps,Bool.false_eq_true,ite_false,List.nil_append] using hjump.1
  | true =>
    have hcodeP : ∀i : Fin 11,current (after pc i.val)=(phase (outWord true) true)[i] := by
      intro i
      rw [after_stage_pc _ _ (by omega)]
      fin_cases i <;> rfl
    obtain ⟨pt,hpt,hprun⟩ := phase_execution pc true true hcodeP f v hf
    let f₁ := phaseStore f true true
    have hf₁ := phase_store_scratch f hf true true
    have hc₁ := phase_store_canonical f hc true true
    have hcode₀ : ∀i : Fin 6,current (after (after pc 11) i.val)=
        (rotation (outWord true) 1 false)[i] := by
      intro i
      rw [after_after,after_stage_pc _ _ (by omega)]
      fin_cases i <;> rfl
    have hcode₁ : ∀i : Fin 6,current (after (after (after pc 11) 6) i.val)=
        (rotation (outWord true) 0 false)[i] := by
      intro i
      rw [after_after,after_after,after_stage_pc _ _ (by omega)]
      fin_cases i <;> rfl
    have hnum : numericView f₁=numericView f := phase_store_numeric f true true
    have hrotBound : ∀j field,(f₁ (rotationBank j field)).length≤B := by
      intro j field
      have hbank : f₁ (rotationBank j field)=f (rotationBank j field) := congrFun hnum _
      rw [hbank]
      exact hB _
    obtain ⟨rt,w,hrt,hrrun⟩ := pair_rotation_execution (after pc 11) true 1 0 false false
      hcode₀ hcode₁ f₁ (putIO v none) hf₁ hc₁ B hrotBound
    let g := blockStore f₁ (outWord true)
      [NativeWord.rotationFrom (numericView f₁) 1 false,NativeWord.rotationFrom (numericView f₁) 0 false]
    simp only [after_after] at hrrun
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program rt ⟨some (.main (after pc 11)),putIO v none,f₁⟩=
      some ⟨some (.main (after pc 23)),w,g⟩ at hrrun
    have hj : current (after pc 23)=.jump .sourceStart := by
      rw [after_stage_pc _ _ (by decide)]
      rfl
    have hjump := jump_action (after pc 23) .sourceStart hj g w
    have hg : g=wordSuffixStore f true := by
      dsimp only [g]
      rw [hnum]
      dsimp only [f₁]
      rw [phase_store_block f true true hp,block_store_append]
      rfl
    have hpcost : pt≤100*(1+4*B) := by
      have h₀ := hB (.numeric 123)
      have h₁ := hB (.numeric 124)
      have h₂ := hB (.numeric 125)
      have h₃ := hB (.work .code)
      omega
    refine ⟨pt+rt+1,w,by omega,?_⟩
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hprun,Option.bind_some,hrrun,Option.bind_some]
    simpa only [hg,ite_true] using hjump.1


private theorem phase_cost_cap (pt a b c d B : ℕ)
    (hpt : pt≤100*(1+a+b+c+d))
    (ha : a≤B) (hb : b≤B) (hc : c≤B) (hd : d≤B) :
    pt≤100*(1+4*B) := by omega

private theorem rotation_prefix_cost_cap (a b B : ℕ)
    (ha : a≤12*B+21) (hb : b≤12*B+21) : a+b+1≤1000*(B+1) := by omega

private theorem prefix_cost_cap (a b pt B : ℕ)
    (ha : a≤12*B+21) (hb : b≤12*B+21) (hpt : pt≤100*(1+4*B)) :
    a+(b+pt)+1≤1000*(B+1) := by omega

theorem code_update_block (f : Store) (out : Bank) (ops : List NativeWord.Opcode)
    (bank : Bank) (h : bank≠out) (bits : Bits) :
    Function.update (blockStore f out ops) bank bits=
      blockStore (Function.update f bank bits) out ops := by
  simpa only [blockStore,Function.update_of_ne h.symm] using
    (Function.update_comm h.symm ((NativeWord.encodeBlock ops).reverse++f out) bits f)

theorem word_start_execution (adj : Bool) (f : Store) (v : Local)
    (hf : ScratchClean f) (hc : RotationCanonical f) (hp : PhaseSmall f)
    (B : ℕ) (hB : ∀ bank,(f bank).length≤B) :
    ∃ ticks w,ticks≤1000*(B+1) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main (stagePC (.wordStart adj))),v,f⟩=
        some ⟨some (.main (stagePC (.pauliStart adj (!adj)))),w,wordPrefixStore f adj⟩ := by
  let pc := stagePC (Stage.wordStart adj)
  let out := outWord adj
  let r₀ := NativeWord.rotationFrom (numericView f) 0 true
  let r₁ := NativeWord.rotationFrom (numericView f) 1 true
  have hcode₀ : ∀ i : Fin 6,current (after pc i.val)=(rotation out 0 true)[i] := by
    intro i
    cases adj <;> fin_cases i <;> rfl
  obtain ⟨u,_,hr₀⟩ := rotation_execution pc adj 0 true hcode₀ f v hf.1 hc
  let f₁ := blockStore f out [r₀]
  have hframe₀ : Function.update f out ((NativeWord.encodeOpcode r₀).reverse++f out)=f₁ :=
    (block_store_singleton f out r₀).symm
  have hr₀ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (((rotationFields 0 true).map (Field.ticks f)).sum)
      ⟨some (.main pc),v,f⟩=some ⟨some (.main (after pc 6)),u,f₁⟩ :=
    hr₀.trans (congrArg (fun store => some (⟨some (.main (after pc 6)),u,store⟩ : Config)) hframe₀)
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (((rotationFields 0 true).map (Field.ticks f)).sum)
    ⟨some (.main pc),v,f⟩=some ⟨some (.main (after pc 6)),u,f₁⟩ at hr₀
  have hf₁ : ScratchClean f₁ := scratch_clean_block f hf adj _
  have hc₁ : RotationCanonical f₁ := rotation_canonical_block f hc adj _
  have hp₁ : PhaseSmall f₁ := phase_small_block f hp adj _
  have hcode₁ : ∀ i : Fin 6,current (after (after pc 6) i.val)=(rotation out 1 true)[i] := by
    intro i
    cases adj <;> fin_cases i <;> rfl
  obtain ⟨u₁,_,hr₁⟩ := rotation_execution (after pc 6) adj 1 true hcode₁ f₁ u hf₁.1 hc₁
  have hnum₁ : numericView f₁=numericView f := numeric_view_block f adj _
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (((rotationFields 1 true).map (Field.ticks f₁)).sum)
    ⟨some (.main (after pc 6)),u,f₁⟩=
    some ⟨some (.main (after pc 12)),u₁,
      Function.update f₁ out ((NativeWord.encodeOpcode (NativeWord.rotationFrom (numericView f₁) 1 true)).reverse++f₁ out)⟩ at hr₁
  have hframe₁ : Function.update f₁ out
      ((NativeWord.encodeOpcode (NativeWord.rotationFrom (numericView f₁) 1 true)).reverse++f₁ out)=
      blockStore f₁ out [r₁] := by
    rw [hnum₁]
    exact (block_store_singleton f₁ out r₁).symm
  have hr₁ : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (((rotationFields 1 true).map (Field.ticks f₁)).sum)
      ⟨some (.main (after pc 6)),u,f₁⟩=
      some ⟨some (.main (after pc 12)),u₁,blockStore f₁ out [r₁]⟩ :=
    hr₁.trans (congrArg (fun store => some (⟨some (.main (after pc 12)),u₁,store⟩ : Config)) hframe₁)
  let f₂ := blockStore f₁ out [r₁]
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program (((rotationFields 1 true).map (Field.ticks f₁)).sum)
    ⟨some (.main (after pc 6)),u,f₁⟩=some ⟨some (.main (after pc 12)),u₁,f₂⟩ at hr₁
  have hf₂ : ScratchClean f₂ := scratch_clean_block f₁ hf₁ adj _
  have hp₂ : PhaseSmall f₂ := phase_small_block f₁ hp₁ adj _
  have hnum₂ : numericView f₂=numericView f :=
    (numeric_view_block f₁ adj _).trans hnum₁
  have hrotBound₀ : ((rotationFields 0 true).map (Field.ticks f)).sum≤12*B+21 :=
    rotation_ticks_bound f 0 true B (fun field => hB _)
  have hrotBound₁ : ((rotationFields 1 true).map (Field.ticks f₁)).sum≤12*B+21 := by
    apply rotation_ticks_bound f₁ 1 true B
    intro field
    have heq : f₁ (rotationBank 1 field)=f (rotationBank 1 field) :=
      congrFun hnum₁ (![100,101,102] field)
    rw [heq]
    exact hB _
  have hf₂eq : f₂=blockStore f out [r₀,r₁] := by
    exact block_store_append f out [r₀] [r₁]
  cases adj with
  | true =>
    have hj : current (after pc 12)=.jump (.pauliStart true false) := by
      rw [after_stage_pc _ _ (by decide)]
      rfl
    have hjump := jump_action (after pc 12) (.pauliStart true false) hj f₂ u₁
    refine ⟨((rotationFields 0 true).map (Field.ticks f)).sum+
      ((rotationFields 1 true).map (Field.ticks f₁)).sum+1,u₁,
      rotation_prefix_cost_cap _ _ B hrotBound₀ hrotBound₁,?_⟩
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr₀,Option.bind_some,hr₁,Option.bind_some]
    have hstore : f₂=wordPrefixStore f true := by
      simpa only [wordPrefixStore,wordPrefixOps,ite_true,List.append_nil] using hf₂eq
    simpa only [hstore,Bool.not_true] using hjump.1
  | false =>
    have hcodeP : ∀ i : Fin 11,current (after (after pc 12) i.val)=(phase out false)[i] :=
      word_start_phase_code
    obtain ⟨pt,hpt,hprun⟩ := phase_execution (after pc 12) false false hcodeP f₂ u₁ hf₂
    have hpcost : pt≤100*(1+4*B) := by
      have h1 := hB (.numeric 123)
      have h2 := hB (.numeric 124)
      have h3 := hB (.numeric 125)
      have h4 := hB (.work .code)
      have hnum0 : ∀ i,f₂ (.numeric i)=f (.numeric i) := congrFun hnum₂
      have hcode_ne : (.work .code : Bank)≠out := by decide
      have hcode0 : f₂ (.work .code)=f (.work .code) := by
        simp only [f₂,f₁,blockStore,Function.update_of_ne hcode_ne]
      simp only [hnum0,hcode0] at hpt
      exact phase_cost_cap pt _ _ _ _ B hpt h1 h2 h3 h4
    let f₃ := phaseStore f₂ false false
    have hj : current (after pc 23)=.jump (.pauliStart false true) := by
      rw [after_stage_pc _ _ (by decide)]
      rfl
    have hjump := jump_action (after pc 23) (.pauliStart false true) hj f₃ (putIO u₁ none)
    simp only [after_after] at hprun
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program pt ⟨some (.main (after pc 12)),u₁,f₂⟩=
      some ⟨some (.main (after pc 23)),putIO u₁ none,f₃⟩ at hprun
    have hstore : f₃=wordPrefixStore f false := by
      dsimp only [f₃]
      rw [phase_store_block f₂ false false hp₂,hnum₂]
      have hvalue : binaryValue (f₂ (.numeric 125))=binaryValue (f (.numeric 125)) :=
        congrArg binaryValue (congrFun hnum₂ 125)
      rw [hvalue,hf₂eq,code_update_block f out [r₀,r₁] (.work .code) (by decide),
        block_store_append]
      rfl
    refine ⟨((rotationFields 0 true).map (Field.ticks f)).sum+
      (((rotationFields 1 true).map (Field.ticks f₁)).sum+pt)+1,putIO u₁ none,
      prefix_cost_cap _ _ pt B hrotBound₀ hrotBound₁ hpcost,?_⟩
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr₀,Option.bind_some,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr₁,Option.bind_some,hprun,Option.bind_some]
    simpa only [hstore,Bool.not_false] using hjump.1


theorem word_prefix_numeric (f : Store) (adj : Bool) :
    numericView (wordPrefixStore f adj)=numericView f := by
  cases adj <;>
    simp only [wordPrefixStore,Bool.false_eq_true,ite_false,ite_true,
      numeric_view_block,numeric_view_work_update]

theorem word_prefix_metadata (f : Store) (adj : Bool) (i : Fin 5) :
    wordPrefixStore f adj (.meta i)=f (.meta i) := by
  cases adj <;> simp [wordPrefixStore,blockStore,outWord]

theorem word_prefix_scratch (f : Store) (hf : ScratchClean f) (adj : Bool) :
    ScratchClean (wordPrefixStore f adj) := by
  cases adj
  · apply scratch_clean_block
    exact scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _
  · exact scratch_clean_block f hf true _

theorem word_prefix_rotation (f : Store) (hf : RotationCanonical f) (adj : Bool) :
    RotationCanonical (wordPrefixStore f adj) := by
  intro j field
  have h := congrFun (word_prefix_numeric f adj)
  have he : wordPrefixStore f adj (rotationBank j field)=f (rotationBank j field) := h _
  simpa only [he] using hf j field

theorem word_prefix_phase (f : Store) (hf : PhaseSmall f) (adj : Bool) :
    PhaseSmall (wordPrefixStore f adj) := by
  change binaryValue (numericView (wordPrefixStore f adj) 123)<4 ∧
    binaryValue (numericView (wordPrefixStore f adj) 124)<4 ∧
    binaryValue (numericView (wordPrefixStore f adj) 125)<4
  rw [word_prefix_numeric]
  exact hf

theorem word_suffix_numeric (f : Store) (adj : Bool) :
    numericView (wordSuffixStore f adj)=numericView f := by
  cases adj <;>
    simp only [wordSuffixStore,Bool.false_eq_true,ite_false,ite_true,
      numeric_view_block,numeric_view_work_update]

theorem word_suffix_metadata (f : Store) (adj : Bool) (i : Fin 5) :
    wordSuffixStore f adj (.meta i)=f (.meta i) := by
  cases adj <;> simp [wordSuffixStore,blockStore,outWord]

theorem word_suffix_scratch (f : Store) (hf : ScratchClean f) (adj : Bool) :
    ScratchClean (wordSuffixStore f adj) := by
  cases adj
  · exact scratch_clean_block f hf false _
  · apply scratch_clean_block
    exact scratch_clean_update f hf _ (by decide) (by decide) (by decide) (by decide) _

def oneWordStore {n : ℕ} (f : Store) (adj : Bool) (p q : Fin n → Fin 4) : Store :=
  wordSuffixStore
    (pauliStringStore
      (pauliStringStore (wordPrefixStore f adj) adj (!adj) (List.ofFn (if adj then p else q)))
      adj adj (List.ofFn (if adj then q else p))) adj

theorem one_word_numeric {n : ℕ} (f : Store) (adj : Bool) (p q : Fin n → Fin 4) :
    numericView (oneWordStore f adj p q)=numericView f := by
  simp only [oneWordStore,word_suffix_numeric,pauli_string_numeric,word_prefix_numeric]

theorem one_word_metadata {n : ℕ} (f : Store) (adj : Bool) (p q : Fin n → Fin 4)
    (i : Fin 5) : oneWordStore f adj p q (.meta i)=f (.meta i) := by
  simp only [oneWordStore,word_suffix_metadata,pauli_string_metadata,word_prefix_metadata]

theorem one_word_scratch {n : ℕ} (f : Store) (hf : ScratchClean f) (adj : Bool)
    (p q : Fin n → Fin 4) : ScratchClean (oneWordStore f adj p q) := by
  apply word_suffix_scratch
  apply pauli_string_scratch_clean
  apply pauli_string_scratch_clean
  exact word_prefix_scratch f hf adj

theorem word_prefix_at (f : Store) (adj : Bool) :
    wordPrefixStore f adj (outWord adj)=
      (NativeWord.encodeBlock (wordPrefixOps f adj)).reverse++f (outWord adj) := by
  cases adj <;> simp [wordPrefixStore,blockStore,outWord]

theorem word_suffix_at (f : Store) (adj : Bool) :
    wordSuffixStore f adj (outWord adj)=
      (NativeWord.encodeBlock (wordSuffixOps f adj)).reverse++f (outWord adj) := by
  cases adj <;> simp [wordSuffixStore,blockStore,outWord]

theorem pauli_string_at (f : Store) (adj second : Bool) (axes : List (Fin 4)) :
    pauliStringStore f adj second axes (outWord adj)=
      (NativeWord.encodeBlock (pauliStringOps adj second axes)).reverse++f (outWord adj) := by
  simp only [pauliStringStore,Function.update_self]

theorem one_word_output {n : ℕ} (f : Store) (adj : Bool) (p q : Fin n → Fin 4) :
    oneWordStore f adj p q (outWord adj)=
      (NativeWord.encodeBlock (if adj then NativeWord.adjoint (NativeWord.expectedW
        (numericView f) p q) else NativeWord.expectedW (numericView f) p q)).reverse++
          f (outWord adj) := by
  have hn : numericView
      (pauliStringStore
        (pauliStringStore (wordPrefixStore f adj) adj (!adj)
          (List.ofFn (if adj then p else q))) adj adj
          (List.ofFn (if adj then q else p)))=numericView f := by
    simp only [pauli_string_numeric,word_prefix_numeric]
  have hs : wordSuffixOps
      (pauliStringStore
        (pauliStringStore (wordPrefixStore f adj) adj (!adj)
          (List.ofFn (if adj then p else q))) adj adj
          (List.ofFn (if adj then q else p))) adj=wordSuffixOps f adj := by
    simp only [wordSuffixOps,hn]
  rw [← one_word_ops_eq f adj p q]
  simp only [oneWordStore,word_suffix_at,hs,pauli_string_at,word_prefix_at,
    oneWordOps,encode_block_append,List.reverse_append,List.append_assoc]

theorem one_word_frame {n : ℕ} (f : Store) (adj : Bool) (p q : Fin n → Fin 4)
    (bank : Bank) (hc : bank≠.work .code) (hs : bank≠.work .scan)
    (hw : bank≠.work .wire) (ho : bank≠outWord adj) :
    oneWordStore f adj p q bank=f bank := by
  cases adj <;>
    simp only [oneWordStore,wordSuffixStore,wordPrefixStore,pauliStringStore,
      blockStore,Bool.false_eq_true,ite_false,ite_true,Function.update_of_ne hc,
      Function.update_of_ne hs,Function.update_of_ne hw,Function.update_of_ne ho]

theorem one_word_scan {n : ℕ} (f : Store) (adj : Bool) (p q : Fin n → Fin 4) :
    oneWordStore f adj p q (.work .scan)=[] := by
  cases adj <;> simp [oneWordStore,wordSuffixStore,pauliStringStore,blockStore,outWord]

theorem one_word_wire {n : ℕ} (f : Store) (adj : Bool) (p q : Fin n → Fin 4) :
    oneWordStore f adj p q (.work .wire)=(if adj then n+2 else 1).bits := by
  cases adj <;>
    simp [oneWordStore,wordSuffixStore,pauliStringStore,blockStore,outWord]

def oneWordCap (d n B : ℕ) : ℕ :=
  let t₀ := 1000*(B+1)
  let B₁ := B+d*t₀
  let t₁ := 500*(n+1)*(n+2*B₁+5)
  let B₂ := B₁+d*t₁
  let t₂ := 500*(n+1)*(n+2*B₂+5)
  let B₃ := B₂+d*t₂
  t₀+t₁+t₂+1000*(B₃+1)

theorem one_word_cap_le (d n B : ℕ) :
    oneWordCap d n B≤100000000000000*(d+1)^3*(n+1)^2*(B+n+1) := by
  unfold oneWordCap
  dsimp only
  ring_nf
  omega

def twoWordCap (d n B : ℕ) : ℕ :=
  oneWordCap d n B+oneWordCap d n (B+d*oneWordCap d n B)

theorem two_word_cap_le (d n B : ℕ) :
    twoWordCap d n B≤1000000000000000000000000000000*(d+1)^7*(n+1)^4*(B+n+1) := by
  unfold twoWordCap oneWordCap
  dsimp only
  ring_nf
  omega

/-- This cap is linear in the original tape width and quadratic in n.
The intermediate widths come from the same actual runs. -/
theorem one_word_execution {n : ℕ} (adj : Bool) (p q : Fin n → Fin 4)
    (f : Store) (v : Local) (hf : ScratchClean f) (hc : RotationCanonical f)
    (hp : PhaseSmall f) (hn : f (.meta 0)=n.bits)
    (hpMeta : f (.meta 1)=axisScan true (List.ofFn p))
    (hqMeta : f (.meta 2)=axisScan true (List.ofFn q))
    (B : ℕ) (hB : ∀ bank,(f bank).length≤B) :
    ∃ ticks w,ticks≤oneWordCap (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes program) n B ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main (stagePC (.wordStart adj))),v,f⟩=
        some ⟨some (.main (stagePC (if adj then .sourceStart else .wordStart true))),w,
          oneWordStore f adj p q⟩ := by
  let d := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes program
  let t₀ := 1000*(B+1)
  let B₁ := B+d*t₀
  let t₁ := 500*(n+1)*(n+2*B₁+5)
  let B₂ := B₁+d*t₁
  let t₂ := 500*(n+1)*(n+2*B₂+5)
  let B₃ := B₂+d*t₂
  let f₁ := wordPrefixStore f adj
  obtain ⟨a,u,ha,hr₀⟩ := word_start_execution adj f v hf hc hp B hB
  have hB₁ : ∀ bank,(f₁ bank).length≤B₁ := by
    have h := NativeWordMachine.fixed_program_final_lengths_le program a B _ _ hr₀ hB
    intro bank
    exact (h bank).trans (Nat.add_le_add_left (Nat.mul_le_mul_left d ha) B)
  have hf₁ : ScratchClean f₁ := word_prefix_scratch f hf adj
  have hn₁ : f₁ (.meta 0)=(List.ofFn (if adj then p else q)).length.bits := by
    simpa only [List.length_ofFn,f₁,word_prefix_metadata] using hn
  have hp₁ : f₁ (.meta (if !adj then 2 else 1))=
      axisScan true (List.ofFn (if adj then p else q)) := by
    cases adj
    · simpa only [f₁,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,
        word_prefix_metadata] using hqMeta
    · simpa only [f₁,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
        word_prefix_metadata] using hpMeta
  obtain ⟨b,u₁,hb,hr₁⟩ := pauli_string_execution adj (!adj)
    (List.ofFn (if adj then p else q)) f₁ u hn₁ hp₁ hf₁
  let f₂ := pauliStringStore f₁ adj (!adj) (List.ofFn (if adj then p else q))
  have hb' : b≤t₁ := by
    have hs := hB₁ (.work .scan)
    have hw := hB₁ (.work .wire)
    simp only [List.length_ofFn] at hb
    dsimp only [t₁]
    exact hb.trans (Nat.mul_le_mul_left _ (by omega))
  have hB₂ : ∀ bank,(f₂ bank).length≤B₂ := by
    have h := NativeWordMachine.fixed_program_final_lengths_le program b B₁ _ _ hr₁ hB₁
    intro bank
    exact (h bank).trans (Nat.add_le_add_left (Nat.mul_le_mul_left d hb') B₁)
  have hf₂ := pauli_string_scratch_clean f₁ hf₁ adj (!adj)
    (List.ofFn (if adj then p else q))
  have hn₂ : f₂ (.meta 0)=(List.ofFn (if adj then q else p)).length.bits := by
    simpa only [List.length_ofFn,f₂,pauli_string_metadata,f₁,word_prefix_metadata] using hn
  have hp₂ : f₂ (.meta (if adj then 2 else 1))=
      axisScan true (List.ofFn (if adj then q else p)) := by
    cases adj
    · simpa only [f₂,f₁,Bool.false_eq_true,ite_false,pauli_string_metadata,
        word_prefix_metadata] using hpMeta
    · simpa only [f₂,f₁,ite_true,pauli_string_metadata,word_prefix_metadata] using hqMeta
  have hnext : pauliSuccessor adj (!adj)=.pauliStart adj adj := by cases adj <;> rfl
  rw [hnext] at hr₁
  obtain ⟨c,u₂,hc',hr₂⟩ := pauli_string_execution adj adj
    (List.ofFn (if adj then q else p)) f₂ u₁ hn₂ hp₂ hf₂
  let f₃ := pauliStringStore f₂ adj adj (List.ofFn (if adj then q else p))
  have hc'' : c≤t₂ := by
    have hs := hB₂ (.work .scan)
    have hw := hB₂ (.work .wire)
    simp only [List.length_ofFn] at hc'
    dsimp only [t₂]
    exact hc'.trans (Nat.mul_le_mul_left _ (by omega))
  have hB₃ : ∀ bank,(f₃ bank).length≤B₃ := by
    have h := NativeWordMachine.fixed_program_final_lengths_le program c B₂ _ _ hr₂ hB₂
    intro bank
    exact (h bank).trans (Nat.add_le_add_left (Nat.mul_le_mul_left d hc'') B₂)
  have hf₃ := pauli_string_scratch_clean f₂ hf₂ adj adj
    (List.ofFn (if adj then q else p))
  have hc₃ : RotationCanonical f₃ := pauli_string_rotation_canonical f₂
    (pauli_string_rotation_canonical f₁ (word_prefix_rotation f hc adj) adj (!adj) _)
      adj adj _
  have hp₃ : PhaseSmall f₃ := pauli_string_phase_small f₂
    (pauli_string_phase_small f₁ (word_prefix_phase f hp adj) adj (!adj) _) adj adj _
  have hfinish : pauliSuccessor adj adj=.wordFinish adj := by simp [pauliSuccessor]
  rw [hfinish] at hr₂
  obtain ⟨e,w,he,hr₃⟩ := word_finish_execution adj f₃ u₂ hf₃ hc₃ hp₃ B₃ hB₃
  refine ⟨a+b+c+e,w,?_,?_⟩
  · change a+b+c+e≤t₀+t₁+t₂+1000*(B₃+1)
    omega
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr₀,Option.bind_some,
      hr₁,Option.bind_some,hr₂,Option.bind_some]
    exact hr₃

def twoWordStore {n : ℕ} (f : Store) (p q : Fin n → Fin 4) : Store :=
  oneWordStore (oneWordStore f false p q) true p q

theorem two_word_execution {n : ℕ} (p q : Fin n → Fin 4)
    (f : Store) (v : Local) (hf : ScratchClean f) (hc : RotationCanonical f)
    (hp : PhaseSmall f) (hn : f (.meta 0)=n.bits)
    (hpMeta : f (.meta 1)=axisScan true (List.ofFn p))
    (hqMeta : f (.meta 2)=axisScan true (List.ofFn q))
    (B : ℕ) (hB : ∀ bank,(f bank).length≤B) :
    ∃ ticks w,ticks≤twoWordCap (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes program) n B ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main (stagePC (.wordStart false))),v,f⟩=
        some ⟨some (.main (stagePC .sourceStart)),w,twoWordStore f p q⟩ := by
  obtain ⟨a,u,ha,hr₀⟩ := one_word_execution
    false p q f v hf hc hp hn hpMeta hqMeta B hB
  let f₁ := oneWordStore f false p q
  let B₁ := B+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes program*oneWordCap (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes program) n B
  have hB₁ : ∀bank,(f₁ bank).length≤B₁ := by
    have h := NativeWordMachine.fixed_program_final_lengths_le program a B _ _ hr₀ hB
    intro bank
    exact (h bank).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes program) ha) B)
  have hf₁ := one_word_scratch f hf false p q
  have hnum : numericView f₁=numericView f := one_word_numeric f false p q
  have hc₁ : RotationCanonical f₁ := by
    intro j field
    have he : f₁ (rotationBank j field)=f (rotationBank j field) := congrFun hnum _
    simpa only [he] using hc j field
  have hp₁ : PhaseSmall f₁ := by
    change binaryValue (numericView f₁ 123)<4 ∧ binaryValue (numericView f₁ 124)<4 ∧
      binaryValue (numericView f₁ 125)<4
    rw [hnum]
    exact hp
  have hn₁ : f₁ (.meta 0)=n.bits := (one_word_metadata f false p q 0).trans hn
  have hpMeta₁ : f₁ (.meta 1)=axisScan true (List.ofFn p) :=
    (one_word_metadata f false p q 1).trans hpMeta
  have hqMeta₁ : f₁ (.meta 2)=axisScan true (List.ofFn q) :=
    (one_word_metadata f false p q 2).trans hqMeta
  obtain ⟨b,w,hb,hr₁⟩ := one_word_execution true p q f₁ u hf₁ hc₁ hp₁
    hn₁ hpMeta₁ hqMeta₁ B₁ hB₁
  simp only [Bool.false_eq_true,ite_false] at hr₀
  simp only [ite_true] at hr₁
  refine ⟨a+b,w,Nat.add_le_add ha hb,?_⟩
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr₀,Option.bind_some]
  exact hr₁

theorem two_word_numeric {n : ℕ} (f : Store) (p q : Fin n → Fin 4) :
    numericView (twoWordStore f p q)=numericView f := by
  simp only [twoWordStore,one_word_numeric]

theorem two_word_metadata {n : ℕ} (f : Store) (p q : Fin n → Fin 4) (i : Fin 5) :
    twoWordStore f p q (.meta i)=f (.meta i) := by
  simp only [twoWordStore,one_word_metadata]

theorem two_word_scratch {n : ℕ} (f : Store) (hf : ScratchClean f) (p q : Fin n → Fin 4) :
    ScratchClean (twoWordStore f p q) := by
  exact one_word_scratch _ (one_word_scratch f hf false p q) true p q

theorem two_word_frame {n : ℕ} (f : Store) (p q : Fin n → Fin 4) (bank : Bank)
    (hc : bank≠.work .code) (hs : bank≠.work .scan) (hw : bank≠.work .wire)
    (hword : bank≠.work .word) (hadj : bank≠.work .adjointWord) :
    twoWordStore f p q bank=f bank := by
  exact (one_word_frame _ true p q bank hc hs hw hadj).trans
    (one_word_frame f false p q bank hc hs hw hword)

theorem two_word_scan {n : ℕ} (f : Store) (p q : Fin n → Fin 4) :
    twoWordStore f p q (.work .scan)=[] := one_word_scan _ true p q

theorem two_word_wire {n : ℕ} (f : Store) (p q : Fin n → Fin 4) :
    twoWordStore f p q (.work .wire)=(n+2).bits := one_word_wire _ true p q

theorem two_word_output {n : ℕ} (f : Store) (p q : Fin n → Fin 4) :
    twoWordStore f p q (.work .word)=
      (NativeWord.encodeBlock (NativeWord.expectedW (numericView f) p q)).reverse++f (.work .word) ∧
    twoWordStore f p q (.work .adjointWord)=
      (NativeWord.encodeBlock (NativeWord.adjoint
        (NativeWord.expectedW (numericView f) p q))).reverse++f (.work .adjointWord) := by
  constructor
  · exact (one_word_frame _ true p q (.work .word)
      (by decide) (by decide) (by decide) (by decide)).trans
        (one_word_output f false p q)
  · have h := one_word_output (oneWordStore f false p q) true p q
    rw [one_word_numeric] at h
    have hframe := one_word_frame f false p q (.work .adjointWord)
      (by decide) (by decide) (by decide) (by decide)
    simpa only [twoWordStore,outWord,ite_true,hframe] using h


end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilder
