import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleArithmeticExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRecordPhase
set_option backward.isDefEq.respectTransparency false
/-! Actual precision-search and complete-bisection macro execution. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro BitStackComposition

theorem port_frame_override {k K : ℕ} (e : Fin k ↪ Fin K)
    (v w : Fin k → List Bool) (f : Fin K → List Bool) :
    framedTapes e v (framedTapes e w f)=framedTapes e v f := by
  funext r
  by_cases h : ∃ i,e i=r
  · obtain ⟨i,rfl⟩ := h
    rw [port_frame_at,port_frame_at]
  · rw [port_frame_off e _ _ r h,port_frame_off e _ _ r h,
      port_frame_off e _ _ r h]

theorem framed_atom_executes {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (p q : Fin s) (e : Fin k ↪ Register) (f : TapeFrame)
    (v w : Fin k → List Bool) (n : ℕ)
    (hr : bitStackRun P n ⟨p,v⟩=⟨q,w⟩) (hh : P q=.halt) :
    Executes (.atom ⟨s,k,P,p,e⟩) (framedTapes e v f) (framedTapes e w f) (n+1) := by
  let a : Atom 190 := ⟨s,k,P,p,e⟩
  have hi : (fun i => framedTapes e v f (a.ports i))=v := by
    funext i; exact port_frame_at e v f i
  have he := atom_executes_of_local a (framedTapes e v f) q w n
    (by rw [hi]; exact hr) hh
  dsimp only [a] at he
  simpa only [port_frame_override] using he

theorem plain_zero_work_frame (f : TapeFrame) (hf : WorkZero f)
    (k : ℕ) (hk : k≤22) :
    framedTapes (workPorts k hk) (fun _ => []) f=f := by
  have hi : (fun _ : Fin k => [])=(fun i => f (workPorts k hk i)) := by
    funext i
    rw [work_ports_eq]
    exact (hf ⟨i.val,by have hi := i.isLt; omega⟩).symm
  rw [hi,port_frame_restrict]

theorem work_frame_outside (f : TapeFrame) (k : ℕ) (hk : k≤22)
    (v : Fin k → List Bool) (r : Register) (hr : OutsideWork r) :
    framedTapes (workPorts k hk) v f r=f r := by
  apply port_frame_off
  rintro ⟨i,hi⟩
  rw [work_ports_eq] at hi
  exact outside_work_ne r hr ⟨i.val,by have hv := i.isLt; omega⟩ hi.symm

theorem work_frame_cleared (f : TapeFrame) (hf : WorkZero f)
    (k : ℕ) (hk : k≤22) (v : Fin k → List Bool) :
    cleared (framedTapes (workPorts k hk) v f) workRegisters=f := by
  funext r
  rw [cleared_apply]
  by_cases h : r∈workRegisters
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    rw [if_pos (work_register_mem ⟨i,List.mem_range.mp hi⟩)]
    exact (hf ⟨i,List.mem_range.mp hi⟩).symm
  · rw [if_neg h]
    apply port_frame_off
    rintro ⟨i,hi⟩
    rw [work_ports_eq] at hi
    exact h (hi ▸ work_register_mem ⟨i.val,by have hv := i.isLt; omega⟩)

theorem work_frame_length_le (f : TapeFrame) (hf : WorkZero f)
    (k : ℕ) (hk : k≤22) (v : Fin k → List Bool) (B : ℕ)
    (hv : ∀ i,(v i).length≤B) (r : Register) (hr : r∈workRegisters) :
    (framedTapes (workPorts k hk) v f r).length≤B := by
  by_cases h : ∃ i,workPorts k hk i=r
  · obtain ⟨i,rfl⟩ := h
    rw [port_frame_at]
    exact hv i
  · rw [port_frame_off _ _ _ r h]
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    rw [hf ⟨i,List.mem_range.mp hi⟩]
    exact Nat.zero_le _

def precisionValue (N : ℤ) (D : ℕ) : ℕ :=
  rationalPrecisionBits ((N : ℚ)/(D : ℚ))

def precisionMacroBound (N : ℤ) (D : ℕ) : ℕ :=
  let k := precisionValue N D
  5*(signedEncoding N).length+5*(signedEncoding (D : ℤ)).length+5*k.bits.length+
    binaryRawPrecisionBudget N.natAbs.bits D.bits+
    22*((signedEncoding N).length+D.bits.length+k.bits.length+k+3)+14

theorem nat_signed_encoding (n : ℕ) : signedEncoding (n : ℤ)=false::n.bits := by
  simp [rawScheduleSignedEncoding]

theorem precision_executes (f : TapeFrame) (src : PairPorts) (dst : Register)
    (N : ℤ) (D : ℕ) (hD : 0<D) (hc : WorkClean f)
    (hsn : SafeRegister src.num) (hsd : SafeRegister src.den) (hd : SafeRegister dst)
    (hn : f src.num=signedEncoding N) (hden : f src.den=signedEncoding (D : ℤ))
    (hempty : f dst=[]) :
    ∃ n ≤ precisionMacroBound N D,
      Executes (precision src dst) f (Function.update f dst (precisionValue N D).bits) n := by
  let ns := N.natAbs.bits
  let ds := D.bits
  let nn := decide (N<0)
  let k := precisionValue N D
  let e := workPorts 9 (by decide)
  let v := (binaryRawPrecisionInput nn ns ds).tapes
  let w := (binaryRawPrecisionOutput nn ns ds).tapes
  let f₁ := Function.update f (work 0) (signedEncoding N)
  let f₂ := Function.update f₁ (work 1) (signedEncoding (D : ℤ))
  let f₃ := workInput f (signedEncoding N) ds
  let g₀ := framedTapes e w f
  let g₁ := Function.update g₀ dst k.bits
  have hcount : rawPrecisionCount nn ns ds=k := by
    simp only [rawPrecisionCount,nn,ns,ds,raw_schedule_signed_value,
      binary_lsb_value_bits,k,precisionValue]
  have hv : v=Function.update
      (Function.update (fun _ : Fin 9 => []) 0 (signedEncoding N)) 1 ds := by
    funext i; fin_cases i <;> rfl
  have hload : framedTapes e v f=f₃ := by
    rw [hv,port_frame_update,port_frame_update,plain_zero_work_frame f hc.1]
    rfl
  have he₁ : Executes (copy src.num (work 0)) f f₁
      (5*(signedEncoding N).length+3) := by
    simpa only [hn] using copy_executes f src.num (work 0)
      (outside_work_ne src.num hsn.1 0) hsn.2 (by decide) (hc.1 0) hc.2
  have hden₁ : f₁ src.den=signedEncoding (D : ℤ) := by
    have hne : src.den≠work 0 := outside_work_ne src.den hsd.1 (0 : Fin 22)
    dsimp only [f₁]
    rw [Function.update_of_ne hne]
    exact hden
  have hw₁ : f₁ (work 1)=[] := by
    simp only [f₁,Function.update_of_ne (by decide : work 1≠work 0)]
    exact hc.1 1
  have hf₁ : f₁ (reg 188)=[] := by
    simp only [f₁,Function.update_of_ne (by decide : reg 188≠work 0),hc.2]
  have he₂ : Executes (copy src.den (work 1)) f₁ f₂
      (5*(signedEncoding (D : ℤ)).length+3) := by
    simpa only [hden₁] using copy_executes f₁ src.den (work 1)
      (outside_work_ne src.den hsd.1 1) hsd.2 (by decide) hw₁ hf₁
  have he₃ : Executes (dropHead (work 1)) f₂ f₃ 2 := by
    have he := drop_executes f₂ (work 1)
    simpa only [f₂,f₁,f₃,ds,workInput,Function.update_self,nat_signed_encoding,List.tail_cons,
      Function.update_idem] using he
  have hr := (binary_stack_raw_precision_execution.1 nn ns ds (by
    simpa only [ds,binary_lsb_value_bits] using hD)).1
  have hek : Executes (.atom ⟨93,9,binaryRawPrecisionProgram,0,e⟩) f₃ g₀
      (binaryRawPrecisionBudget ns ds+1) := by
    have he := framed_atom_executes binaryRawPrecisionProgram 0 92 e f v w
      (binaryRawPrecisionBudget ns ds) hr rfl
    simpa only [hload] using he
  have hg : g₀ (work 2)=k.bits := by
    change framedTapes e w f (e 2)=k.bits
    rw [port_frame_at]
    change (rawPrecisionCount nn ns ds).bits=k.bits
    rw [hcount]
  have hgd : g₀ dst=[] := by
    dsimp only [g₀,e]
    rw [work_frame_outside f 9 (by decide) w dst hd.1]
    exact hempty
  have hgfresh : g₀ (reg 188)=[] := by
    dsimp only [g₀,e]
    rw [work_frame_outside f 9 (by decide) w (reg 188) (by decide)]
    exact hc.2
  have he₅ : Executes (copy (work 2) dst) g₀ g₁ (5*k.bits.length+3) := by
    simpa only [hg] using copy_executes g₀ (work 2) dst
      (Ne.symm (outside_work_ne dst hd.1 2)) (by decide) hd.2 hgd hgfresh
  have hfinal : cleared g₁ workRegisters=Function.update f dst k.bits := by
    dsimp only [g₁]
    rw [cleared_update_outside _ _ _ _ (outside_not_work_mem dst hd.1),
      work_frame_cleared f hc.1]
  have he₆ : Executes clearWork g₁ (Function.update f dst k.bits)
      (clearingCost g₁ workRegisters) := by
    simpa only [hfinal] using clear_work_executes g₁
  let B := (signedEncoding N).length+ds.length+k.bits.length+k+1
  have hsnlen : ns.length+1=(signedEncoding N).length := rfl
  have hwlen : ∀ i : Fin 9,(w i).length≤B := by
    intro i
    fin_cases i <;>
      simp [w,binaryRawPrecisionOutput,hcount,rawPrecisionBoundTape,B]
    all_goals omega
  have hcost : clearingCost g₁ workRegisters≤22*(B+2)+1 := by
    have hh := clearing_cost_le g₁ workRegisters B (by
      intro r hr
      have ho : r≠dst := by
        intro he
        exact outside_not_work_mem dst hd.1 (he ▸ hr)
      rw [show g₁ r=g₀ r from Function.update_of_ne ho _ _]
      exact work_frame_length_le f hc.1 9 (by decide) w B hwlen r hr)
    simpa only [show workRegisters.length=22 from by decide] using hh
  have he := Executes.seq he₁ (Executes.seq he₂ (Executes.seq he₃
    (Executes.seq hek (Executes.seq he₅
      (Executes.seq he₆ (Executes.skip (Function.update f dst k.bits)))))))
  refine ⟨_,?_,he⟩
  dsimp only [precisionMacroBound]
  dsimp only [B,ds,k,ns] at hcost ⊢
  omega

theorem bisection_scale_bits (k : ℕ) : bisectionScaleTape k=(2^k).bits :=
  record_phase_scale_bits k

def bracketRecord (N D k : ℕ) : IntegerBisectionRecord :=
  integerDyadicBisection (N : ℤ) D k

def bracketOutputFrame (f : TapeFrame) (N D k : ℕ) : TapeFrame :=
  let z := bracketRecord N D k
  Function.update (Function.update (Function.update f (reg 144) z.low.toNat.bits)
    (reg 145) z.high.toNat.bits) (reg 146) (bisectionScaleTape k)

def bracketMacroBound (N D k : ℕ) : ℕ :=
  let z := bracketRecord N D k
  let lo := z.low.toNat.bits
  let hi := z.high.toNat.bits
  let sc := bisectionScaleTape k
  5*(signedEncoding (N : ℤ)).length+5*(signedEncoding (D : ℤ)).length+
    5*k.bits.length+5*lo.length+5*hi.length+5*sc.length+
    binaryBisectionBudget N.bits D.bits k.bits+
    22*(N.bits.length+D.bits.length+k.bits.length+lo.length+hi.length+sc.length+2)+25

theorem bracket_executes (f : TapeFrame) (N D k : ℕ) (hc : WorkClean f)
    (hn : f (fraction 28).num=signedEncoding (N : ℤ))
    (hd : f (fraction 28).den=signedEncoding (D : ℤ))
    (hk : f (reg 138)=k.bits)
    (hlow : f (reg 144)=[]) (hhigh : f (reg 145)=[]) (hscale : f (reg 146)=[]) :
    ∃ n ≤ bracketMacroBound N D k,
      Executes bracket f (bracketOutputFrame f N D k) n := by
  let z := bracketRecord N D k
  let lo := z.low.toNat.bits
  let hi := z.high.toNat.bits
  let sc := bisectionScaleTape k
  let e := workPorts 22 (by decide)
  let v := (binaryBisectionInput N.bits D.bits k.bits).tapes
  let w := (binaryBisectionOutput N.bits D.bits k.bits z.low.toNat z.high.toNat).tapes
  let f₁ := Function.update f (work 0) (signedEncoding (N : ℤ))
  let f₂ := Function.update f (work 0) N.bits
  let f₃ := Function.update f₂ (work 1) (signedEncoding (D : ℤ))
  let f₄ := Function.update f₂ (work 1) D.bits
  let f₅ := Function.update f₄ (work 2) k.bits
  let g₀ := framedTapes e w f
  let g₁ := Function.update g₀ (reg 144) lo
  let g₂ := Function.update g₁ (reg 145) hi
  let g₃ := Function.update g₂ (reg 146) sc
  have he₁ : Executes (copy (fraction 28).num (work 0)) f f₁
      (5*(signedEncoding (N : ℤ)).length+3) := by
    simpa only [hn] using copy_executes f (fraction 28).num (work 0)
      (by decide) (by decide) (by decide) (hc.1 0) hc.2
  have he₂ : Executes (dropHead (work 0)) f₁ f₂ 2 := by
    have he := drop_executes f₁ (work 0)
    simpa only [f₁,Function.update_self,nat_signed_encoding,List.tail_cons,
      Function.update_idem] using he
  have hd₂ : f₂ (fraction 28).den=signedEncoding (D : ℤ) := by
    simp only [f₂,Function.update_of_ne
      (by decide : (fraction 28).den≠work 0),hd]
  have hw₂1 : f₂ (work 1)=[] := by
    simp only [f₂,Function.update_of_ne (by decide : work 1≠work 0)]
    exact hc.1 1
  have hf₂ : f₂ (reg 188)=[] := by
    simp only [f₂,Function.update_of_ne (by decide : reg 188≠work 0),hc.2]
  have he₃ : Executes (copy (fraction 28).den (work 1)) f₂ f₃
      (5*(signedEncoding (D : ℤ)).length+3) := by
    simpa only [hd₂] using copy_executes f₂ (fraction 28).den (work 1)
      (by decide) (by decide) (by decide) hw₂1 hf₂
  have he₄ : Executes (dropHead (work 1)) f₃ f₄ 2 := by
    have he := drop_executes f₃ (work 1)
    simpa only [f₃,Function.update_self,nat_signed_encoding,List.tail_cons,
      Function.update_idem] using he
  have hk₄ : f₄ (reg 138)=k.bits := by
    simp only [f₄,f₂,Function.update_of_ne (by decide : reg 138≠work 1),
      Function.update_of_ne (by decide : reg 138≠work 0),hk]
  have hw₄2 : f₄ (work 2)=[] := by
    simp only [f₄,f₂,Function.update_of_ne (by decide : work 2≠work 1),
      Function.update_of_ne (by decide : work 2≠work 0)]
    exact hc.1 2
  have hf₄ : f₄ (reg 188)=[] := by
    simp only [f₄,f₂,Function.update_of_ne (by decide : reg 188≠work 1),
      Function.update_of_ne (by decide : reg 188≠work 0),hc.2]
  have he₅ : Executes (copy (reg 138) (work 2)) f₄ f₅ (5*k.bits.length+3) := by
    simpa only [hk₄] using copy_executes f₄ (reg 138) (work 2)
      (by decide) (by decide) (by decide) hw₄2 hf₄
  have hv : v=Function.update (Function.update
      (Function.update (fun _ : Fin 22 => []) 0 N.bits) 1 D.bits) 2 k.bits := by
    funext i; fin_cases i <;> rfl
  have hload : framedTapes e v f=f₅ := by
    rw [hv,port_frame_update,port_frame_update,port_frame_update,
      plain_zero_work_frame f hc.1]
    rfl
  have hr := (binary_stack_bisection_execution.1 N.bits D.bits k.bits).1
  have hrun : bitStackRun binaryBisectionProgram
      (binaryBisectionBudget N.bits D.bits k.bits) ⟨0,v⟩=⟨470,w⟩ := by
    simpa only [binary_lsb_value_bits,binaryBisectionInput,binaryBisectionOutput,
      v,w,z,bracketRecord] using hr
  have hek : Executes (.atom ⟨471,22,binaryBisectionProgram,0,e⟩) f₅ g₀
      (binaryBisectionBudget N.bits D.bits k.bits+1) := by
    have he := framed_atom_executes binaryBisectionProgram 0 470 e f v w
      (binaryBisectionBudget N.bits D.bits k.bits) hrun rfl
    simpa only [hload] using he
  have hglo : g₀ (work 6)=lo := by
    change framedTapes e w f (e 6)=lo
    rw [port_frame_at]
    rfl
  have hghi : g₀ (work 7)=hi := by
    change framedTapes e w f (e 7)=hi
    rw [port_frame_at]
    rfl
  have hgsc : g₀ (work 4)=sc := by
    change framedTapes e w f (e 4)=sc
    rw [port_frame_at]
    change bisectionScaleTape (binaryLSBValue k.bits)=sc
    rw [binary_lsb_value_bits]
  have hgoutside (r : Register) (ho : OutsideWork r) : g₀ r=f r :=
    work_frame_outside f 22 (by decide) w r ho
  have hgfresh : g₀ (reg 188)=[] := by
    rw [hgoutside _ (by decide)]; exact hc.2
  have he₇ : Executes (copy (work 6) (reg 144)) g₀ g₁ (5*lo.length+3) := by
    have hem : g₀ (reg 144)=[] := by rw [hgoutside _ (by decide)]; exact hlow
    simpa only [hglo] using copy_executes g₀ (work 6) (reg 144)
      (by decide) (by decide) (by decide) hem hgfresh
  have hg₁hi : g₁ (work 7)=hi := by
    simp only [g₁,Function.update_of_ne (by decide : work 7≠reg 144),hghi]
  have hg₁145 : g₁ (reg 145)=[] := by
    rw [show g₁ (reg 145)=g₀ (reg 145) from
      Function.update_of_ne (by decide : reg 145≠reg 144) _ _]
    rw [hgoutside _ (by decide)]; exact hhigh
  have hg₁188 : g₁ (reg 188)=[] := by
    simp only [g₁,Function.update_of_ne (by decide : reg 188≠reg 144),hgfresh]
  have he₈ : Executes (copy (work 7) (reg 145)) g₁ g₂ (5*hi.length+3) := by
    simpa only [hg₁hi] using copy_executes g₁ (work 7) (reg 145)
      (by decide) (by decide) (by decide) hg₁145 hg₁188
  have hg₂sc : g₂ (work 4)=sc := by
    simp only [g₂,g₁,Function.update_of_ne (by decide : work 4≠reg 145),
      Function.update_of_ne (by decide : work 4≠reg 144),hgsc]
  have hg₂146 : g₂ (reg 146)=[] := by
    simp only [g₂,g₁,Function.update_of_ne (by decide : reg 146≠reg 145),
      Function.update_of_ne (by decide : reg 146≠reg 144)]
    rw [hgoutside _ (by decide)]; exact hscale
  have hg₂188 : g₂ (reg 188)=[] := by
    simp only [g₂,Function.update_of_ne (by decide : reg 188≠reg 145),hg₁188]
  have he₉ : Executes (copy (work 4) (reg 146)) g₂ g₃ (5*sc.length+3) := by
    simpa only [hg₂sc] using copy_executes g₂ (work 4) (reg 146)
      (by decide) (by decide) (by decide) hg₂146 hg₂188
  have hfinal : cleared g₃ workRegisters=bracketOutputFrame f N D k := by
    dsimp only [g₃]
    rw [cleared_update_outside _ _ _ _ (outside_not_work_mem (reg 146) (by decide))]
    dsimp only [g₂]
    rw [cleared_update_outside _ _ _ _ (outside_not_work_mem (reg 145) (by decide))]
    dsimp only [g₁]
    rw [cleared_update_outside _ _ _ _
      (outside_not_work_mem (reg 144) (by decide)),work_frame_cleared f hc.1]
    rfl
  have he₁₀ : Executes clearWork g₃ (bracketOutputFrame f N D k)
      (clearingCost g₃ workRegisters) := by
    simpa only [hfinal] using clear_work_executes g₃
  let B := N.bits.length+D.bits.length+k.bits.length+lo.length+hi.length+sc.length
  have hwlen : ∀ i : Fin 22,(w i).length≤B := by
    intro i
    fin_cases i <;>
      simp [w,binaryBisectionOutput,binary_lsb_value_bits,B,lo,hi,sc]
    all_goals omega
  have hcost : clearingCost g₃ workRegisters≤22*(B+2)+1 := by
    have hh := clearing_cost_le g₃ workRegisters B (by
      intro r hr
      have h144 : r≠reg 144 := by
        intro hh; exact outside_not_work_mem (reg 144) (by decide) (hh ▸ hr)
      have h145 : r≠reg 145 := by
        intro hh; exact outside_not_work_mem (reg 145) (by decide) (hh ▸ hr)
      have h146 : r≠reg 146 := by
        intro hh; exact outside_not_work_mem (reg 146) (by decide) (hh ▸ hr)
      simp only [g₃,g₂,g₁,Function.update_of_ne h146,
        Function.update_of_ne h145,Function.update_of_ne h144]
      exact work_frame_length_le f hc.1 22 (by decide) w B hwlen r hr)
    simpa only [show workRegisters.length=22 from by decide] using hh
  have he := Executes.seq he₁ (Executes.seq he₂ (Executes.seq he₃
    (Executes.seq he₄ (Executes.seq he₅ (Executes.seq hek (Executes.seq he₇
      (Executes.seq he₈ (Executes.seq he₉
        (Executes.seq he₁₀ (Executes.skip (bracketOutputFrame f N D k)))))))))))
  refine ⟨_,?_,he⟩
  dsimp only [bracketMacroBound]
  dsimp only [B,lo,hi,sc,z] at hcost ⊢
  omega

theorem search_work_clean_update (f : TapeFrame) (r : Register) (xs : List Bool)
    (hf : WorkClean f) (hr : SafeRegister r) : WorkClean (Function.update f r xs) := by
  constructor
  · intro i
    rw [Function.update_of_ne (Ne.symm (outside_work_ne r hr.1 i))]
    exact hf.1 i
  · rw [Function.update_of_ne (Ne.symm hr.2)]
    exact hf.2

theorem signed_view_executes (f : TapeFrame) (src dst : Register)
    (hsd : src≠dst) (hs188 : src≠reg 188) (hd188 : dst≠reg 188)
    (hempty : f dst=[]) (hfresh : f (reg 188)=[]) :
    Executes (signedView src dst) f (Function.update f dst (false::f src))
      (5*(f src).length+6) := by
  let g := Function.update f dst (f src)
  have he₁ := copy_executes f src dst hsd hs188 hd188 hempty hfresh
  have he₂ := push_executes g dst false
  have hh : Function.update g dst (false::g dst)=
      Function.update f dst (false::f src) := by
    simp only [g,Function.update_self,Function.update_idem]
  rw [hh] at he₂
  have he := Executes.seq he₁ (Executes.seq he₂
    (Executes.skip (Function.update f dst (false::f src))))
  simpa only [signedView,seqs,List.foldr_cons,List.foldr_nil,Nat.add_assoc,
    Nat.reduceAdd] using he

def phasePrecisionOutput (f : TapeFrame) (s h : ℕ) : TapeFrame :=
  let a : ℤ := s
  let b : ℤ := h
  let f₁ := Function.update f (reg 180) (signedEncoding a)
  let f₂ := Function.update f₁ (reg 181) (signedEncoding b)
  let f₃ := Function.update f₂ (reg 147) (signedEncoding (a+a))
  let f₄ := Function.update f₃ (reg 148) (signedEncoding (a+a+2))
  let f₅ := Function.update f₄ (reg 149) (signedEncoding (a+a+2+b))
  Function.update (Function.update f₅ (reg 180) []) (reg 181) []

def phasePrecisionMacroBound (s h : ℕ) : ℕ :=
  let a : ℤ := s
  let b : ℤ := h
  5*s.bits.length+5*h.bits.length+(signedEncoding a).length+(signedEncoding b).length+
    signedMacroBound .add a a+signedMacroBound .add (a+a) 2+
    signedMacroBound .add (a+a+2) b+17

theorem phase_precision_executes (f : TapeFrame) (s h : ℕ) (hc : WorkClean f)
    (hs : f (reg 139)=s.bits) (hh : f (reg 140)=h.bits)
    (h₂ : f (reg 153)=signedEncoding 2)
    (h147 : f (reg 147)=[]) (h148 : f (reg 148)=[]) (h149 : f (reg 149)=[])
    (h180 : f (reg 180)=[]) (h181 : f (reg 181)=[]) :
    ∃ n ≤ phasePrecisionMacroBound s h,
      Executes phasePrecision f (phasePrecisionOutput f s h) n := by
  let a : ℤ := s
  let b : ℤ := h
  let f₁ := Function.update f (reg 180) (signedEncoding a)
  let f₂ := Function.update f₁ (reg 181) (signedEncoding b)
  let f₃ := Function.update f₂ (reg 147) (signedEncoding (a+a))
  let f₄ := Function.update f₃ (reg 148) (signedEncoding (a+a+2))
  let f₅ := Function.update f₄ (reg 149) (signedEncoding (a+a+2+b))
  let f₆ := Function.update f₅ (reg 180) []
  let f₇ := Function.update f₆ (reg 181) []
  have he₁ : Executes (signedView (reg 139) (reg 180)) f f₁
      (5*s.bits.length+6) := by
    simpa only [hs,←nat_signed_encoding] using
      signed_view_executes f (reg 139) (reg 180)
        (by decide) (by decide) (by decide) h180 hc.2
  have hc₁ : WorkClean f₁ := search_work_clean_update f (reg 180) _ hc (by decide)
  have hh₁ : f₁ (reg 140)=h.bits := by
    simp only [f₁,Function.update_of_ne (by decide : reg 140≠reg 180),hh]
  have h181₁ : f₁ (reg 181)=[] := by
    simp only [f₁,Function.update_of_ne (by decide : reg 181≠reg 180),h181]
  have he₂ : Executes (signedView (reg 140) (reg 181)) f₁ f₂
      (5*h.bits.length+6) := by
    simpa only [hh₁,←nat_signed_encoding] using
      signed_view_executes f₁ (reg 140) (reg 181)
        (by decide) (by decide) (by decide) h181₁ hc₁.2
  have hc₂ : WorkClean f₂ := search_work_clean_update f₁ (reg 181) _ hc₁ (by decide)
  have ha₂ : f₂ (reg 180)=signedEncoding a := by simp [f₂,f₁,reg]
  have h147₂ : f₂ (reg 147)=[] := by
    simp only [f₂,f₁,Function.update_of_ne (by decide : reg 147≠reg 181),
      Function.update_of_ne (by decide : reg 147≠reg 180),h147]
  obtain ⟨n₃,hn₃,he₃⟩ := signed_binary_executes f₂ .add
    (reg 180) (reg 180) (reg 147) a a hc₂
    (by decide) (by decide) (by decide) ha₂ ha₂ h147₂
  change Executes (signedBinary .add (reg 180) (reg 180) (reg 147)) f₂ f₃ n₃ at he₃
  have hc₃ : WorkClean f₃ := search_work_clean_update f₂ (reg 147) _ hc₂ (by decide)
  have ha₃ : f₃ (reg 147)=signedEncoding (a+a) := Function.update_self _ _ _
  have h₂₃ : f₃ (reg 153)=signedEncoding 2 := by
    simp only [f₃,f₂,f₁,Function.update_of_ne (by decide : reg 153≠reg 147),
      Function.update_of_ne (by decide : reg 153≠reg 181),
      Function.update_of_ne (by decide : reg 153≠reg 180),h₂]
  have h148₃ : f₃ (reg 148)=[] := by
    simp only [f₃,f₂,f₁,Function.update_of_ne (by decide : reg 148≠reg 147),
      Function.update_of_ne (by decide : reg 148≠reg 181),
      Function.update_of_ne (by decide : reg 148≠reg 180),h148]
  obtain ⟨n₄,hn₄,he₄⟩ := signed_binary_executes f₃ .add
    (reg 147) (reg 153) (reg 148) (a+a) 2 hc₃
    (by decide) (by decide) (by decide) ha₃ h₂₃ h148₃
  change Executes (signedBinary .add (reg 147) (reg 153) (reg 148)) f₃ f₄ n₄ at he₄
  have hc₄ : WorkClean f₄ := search_work_clean_update f₃ (reg 148) _ hc₃ (by decide)
  have ha₄ : f₄ (reg 148)=signedEncoding (a+a+2) := Function.update_self _ _ _
  have hb₄ : f₄ (reg 181)=signedEncoding b := by simp [f₄,f₃,f₂,reg]
  have h149₄ : f₄ (reg 149)=[] := by
    simp only [f₄,f₃,f₂,f₁,Function.update_of_ne (by decide : reg 149≠reg 148),
      Function.update_of_ne (by decide : reg 149≠reg 147),
      Function.update_of_ne (by decide : reg 149≠reg 181),
      Function.update_of_ne (by decide : reg 149≠reg 180),h149]
  obtain ⟨n₅,hn₅,he₅⟩ := signed_binary_executes f₄ .add
    (reg 148) (reg 181) (reg 149) (a+a+2) b hc₄
    (by decide) (by decide) (by decide) ha₄ hb₄ h149₄
  change Executes (signedBinary .add (reg 148) (reg 181) (reg 149)) f₄ f₅ n₅ at he₅
  have ha₅ : f₅ (reg 180)=signedEncoding a := by simp [f₅,f₄,f₃,f₂,f₁,reg]
  have he₆ : Executes (clear (reg 180)) f₅ f₆ ((signedEncoding a).length+2) := by
    simpa only [ha₅] using clear_executes f₅ (reg 180)
  have hb₆ : f₆ (reg 181)=signedEncoding b := by simp [f₆,f₅,f₄,f₃,f₂,reg]
  have he₇ : Executes (clear (reg 181)) f₆ f₇ ((signedEncoding b).length+2) := by
    simpa only [hb₆] using clear_executes f₆ (reg 181)
  have he := Executes.seq he₁ (Executes.seq he₂ (Executes.seq he₃
    (Executes.seq he₄ (Executes.seq he₅ (Executes.seq he₆
      (Executes.seq he₇ (Executes.skip f₇)))))))
  refine ⟨_,?_,he⟩
  dsimp only [phasePrecisionMacroBound]
  dsimp only [a,b] at hn₃ hn₄ hn₅ ⊢
  omega

def retryFuelOutput (f : TapeFrame) (j : ℕ) : TapeFrame :=
  let f₁ := Function.update f (reg 180) (signedEncoding (j : ℤ))
  let f₂ := Function.update f₁ (reg 150) (signedEncoding (8*(j : ℤ)))
  Function.update f₂ (reg 180) []

def retryFuelMacroBound (j : ℕ) : ℕ :=
  5*j.bits.length+(signedEncoding (j : ℤ)).length+signedMacroBound .mul 8 (j : ℤ)+9

theorem retry_fuel_executes (f : TapeFrame) (j : ℕ) (hc : WorkClean f)
    (hj : f (reg 143)=j.bits) (h₈ : f (reg 155)=signedEncoding 8)
    (h150 : f (reg 150)=[]) (h180 : f (reg 180)=[]) :
    ∃ n ≤ retryFuelMacroBound j,
      Executes retryFuel f (retryFuelOutput f j) n := by
  let f₁ := Function.update f (reg 180) (signedEncoding (j : ℤ))
  let f₂ := Function.update f₁ (reg 150) (signedEncoding (8*(j : ℤ)))
  let f₃ := Function.update f₂ (reg 180) []
  have he₁ : Executes (signedView (reg 143) (reg 180)) f f₁
      (5*j.bits.length+6) := by
    simpa only [hj,←nat_signed_encoding] using
      signed_view_executes f (reg 143) (reg 180)
        (by decide) (by decide) (by decide) h180 hc.2
  have hc₁ : WorkClean f₁ := search_work_clean_update f (reg 180) _ hc (by decide)
  have h₈₁ : f₁ (reg 155)=signedEncoding 8 := by
    simp only [f₁,Function.update_of_ne (by decide : reg 155≠reg 180),h₈]
  have hj₁ : f₁ (reg 180)=signedEncoding (j : ℤ) := Function.update_self _ _ _
  have h150₁ : f₁ (reg 150)=[] := by
    simp only [f₁,Function.update_of_ne (by decide : reg 150≠reg 180),h150]
  obtain ⟨n₂,hn₂,he₂⟩ := signed_binary_executes f₁ .mul
    (reg 155) (reg 180) (reg 150) 8 (j : ℤ) hc₁
    (by decide) (by decide) (by decide) h₈₁ hj₁ h150₁
  change Executes (signedBinary .mul (reg 155) (reg 180) (reg 150)) f₁ f₂ n₂ at he₂
  have hj₂ : f₂ (reg 180)=signedEncoding (j : ℤ) := by simp [f₂,f₁,reg]
  have he₃ : Executes (clear (reg 180)) f₂ f₃ ((signedEncoding (j : ℤ)).length+2) := by
    simpa only [hj₂] using clear_executes f₂ (reg 180)
  have he := Executes.seq he₁ (Executes.seq he₂
    (Executes.seq he₃ (Executes.skip f₃)))
  refine ⟨_,?_,he⟩
  dsimp only [retryFuelMacroBound]
  omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
