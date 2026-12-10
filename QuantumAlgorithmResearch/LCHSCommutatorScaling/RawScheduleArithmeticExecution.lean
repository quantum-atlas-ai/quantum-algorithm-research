import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMacroExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleRepresentation
set_option backward.isDefEq.respectTransparency false
/-! Actual signed arithmetic in persistent raw-schedule registers. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro BitStackComposition

def WorkZero (f : TapeFrame) : Prop :=
  ∀ i : Fin 22,f (work i.val)=[]

def WorkClean (f : TapeFrame) : Prop := WorkZero f ∧ f (reg 188)=[]

def OutsideWork (r : Register) : Prop := r.val<158 ∨ 180≤r.val
def SafeRegister (r : Register) : Prop := OutsideWork r ∧ r≠reg 188

instance (r : Register) : Decidable (OutsideWork r) := by
  unfold OutsideWork
  infer_instance

instance (r : Register) : Decidable (SafeRegister r) := by
  unfold SafeRegister
  infer_instance

def workInput (f : TapeFrame) (xs ys : List Bool) : TapeFrame :=
  Function.update (Function.update f (work 0) xs) (work 1) ys

theorem work_value (i : Fin 22) : (work i.val).val=158+i.val := by
  change (158+i.val)%190=158+i.val
  exact Nat.mod_eq_of_lt (by have hi := i.isLt; omega)

theorem work_ports_eq (k : ℕ) (hk : k≤22) (i : Fin k) :
    workPorts k hk i=work i.val := by
  apply Fin.ext
  change 158+i.val=(158+i.val)%190
  symm
  exact Nat.mod_eq_of_lt (by have hi := i.isLt; omega)

theorem work_ne {i j : ℕ} (hi : i<22) (hj : j<22) (hij : i≠j) :
    work i≠work j := by
  intro h
  have hv := congrArg Fin.val h
  have hvi := work_value ⟨i,hi⟩
  have hvj := work_value ⟨j,hj⟩
  change (work i).val=158+i at hvi
  change (work j).val=158+j at hvj
  omega

theorem outside_work_ne (r : Register) (hr : OutsideWork r) (i : Fin 22) :
    r≠work i.val := by
  intro h
  have hv := congrArg Fin.val h
  rw [work_value] at hv
  have hi := i.isLt
  rcases hr with hr | hr <;> omega

theorem work_input_at (f : TapeFrame) (hf : WorkZero f)
    (xs ys : List Bool) (i : Fin 22) :
    workInput f xs ys (work i.val)=
      if i.val=0 then xs else if i.val=1 then ys else [] := by
  by_cases h0 : i.val=0
  · have he : i=0 := Fin.ext h0
    subst i
    simp [workInput,work,reg]
  · by_cases h1 : i.val=1
    · have he : i=1 := Fin.ext h1
      subst i
      simp [workInput,work,reg]
    · have hn0 := work_ne i.isLt (by decide : 0<22) h0
      have hn1 := work_ne i.isLt (by decide : 1<22) h1
      simpa only [workInput,Function.update_of_ne hn1,Function.update_of_ne hn0,
        if_neg h0,if_neg h1] using hf i

theorem zero_work_frame (f : TapeFrame) (hf : WorkZero f)
    (xs ys : List Bool) (k : ℕ) (hk : k≤22) (h2 : 2≤k) :
    framedTapes (workPorts k hk) (fun _ => []) (workInput f xs ys)=f := by
  let e := workPorts k hk
  funext r
  by_cases h : ∃ i,e i=r
  · obtain ⟨i,rfl⟩ := h
    rw [port_frame_at]
    change []=f (workPorts k hk i)
    rw [work_ports_eq]
    exact (hf ⟨i.val,by have hi := i.isLt; omega⟩).symm
  · rw [port_frame_off e _ _ r h]
    have h0 : r≠work 0 := by
      intro he
      apply h
      exact ⟨⟨0,by omega⟩,by simpa only [e,work_ports_eq] using he.symm⟩
    have h1 : r≠work 1 := by
      intro he
      apply h
      exact ⟨⟨1,by omega⟩,by simpa only [e,work_ports_eq] using he.symm⟩
    simp only [workInput,Function.update_of_ne h1,Function.update_of_ne h0]

theorem work_kernel_executes (f : TapeFrame) (hf : WorkZero f)
    (xs ys result : List Bool) (s k : ℕ) (hk : k≤22) (h2 : 2≤k)
    (P : Fin s → BitStackInstruction s k) (p q : Fin s) (out : Fin k) (n : ℕ)
    (hr : bitStackRun P n
      ⟨p,fun i => if i.val=0 then xs else if i.val=1 then ys else []⟩=
      ⟨q,Function.update (fun _ => []) out result⟩)
    (hh : P q=.halt) :
    Executes (.atom ⟨s,k,P,p,workPorts k hk⟩) (workInput f xs ys)
      (Function.update f (workPorts k hk out) result) (n+1) := by
  let a : Atom 190 := ⟨s,k,P,p,workPorts k hk⟩
  have hi : (fun i => workInput f xs ys (a.ports i))=
      (fun i : Fin k => if i.val=0 then xs else if i.val=1 then ys else []) := by
    change (fun i : Fin k => workInput f xs ys (workPorts k hk i))=_
    funext i
    rw [work_ports_eq]
    exact work_input_at f hf xs ys ⟨i.val,lt_of_lt_of_le i.isLt hk⟩
  have he := atom_executes_of_local a (workInput f xs ys) q
    (Function.update (fun _ => []) out result) n (by rw [hi]; exact hr) hh
  rw [port_frame_update] at he
  have hz := zero_work_frame f hf xs ys k hk h2
  change framedTapes a.ports (fun _ => []) (workInput f xs ys)=f at hz
  rw [hz] at he
  exact he

def signedOpValue (op : SignedOp) (x y : ℤ) : ℤ :=
  match op with
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .le => if x≤y then 1 else 0

def signedOpBits (op : SignedOp) (x y : ℤ) : List Bool :=
  match op with
  | .le => [decide (x≤y)]
  | _ => signedEncoding (signedOpValue op x y)

def signedKernelBudget (op : SignedOp) (xs ys : List Bool) : ℕ :=
  match op with
  | .add | .sub => binarySignedArithmeticBudget xs ys
  | .mul => binarySignedMulBudget xs ys
  | .le => 2*max xs.length ys.length+5

theorem signed_kernel_executes (f : TapeFrame) (hf : WorkZero f)
    (op : SignedOp) (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    Executes (.atom (signedKernel op)) (workInput f (nx::xs) (ny::ys))
      (Function.update f (signedResult op) (signedOpBits op x y))
      (signedKernelBudget op xs ys+1) := by
  dsimp only
  cases op with
  | add =>
    have hr := (binary_stack_signed_arithmetic_execution false nx ny xs ys).1
    have hi : (fun i : Fin 8 =>
        if i.val=0 then nx::xs else if i.val=1 then ny::ys else [])=
        (binarySignedArithmeticInput false nx ny xs ys).tapes := by
      funext i; fin_cases i <;> rfl
    have ho : (binarySignedArithmeticOutput
        (binarySignedValue nx xs+binarySignedValue ny ys)).tapes=
        Function.update (fun _ : Fin 8 => []) 5
          (signedEncoding (binarySignedValue nx xs+binarySignedValue ny ys)) := by
      funext i; fin_cases i <;> rfl
    have he := work_kernel_executes f hf (nx::xs) (ny::ys)
      (signedEncoding (binarySignedValue nx xs+binarySignedValue ny ys)) 106 8
      (by decide) (by decide) binarySignedArithmeticProgram 0 18 5
      (binarySignedArithmeticBudget xs ys) (by rw [hi,←ho]; exact hr) rfl
    exact he
  | sub =>
    have hr := (binary_stack_signed_arithmetic_execution true nx ny xs ys).1
    have hi : (fun i : Fin 8 =>
        if i.val=0 then nx::xs else if i.val=1 then ny::ys else [])=
        (binarySignedArithmeticInput true nx ny xs ys).tapes := by
      funext i; fin_cases i <;> rfl
    have ho : (binarySignedArithmeticOutput
        (binarySignedValue nx xs-binarySignedValue ny ys)).tapes=
        Function.update (fun _ : Fin 8 => []) 5
          (signedEncoding (binarySignedValue nx xs-binarySignedValue ny ys)) := by
      funext i; fin_cases i <;> rfl
    have he := work_kernel_executes f hf (nx::xs) (ny::ys)
      (signedEncoding (binarySignedValue nx xs-binarySignedValue ny ys)) 106 8
      (by decide) (by decide) binarySignedArithmeticProgram 1 18 5
      (binarySignedArithmeticBudget xs ys) (by rw [hi,←ho]; exact hr) rfl
    exact he
  | mul =>
    have hr := (binary_stack_signed_multiplication_execution.1 nx ny xs ys).1
    have hi : (fun i : Fin 9 =>
        if i.val=0 then nx::xs else if i.val=1 then ny::ys else [])=
        (binarySignedMulInput nx ny xs ys).tapes := by
      funext i; fin_cases i <;> rfl
    have ho : (binarySignedMulOutput
        (binarySignedValue nx xs*binarySignedValue ny ys)).tapes=
        Function.update (fun _ : Fin 9 => []) 3
          (signedEncoding (binarySignedValue nx xs*binarySignedValue ny ys)) := by
      funext i; fin_cases i <;> rfl
    have he := work_kernel_executes f hf (nx::xs) (ny::ys)
      (signedEncoding (binarySignedValue nx xs*binarySignedValue ny ys)) 189 9
      (by decide) (by decide) binarySignedMulProgram 0 10 3
      (binarySignedMulBudget xs ys) (by rw [hi,←ho]; exact hr) rfl
    exact he
  | le =>
    have hr := (binary_stack_comparison_execution.2 nx ny xs ys).1
    have hi : (fun i : Fin 3 =>
        if i.val=0 then nx::xs else if i.val=1 then ny::ys else [])=
        (binarySignedLeInput nx ny xs ys).tapes := by
      funext i; fin_cases i <;> rfl
    have ho : (binarySignedLeOutput nx ny xs ys).tapes=
        Function.update (fun _ : Fin 3 => []) 2
          [decide (binarySignedValue nx xs≤binarySignedValue ny ys)] := by
      funext i; fin_cases i <;> rfl
    have he := work_kernel_executes f hf (nx::xs) (ny::ys)
      [decide (binarySignedValue nx xs≤binarySignedValue ny ys)] 36 3
      (by decide) (by decide) binarySignedLeProgram 27 26 2
      (2*max xs.length ys.length+5) (by rw [hi,←ho]; exact hr) rfl
    exact he

theorem work_register_mem (i : Fin 22) : work i.val∈workRegisters :=
  List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩

theorem outside_not_work_mem (r : Register) (hr : OutsideWork r) :
    r∉workRegisters := by
  intro h
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  exact outside_work_ne r hr ⟨i,List.mem_range.mp hi⟩ he.symm

theorem cleared_update_outside (f : TapeFrame) (rs : List Register)
    (r : Register) (xs : List Bool) (hr : r∉rs) :
    cleared (Function.update f r xs) rs=Function.update (cleared f rs) r xs := by
  funext j
  rw [cleared_apply]
  by_cases hj : j=r
  · subst j; simp [hr]
  · simp only [Function.update_of_ne hj,cleared_apply]

theorem cleared_update_inside (f : TapeFrame) (rs : List Register)
    (r : Register) (xs : List Bool) (hr : r∈rs) :
    cleared (Function.update f r xs) rs=cleared f rs := by
  funext j
  rw [cleared_apply,cleared_apply]
  by_cases hj : j∈rs
  · simp [hj]
  · have hne : j≠r := by intro hh; subst j; exact hj hr
    simp [hj,Function.update_of_ne hne]

theorem cleared_work_zero (f : TapeFrame) (hf : WorkZero f) :
    cleared f workRegisters=f := by
  funext j
  rw [cleared_apply]
  by_cases hj : j∈workRegisters
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    simp only [if_pos (work_register_mem ⟨i,List.mem_range.mp hi⟩)]
    exact (hf ⟨i,List.mem_range.mp hi⟩).symm
  · simp only [if_neg hj]

theorem clearing_cost_le (f : TapeFrame) (rs : List Register) (B : ℕ)
    (hf : ∀ r∈rs,(f r).length≤B) :
    clearingCost f rs≤rs.length*(B+2)+1 := by
  induction rs generalizing f with
  | nil => simp [clearingCost]
  | cons r rs ih =>
    have hr := hf r (by simp)
    have ht : ∀ j∈rs,((Function.update f r []) j).length≤B := by
      intro j hj
      by_cases he : j=r
      · subst j; simp
      · rw [Function.update_of_ne he]
        exact hf j (List.mem_cons_of_mem r hj)
    have hh := ih (Function.update f r []) ht
    simp only [clearingCost,List.length_cons]
    nlinarith

def signedMacroBound (op : SignedOp) (x y : ℤ) : ℕ :=
  5*(signedEncoding x).length+5*(signedEncoding y).length+
  27*(signedOpBits op x y).length+
  signedKernelBudget op x.natAbs.bits y.natAbs.bits+56

theorem signed_result_mem (op : SignedOp) : signedResult op∈workRegisters := by
  cases op <;> decide

theorem signed_result_ne_outside (op : SignedOp) (r : Register) (hr : OutsideWork r) :
    signedResult op≠r := by
  cases op with
  | add => exact Ne.symm (outside_work_ne r hr (5 : Fin 22))
  | sub => exact Ne.symm (outside_work_ne r hr (5 : Fin 22))
  | mul => exact Ne.symm (outside_work_ne r hr (3 : Fin 22))
  | le => exact Ne.symm (outside_work_ne r hr (2 : Fin 22))

theorem signed_binary_executes (f : TapeFrame) (op : SignedOp)
    (src₁ src₂ dst : Register) (x y : ℤ)
    (hclean : WorkClean f)
    (hs₁ : SafeRegister src₁) (hs₂ : SafeRegister src₂) (hd : SafeRegister dst)
    (hx : f src₁=signedEncoding x) (hy : f src₂=signedEncoding y)
    (hempty : f dst=[]) :
    ∃ n ≤ signedMacroBound op x y,
      Executes (signedBinary op src₁ src₂ dst) f
        (Function.update f dst (signedOpBits op x y)) n := by
  let res := signedOpBits op x y
  let f₁ := Function.update f (work 0) (signedEncoding x)
  let f₂ := workInput f (signedEncoding x) (signedEncoding y)
  let g₀ := Function.update f (signedResult op) res
  let g₁ := Function.update g₀ dst res
  have hs₁0 : src₁≠work 0 := outside_work_ne src₁ hs₁.1 (0 : Fin 22)
  have hs₂0 : src₂≠work 0 := outside_work_ne src₂ hs₂.1 (0 : Fin 22)
  have hs₂1 : src₂≠work 1 := outside_work_ne src₂ hs₂.1 (1 : Fin 22)
  have he₁ : Executes (copy src₁ (work 0)) f f₁
      (5*(signedEncoding x).length+3) := by
    simpa only [hx] using copy_executes f src₁ (work 0) hs₁0 hs₁.2
      (by decide) (hclean.1 0) hclean.2
  have hy₁ : f₁ src₂=signedEncoding y := by
    dsimp only [f₁]
    rw [Function.update_of_ne hs₂0]
    exact hy
  have hw₁ : f₁ (work 1)=[] := by
    rw [show f₁ (work 1)=f (work 1) from
      Function.update_of_ne (by decide : work 1≠work 0) _ _]
    exact hclean.1 1
  have hf₁ : f₁ (reg 188)=[] := by
    simp only [f₁,Function.update_of_ne (by decide : reg 188≠work 0),hclean.2]
  have he₂ : Executes (copy src₂ (work 1)) f₁ f₂
      (5*(signedEncoding y).length+3) := by
    simpa only [hy₁,f₂,workInput] using copy_executes f₁ src₂ (work 1)
      hs₂1 hs₂.2 (by decide) hw₁ hf₁
  have hek : Executes (.atom (signedKernel op)) f₂ g₀
      (signedKernelBudget op x.natAbs.bits y.natAbs.bits+1) := by
    have he := signed_kernel_executes f hclean.1 op (decide (x<0)) (decide (y<0))
      x.natAbs.bits y.natAbs.bits
    simpa only [f₂,g₀,res,signedEncoding,rawScheduleSignedEncoding,
      raw_schedule_signed_value] using he
  have hrd := signed_result_ne_outside op dst hd.1
  have hr188 := signed_result_ne_outside op (reg 188) (by decide)
  have hgd : g₀ dst=[] := by
    simp only [g₀,Function.update_of_ne (Ne.symm hrd),hempty]
  have hg188 : g₀ (reg 188)=[] := by
    simp only [g₀,Function.update_of_ne (Ne.symm hr188),hclean.2]
  have he₄ : Executes (copy (signedResult op) dst) g₀ g₁
      (5*res.length+3) := by
    simpa only [g₀,Function.update_self] using copy_executes g₀ (signedResult op) dst
      hrd hr188 hd.2 hgd hg188
  have hfinal : cleared g₁ workRegisters=Function.update f dst res := by
    dsimp only [g₁]
    rw [cleared_update_outside _ _ _ _ (outside_not_work_mem dst hd.1)]
    dsimp only [g₀]
    rw [cleared_update_inside _ _ _ _ (signed_result_mem op),
      cleared_work_zero f hclean.1]
  have he₅ : Executes clearWork g₁ (Function.update f dst res)
      (clearingCost g₁ workRegisters) := by
    simpa only [hfinal] using clear_work_executes g₁
  have hcost : clearingCost g₁ workRegisters≤22*(res.length+2)+1 := by
    have hh := clearing_cost_le g₁ workRegisters res.length (by
      intro r hr
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
      have hiv : i<22 := List.mem_range.mp hi
      have hwd : work i≠dst := Ne.symm (outside_work_ne dst hd.1 ⟨i,hiv⟩)
      simp only [g₁,Function.update_of_ne hwd,g₀]
      by_cases he : work i=signedResult op
      · rw [he,Function.update_self]
      · simp only [Function.update_of_ne he,hclean.1 ⟨i,hiv⟩,List.length_nil]
        exact Nat.zero_le _)
    have hlen : workRegisters.length=22 := by decide
    simpa only [hlen] using hh
  have he := Executes.seq he₁ (Executes.seq he₂ (Executes.seq hek
    (Executes.seq he₄ (Executes.seq he₅ (Executes.skip (Function.update f dst res))))))
  refine ⟨_,?_,he⟩
  dsimp only [signedMacroBound]
  dsimp only [res] at hcost ⊢
  omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
