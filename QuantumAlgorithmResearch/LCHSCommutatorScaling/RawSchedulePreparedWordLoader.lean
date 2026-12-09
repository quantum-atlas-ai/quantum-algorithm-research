import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordSemantics
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
set_option backward.isDefEq.respectTransparency false
/-! Paid routing of all original schedule and structural source words into the
existing PREPARE/SELECT kernel, preserving the disjoint primary output. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord
open BitStackMacro BitStackComposition RawScheduleProducer
attribute [local irreducible] computedRawSchedule

theorem primary_frame_eq_data_output_frame (A Ω T E Z : BinaryRationalInput)
    (r : RawGeneratedSchedule) :
    primaryFrame A Ω T E Z r=dataOutputFrame A Ω T E Z r := rfl

theorem primary_frame_outside (A Ω T E Z : BinaryRationalInput)
    (r : RawGeneratedSchedule) (i : Register) (hi : 32 ≤ i.val) :
    primaryFrame A Ω T E Z r i=[] := by
  have h22 : ¬i.val<22 := by omega
  have h32 : ¬i.val<32 := by omega
  simp only [primaryFrame,outputTapes,Fin.val_castSucc,h22,h32,if_false]

/-- The intermediate frame is an output specification, not a runtime table. -/
def loadedFrame (A Ω T E Z : BinaryRationalInput) : Frame :=
  framedTapes backendPorts (referenceInput A Ω T E Z).tapes
    (primaryFrame A Ω T E Z (computedRawSchedule A Ω T E Z).value)

/-- The seventeen literal frame updates parallel the seventeen real macros. -/
def routedFrame (f : Frame) : Frame :=
  let f1 := Function.update f (reg 32) (f (reg 10))
  let f2 := Function.update f1 (reg 33) (f (reg 11))
  let f3 := Function.update f2 (reg 33) ((f (reg 11)).tail)
  let f4 := Function.update f3 (reg 34) (f (reg 18))
  let f5 := Function.update f4 (reg 34) ((f (reg 18)).tail)
  let f6 := Function.update f5 (reg 35) (f (reg 17))
  let f7 := Function.update f6 (reg 35) ((f (reg 17)).tail)
  let f8 := Function.update f7 (reg 68) (f (reg 22))
  let f9 := Function.update f8 (reg 69) (f (reg 23))
  let f10 := Function.update f9 (reg 69) (false::f (reg 23))
  let f11 := Function.update f10 (reg 70) (f (reg 24))
  let f12 := Function.update f11 (reg 71) (f (reg 25))
  let f13 := Function.update f12 (reg 71) (false::f (reg 25))
  let f14 := Function.update f13 (reg 72) (f (reg 8))
  let f15 := Function.update f14 (reg 73) (f (reg 9))
  let f16 := Function.update f15 (reg 75) (f (reg 19))
  let f17 := Function.update f16 (reg 75) ((f (reg 19)).tail)
  f17

private theorem loader_executes_fresh (f : Frame)
    (hfresh : ∀ i : Register, 32 ≤ i.val → f i=[]) :
    Executes loader f (routedFrame f) (loaderBudget f) := by
  let f1 := Function.update f (reg 32) (f (reg 10))
  have h1 : Executes (copy (reg 10) (reg 32)) f f1 (5*(f (reg 10)).length+3) := by
    exact copy_executes f (reg 10) (reg 32)
      (by decide) (by decide) (by decide)
      (hfresh _ (by decide))
      (hfresh _ (by decide))
  let f2 := Function.update f1 (reg 33) (f (reg 11))
  have h2 : Executes (copy (reg 11) (reg 33)) f1 f2 (5*(f (reg 11)).length+3) := by
    exact copy_executes f1 (reg 11) (reg 33)
      (by decide) (by decide) (by decide)
      (by change f (reg 33)=[]; exact hfresh _ (by decide))
      (by change f (reg 188)=[]; exact hfresh _ (by decide))
  let f3 := Function.update f2 (reg 33) ((f (reg 11)).tail)
  have h3 : Executes (dropHead (reg 33)) f2 f3 (2) := by
    exact drop_executes f2 (reg 33)
  let f4 := Function.update f3 (reg 34) (f (reg 18))
  have h4 : Executes (copy (reg 18) (reg 34)) f3 f4 (5*(f (reg 18)).length+3) := by
    exact copy_executes f3 (reg 18) (reg 34)
      (by decide) (by decide) (by decide)
      (by change f (reg 34)=[]; exact hfresh _ (by decide))
      (by change f (reg 188)=[]; exact hfresh _ (by decide))
  let f5 := Function.update f4 (reg 34) ((f (reg 18)).tail)
  have h5 : Executes (dropHead (reg 34)) f4 f5 (2) := by
    exact drop_executes f4 (reg 34)
  let f6 := Function.update f5 (reg 35) (f (reg 17))
  have h6 : Executes (copy (reg 17) (reg 35)) f5 f6 (5*(f (reg 17)).length+3) := by
    exact copy_executes f5 (reg 17) (reg 35)
      (by decide) (by decide) (by decide)
      (by change f (reg 35)=[]; exact hfresh _ (by decide))
      (by change f (reg 188)=[]; exact hfresh _ (by decide))
  let f7 := Function.update f6 (reg 35) ((f (reg 17)).tail)
  have h7 : Executes (dropHead (reg 35)) f6 f7 (2) := by
    exact drop_executes f6 (reg 35)
  let f8 := Function.update f7 (reg 68) (f (reg 22))
  have h8 : Executes (copy (reg 22) (reg 68)) f7 f8 (5*(f (reg 22)).length+3) := by
    exact copy_executes f7 (reg 22) (reg 68)
      (by decide) (by decide) (by decide)
      (by change f (reg 68)=[]; exact hfresh _ (by decide))
      (by change f (reg 188)=[]; exact hfresh _ (by decide))
  let f9 := Function.update f8 (reg 69) (f (reg 23))
  have h9 : Executes (copy (reg 23) (reg 69)) f8 f9 (5*(f (reg 23)).length+3) := by
    exact copy_executes f8 (reg 23) (reg 69)
      (by decide) (by decide) (by decide)
      (by change f (reg 69)=[]; exact hfresh _ (by decide))
      (by change f (reg 188)=[]; exact hfresh _ (by decide))
  let f10 := Function.update f9 (reg 69) (false::f (reg 23))
  have h10 : Executes (pushBit (reg 69) false) f9 f10 (2) := by
    exact push_executes f9 (reg 69) false
  let f11 := Function.update f10 (reg 70) (f (reg 24))
  have h11 : Executes (copy (reg 24) (reg 70)) f10 f11 (5*(f (reg 24)).length+3) := by
    exact copy_executes f10 (reg 24) (reg 70)
      (by decide) (by decide) (by decide)
      (by change f (reg 70)=[]; exact hfresh _ (by decide))
      (by change f (reg 188)=[]; exact hfresh _ (by decide))
  let f12 := Function.update f11 (reg 71) (f (reg 25))
  have h12 : Executes (copy (reg 25) (reg 71)) f11 f12 (5*(f (reg 25)).length+3) := by
    exact copy_executes f11 (reg 25) (reg 71)
      (by decide) (by decide) (by decide)
      (by change f (reg 71)=[]; exact hfresh _ (by decide))
      (by change f (reg 188)=[]; exact hfresh _ (by decide))
  let f13 := Function.update f12 (reg 71) (false::f (reg 25))
  have h13 : Executes (pushBit (reg 71) false) f12 f13 (2) := by
    exact push_executes f12 (reg 71) false
  let f14 := Function.update f13 (reg 72) (f (reg 8))
  have h14 : Executes (copy (reg 8) (reg 72)) f13 f14 (5*(f (reg 8)).length+3) := by
    exact copy_executes f13 (reg 8) (reg 72)
      (by decide) (by decide) (by decide)
      (by change f (reg 72)=[]; exact hfresh _ (by decide))
      (by change f (reg 188)=[]; exact hfresh _ (by decide))
  let f15 := Function.update f14 (reg 73) (f (reg 9))
  have h15 : Executes (copy (reg 9) (reg 73)) f14 f15 (5*(f (reg 9)).length+3) := by
    exact copy_executes f14 (reg 9) (reg 73)
      (by decide) (by decide) (by decide)
      (by change f (reg 73)=[]; exact hfresh _ (by decide))
      (by change f (reg 188)=[]; exact hfresh _ (by decide))
  let f16 := Function.update f15 (reg 75) (f (reg 19))
  have h16 : Executes (copy (reg 19) (reg 75)) f15 f16 (5*(f (reg 19)).length+3) := by
    exact copy_executes f15 (reg 19) (reg 75)
      (by decide) (by decide) (by decide)
      (by change f (reg 75)=[]; exact hfresh _ (by decide))
      (by change f (reg 188)=[]; exact hfresh _ (by decide))
  let f17 := Function.update f16 (reg 75) ((f (reg 19)).tail)
  have h17 : Executes (dropHead (reg 75)) f16 f17 (2) := by
    exact drop_executes f16 (reg 75)
  have he := Executes.seq h1 (Executes.seq h2 (Executes.seq h3 (Executes.seq h4 (Executes.seq h5 (Executes.seq h6 (Executes.seq h7 (Executes.seq h8 (Executes.seq h9 (Executes.seq h10 (Executes.seq h11 (Executes.seq h12 (Executes.seq h13 (Executes.seq h14 (Executes.seq h15 (Executes.seq h16 (Executes.seq h17 (Executes.skip f17)))))))))))))))))
  change Executes loader f (routedFrame f) _ at he
  convert he using 1
  simp only [loaderBudget,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

private theorem posnum_signed (p : PosNum) :
    false::posNumLSBBits p=rawScheduleSignedEncoding (p : ℤ) := by
  have hp : 0<(p : ℤ) := PosNum.cast_pos p
  have hn : (p : ℤ).natAbs=(p : ℕ) := by
    rw [←PosNum.to_nat_to_int p]
    rfl
  rw [raw_schedule_posnum_encoding]
  simp only [rawScheduleSignedEncoding,
    show ¬(p : ℤ)<0 from not_lt_of_ge hp.le,decide_false,hn]

private def inputAtSchedule (A Ω : BinaryRationalInput) (r : RawGeneratedSchedule) :
    BitStackConfig 7489 96 :=
  let v := rawScheduleCoefficientFields A Ω r
  binaryPreparedWordInput (decide (r.phaseArgument.num<0))
    r.phaseArgument.num.natAbs.bits r.phaseArgument.den.natAbs.bits
    r.phasePrecision.bits r.phaseScale.bits r.prepareBits.bits
    (fun i => decide (v i<0)) (fun i => (v i).natAbs.bits)

private theorem routed_frame_off (f : Frame) (j : Register)
    (hj : j.val<32 ∨ 128 ≤ j.val) : routedFrame f j=f j := by
  have hn (n : ℕ) (hl : 32 ≤ n) (hu : n<128) : j≠reg n := by
    intro h
    have hv := congrArg Fin.val h
    rw [register_val n (by omega)] at hv
    omega
  simp only [routedFrame,
    Function.update_of_ne (hn 32 (by decide) (by decide)),
    Function.update_of_ne (hn 33 (by decide) (by decide)),
    Function.update_of_ne (hn 34 (by decide) (by decide)),
    Function.update_of_ne (hn 35 (by decide) (by decide)),
    Function.update_of_ne (hn 68 (by decide) (by decide)),
    Function.update_of_ne (hn 69 (by decide) (by decide)),
    Function.update_of_ne (hn 70 (by decide) (by decide)),
    Function.update_of_ne (hn 71 (by decide) (by decide)),
    Function.update_of_ne (hn 72 (by decide) (by decide)),
    Function.update_of_ne (hn 73 (by decide) (by decide)),
    Function.update_of_ne (hn 75 (by decide) (by decide))]

private theorem routing_frame_at (A Ω T E Z : BinaryRationalInput)
    (r : RawGeneratedSchedule) (i : Fin 96) :
    routedFrame (primaryFrame A Ω T E Z r) (backendPorts i)=
      (inputAtSchedule A Ω r).tapes i := by
  fin_cases i <;> first
    | rfl
    | exact raw_schedule_znum_encoding A.numerator
    | exact posnum_signed A.denominator
    | exact raw_schedule_znum_encoding Ω.numerator
    | exact posnum_signed Ω.denominator

private theorem routing_frame_input (A Ω T E Z : BinaryRationalInput)
    (r : RawGeneratedSchedule) :
    routedFrame (primaryFrame A Ω T E Z r)=
      framedTapes backendPorts (inputAtSchedule A Ω r).tapes
        (primaryFrame A Ω T E Z r) := by
  funext j
  by_cases hlo : 32 ≤ j.val
  · by_cases hhi : j.val<128
    · let i : Fin 96 := ⟨j.val-32,by omega⟩
      have he : backendPorts i=j := by
        apply Fin.ext
        change 32+(j.val-32)=j.val
        omega
      rw [←he,port_frame_at]
      exact routing_frame_at A Ω T E Z r i
    · have hj : 128 ≤ j.val := by omega
      rw [routed_frame_off _ _ (Or.inr hj)]
      symm
      apply port_frame_off
      rintro ⟨i,hi⟩
      have hv := congrArg Fin.val hi
      change 32+i.val=j.val at hv
      have hil := i.isLt
      omega
  · have hj : j.val<32 := by omega
    rw [routed_frame_off _ _ (Or.inl hj)]
    symm
    apply port_frame_off
    rintro ⟨i,hi⟩
    have hv := congrArg Fin.val hi
    change 32+i.val=j.val at hv
    omega

private theorem executes_output_eq {c : Command} {f g h : Frame} {n : ℕ}
    (he : Executes c f g n) (hh : g=h) : Executes c f h n := by
  cases hh
  exact he

theorem loader_executes (A Ω T E Z : BinaryRationalInput) :
    Executes loader
      (primaryFrame A Ω T E Z (computedRawSchedule A Ω T E Z).value)
      (loadedFrame A Ω T E Z)
      (loaderBudget (primaryFrame A Ω T E Z (computedRawSchedule A Ω T E Z).value)) := by
  have he := loader_executes_fresh
    (primaryFrame A Ω T E Z (computedRawSchedule A Ω T E Z).value)
    (primary_frame_outside A Ω T E Z _)
  apply executes_output_eq he
  exact routing_frame_input A Ω T E Z _

theorem kernel_executes (A Ω T E Z : BinaryRationalInput) :
    Executes kernel (loadedFrame A Ω T E Z) (finalFrame A Ω T E Z)
      (backendBudget A Ω T E Z+1) := by
  have hin : (⟨0,fun i => loadedFrame A Ω T E Z (backendPorts i)⟩ :
      BitStackConfig 7489 96)=referenceInput A Ω T E Z := by
    apply congrArg (BitStackConfig.mk (0 : Fin 7489))
    funext i
    exact port_frame_at backendPorts _ _ i
  have hr : bitStackRun binaryPreparedWordProgram (backendBudget A Ω T E Z)
      ⟨0,fun i => loadedFrame A Ω T E Z (backendPorts i)⟩=
      referenceOutput A Ω T E Z := by
    rw [hin]
    exact reference_execution A Ω T E Z
  have he := global_atom_executes binaryPreparedWordProgram 0 7488 backendPorts
    (loadedFrame A Ω T E Z) (referenceOutput A Ω T E Z).tapes
    (backendBudget A Ω T E Z) hr (reference_halt A Ω T E Z)
  apply executes_output_eq he
  funext j
  by_cases hj : ∃ i,backendPorts i=j
  · obtain ⟨i,rfl⟩ := hj
    exact (port_frame_at backendPorts _ _ i).trans
      (port_frame_at backendPorts _ _ i).symm
  · rw [port_frame_off backendPorts _ _ j hj]
    change framedTapes backendPorts (referenceInput A Ω T E Z).tapes
      (primaryFrame A Ω T E Z (computedRawSchedule A Ω T E Z).value) j=
      framedTapes backendPorts (referenceOutput A Ω T E Z).tapes
        (primaryFrame A Ω T E Z (computedRawSchedule A Ω T E Z).value) j
    rw [port_frame_off backendPorts _ _ j hj,port_frame_off backendPorts _ _ j hj]

theorem backend_view_final (A Ω T E Z : BinaryRationalInput) :
    backendView (final A Ω T E Z)=referenceOutput A Ω T E Z := by
  apply congrArg (BitStackConfig.mk (7488 : Fin 7489))
  funext i
  simp only [final,Fin.snoc_castSucc]
  exact port_frame_at backendPorts _ _ i

theorem final_retained (A Ω T E Z : BinaryRationalInput) (i : Fin 32) :
    (final A Ω T E Z).tapes (retainedPort i)=
      outputTapes A Ω T E Z (computedRawSchedule A Ω T E Z).value (retainedPort i) := by
  have hi : i.val<190 := by have h := i.isLt; omega
  let j : Register := ⟨i.val,hi⟩
  have hport : retainedPort i=j.castSucc := by apply Fin.ext; rfl
  rw [hport]
  simp only [final,Fin.snoc_castSucc]
  unfold finalFrame
  rw [port_frame_off backendPorts _ _ j]
  · rfl
  · rintro ⟨a,ha⟩
    have hv := congrArg Fin.val ha
    change 32+a.val=i.val at hv
    have hil := i.isLt
    omega

theorem final_outside (A Ω T E Z : BinaryRationalInput) (i : Fin 191)
    (hi : 128 ≤ i.val) : (final A Ω T E Z).tapes i=[] := by
  revert hi
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro _
    rfl
  · intro hj
    change 128 ≤ j.val at hj
    simp only [final,Fin.snoc_castSucc]
    unfold finalFrame
    rw [port_frame_off backendPorts _ _ j]
    · exact primary_frame_outside A Ω T E Z _ j (by omega)
    · rintro ⟨a,ha⟩
      have hv := congrArg Fin.val ha
      change 32+a.val=j.val at hv
      have hal := a.isLt
      omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWord
