import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerLayout
set_option backward.isDefEq.respectTransparency false
/-! The actual 22-field copy-out and its persistent-register frame. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro

def copy22Frame (f : TapeFrame) : TapeFrame :=
  let f1 := copyPairFrame f (reg 88) (reg 89) (reg 0) (reg 1) false
  let f2 := copyPairFrame f1 (reg 66) (reg 67) (reg 2) (reg 3) false
  let f3 := copyPairFrame f2 (reg 70) (reg 71) (reg 4) (reg 5) false
  let f4 := copyPairFrame f3 (reg 82) (reg 83) (reg 6) (reg 7) false
  let f5 := copyPairFrame f4 (reg 100) (reg 101) (reg 8) (reg 9) false
  let f6 := copyPairFrame f5 (reg 102) (reg 103) (reg 10) (reg 11) false
  let f7 := copyPairFrame f6 (reg 124) (reg 125) (reg 12) (reg 13) false
  let f8 := copyPairFrame f7 (reg 130) (reg 131) (reg 14) (reg 15) false
  let f9 := Function.update f8 (reg 16) (false :: f8 (reg 138))
  let f10 := Function.update f9 (reg 17) (false :: f9 (reg 139))
  let f11 := Function.update f10 (reg 18) (f10 (reg 149))
  let f12 := Function.update f11 (reg 19) (false :: f11 (reg 141))
  let f13 := Function.update f12 (reg 20) (false :: f12 (reg 142))
  let f14 := Function.update f13 (reg 21) (f13 (reg 150))
  f14

def copy22Cost (f : TapeFrame) : ℕ :=
  5*((f (reg 88)).length+(f (reg 89)).length+(f (reg 66)).length+(f (reg 67)).length+(f (reg 70)).length+(f (reg 71)).length+(f (reg 82)).length+(f (reg 83)).length+(f (reg 100)).length+(f (reg 101)).length+(f (reg 102)).length+(f (reg 103)).length+(f (reg 124)).length+(f (reg 125)).length+(f (reg 130)).length+(f (reg 131)).length+(f (reg 138)).length+(f (reg 139)).length+(f (reg 149)).length+(f (reg 141)).length+(f (reg 142)).length+(f (reg 150)).length)+87

theorem copy22_executes (f : TapeFrame)
    (hd : ∀ i : Fin 22, f (reg i.val) = []) (hf : f (reg 188) = []) :
    Executes copy22 f (copy22Frame f) (copy22Cost f) := by
  let f1 := copyPairFrame f (reg 88) (reg 89) (reg 0) (reg 1) false
  have he1 := copy_pair_executes f (reg 88) (reg 89) (reg 0) (reg 1) false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [reg] using hd (0 : Fin 22))
    (by simpa [reg] using hd (1 : Fin 22))
    (by simpa [reg] using hf)
  let f2 := copyPairFrame f1 (reg 66) (reg 67) (reg 2) (reg 3) false
  have he2 := copy_pair_executes f1 (reg 66) (reg 67) (reg 2) (reg 3) false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f1,copyPairFrame,reg] using hd (2 : Fin 22))
    (by simpa [f1,copyPairFrame,reg] using hd (3 : Fin 22))
    (by simpa [f1,copyPairFrame,reg] using hf)
  let f3 := copyPairFrame f2 (reg 70) (reg 71) (reg 4) (reg 5) false
  have he3 := copy_pair_executes f2 (reg 70) (reg 71) (reg 4) (reg 5) false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f2,f1,copyPairFrame,reg] using hd (4 : Fin 22))
    (by simpa [f2,f1,copyPairFrame,reg] using hd (5 : Fin 22))
    (by simpa [f2,f1,copyPairFrame,reg] using hf)
  let f4 := copyPairFrame f3 (reg 82) (reg 83) (reg 6) (reg 7) false
  have he4 := copy_pair_executes f3 (reg 82) (reg 83) (reg 6) (reg 7) false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f3,f2,f1,copyPairFrame,reg] using hd (6 : Fin 22))
    (by simpa [f3,f2,f1,copyPairFrame,reg] using hd (7 : Fin 22))
    (by simpa [f3,f2,f1,copyPairFrame,reg] using hf)
  let f5 := copyPairFrame f4 (reg 100) (reg 101) (reg 8) (reg 9) false
  have he5 := copy_pair_executes f4 (reg 100) (reg 101) (reg 8) (reg 9) false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f4,f3,f2,f1,copyPairFrame,reg] using hd (8 : Fin 22))
    (by simpa [f4,f3,f2,f1,copyPairFrame,reg] using hd (9 : Fin 22))
    (by simpa [f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f6 := copyPairFrame f5 (reg 102) (reg 103) (reg 10) (reg 11) false
  have he6 := copy_pair_executes f5 (reg 102) (reg 103) (reg 10) (reg 11) false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (10 : Fin 22))
    (by simpa [f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (11 : Fin 22))
    (by simpa [f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f7 := copyPairFrame f6 (reg 124) (reg 125) (reg 12) (reg 13) false
  have he7 := copy_pair_executes f6 (reg 124) (reg 125) (reg 12) (reg 13) false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (12 : Fin 22))
    (by simpa [f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (13 : Fin 22))
    (by simpa [f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f8 := copyPairFrame f7 (reg 130) (reg 131) (reg 14) (reg 15) false
  have he8 := copy_pair_executes f7 (reg 130) (reg 131) (reg 14) (reg 15) false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (14 : Fin 22))
    (by simpa [f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (15 : Fin 22))
    (by simpa [f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f9 := Function.update f8 (reg 16) (false :: f8 (reg 138))
  have he9 := layout_signed_view_executes f8 (reg 138) (reg 16)
    (by decide) (by decide) (by decide)
    (by simpa [f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (16 : Fin 22))
    (by simpa [f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f10 := Function.update f9 (reg 17) (false :: f9 (reg 139))
  have he10 := layout_signed_view_executes f9 (reg 139) (reg 17)
    (by decide) (by decide) (by decide)
    (by simpa [f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (17 : Fin 22))
    (by simpa [f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f11 := Function.update f10 (reg 18) (f10 (reg 149))
  have he11 := copy_executes f10 (reg 149) (reg 18)
    (by decide) (by decide) (by decide)
    (by simpa [f10,f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (18 : Fin 22))
    (by simpa [f10,f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f12 := Function.update f11 (reg 19) (false :: f11 (reg 141))
  have he12 := layout_signed_view_executes f11 (reg 141) (reg 19)
    (by decide) (by decide) (by decide)
    (by simpa [f11,f10,f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (19 : Fin 22))
    (by simpa [f11,f10,f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f13 := Function.update f12 (reg 20) (false :: f12 (reg 142))
  have he13 := layout_signed_view_executes f12 (reg 142) (reg 20)
    (by decide) (by decide) (by decide)
    (by simpa [f12,f11,f10,f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (20 : Fin 22))
    (by simpa [f12,f11,f10,f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f14 := Function.update f13 (reg 21) (f13 (reg 150))
  have he14 := copy_executes f13 (reg 150) (reg 21)
    (by decide) (by decide) (by decide)
    (by simpa [f13,f12,f11,f10,f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (21 : Fin 22))
    (by simpa [f13,f12,f11,f10,f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  have he := (Executes.seq he1 (Executes.seq he2 (Executes.seq he3 (Executes.seq he4 (Executes.seq he5 (Executes.seq he6 (Executes.seq he7 (Executes.seq he8 (Executes.seq he9 (Executes.seq he10 (Executes.seq he11 (Executes.seq he12 (Executes.seq he13 (Executes.seq he14 (Executes.skip f14)))))))))))))))
  convert he using 1 <;>
    simp [copy22,outputFraction,fraction,copy22Frame,seqs,copy22Cost,copyPairCost,
      f14,f13,f12,f11,f10,f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] <;> omega

theorem copy22_frame_at (f : TapeFrame) (i : Fin 22) :
    copy22Frame f (reg i.val) =
      ![f (reg 88),f (reg 89),f (reg 66),f (reg 67),f (reg 70),f (reg 71),f (reg 82),f (reg 83),f (reg 100),f (reg 101),f (reg 102),f (reg 103),f (reg 124),f (reg 125),f (reg 130),f (reg 131),false::f (reg 138),false::f (reg 139),f (reg 149),false::f (reg 141),false::f (reg 142),f (reg 150)] i := by
  fin_cases i <;> rfl

theorem copy22_frame_off (f : TapeFrame) (r : Register) (hr : 22 ≤ r.val) :
    copy22Frame f r = f r := by
  have hn (i : Fin 22) : r ≠ reg i.val := by
    intro h
    have hv := congrArg Fin.val h
    rw [register_val _ (by have hi := i.isLt; omega)] at hv
    have hi := i.isLt
    omega
  simp only [copy22Frame,copyPairFrame,
    Function.update_of_ne (show r ≠ reg 21 from hn (21 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 20 from hn (20 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 19 from hn (19 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 18 from hn (18 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 17 from hn (17 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 16 from hn (16 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 15 from hn (15 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 14 from hn (14 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 13 from hn (13 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 12 from hn (12 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 11 from hn (11 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 10 from hn (10 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 9 from hn (9 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 8 from hn (8 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 7 from hn (7 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 6 from hn (6 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 5 from hn (5 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 4 from hn (4 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 3 from hn (3 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 2 from hn (2 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 1 from hn (1 : Fin 22)),
    Function.update_of_ne (show r ≠ reg 0 from hn (0 : Fin 22))]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
