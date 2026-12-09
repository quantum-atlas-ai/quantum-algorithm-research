import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTM2
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachineModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! The same original-input producer, transported through its first genuine
TM2 stop with the actual accumulated and maximal emulator sweep clocks. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachine
open Turing

open RawScheduleProducer
attribute [local irreducible] computedRawSchedule

private theorem cubic_factors (a b W : ℕ) :
    (a*W^3)*(b*W^3)=(a*b)*W^6 := by ring

theorem raw_schedule_tm2_execution : RawScheduleTM2Specification := by
  obtain ⟨Cs,_,hsource⟩ := raw_schedule_serialized_execution
  let Ct := (Cs+2)*(2*Cs+29)
  let C := Ct+(Cs+2)+(2*Cs+29)+(Cs+12)
  refine ⟨C,by dsimp only [C,Ct]; positivity,?_⟩
  intro A Ω T E Z ha haw he he1 hz hz1
  dsimp only
  let r := (computedRawSchedule A Ω T E Z).value
  let L := A.bits+Ω.bits+T.bits+E.bits+Z.bits
  let W := L+r.frequencyBits+1
  let B := Cs*W^3
  let H := 2*L+10+B
  let first := rawInput serializedCommands A Ω T E Z
  let last := serializedOutput r
  have hs := hsource A Ω T E Z ha haw he he1 hz hz1
  dsimp only at hs
  have hrun : bitStackRun rawScheduleSerializedProgram B first=last := hs.1
  have hhalt : rawScheduleSerializedProgram
      (bitStackRun rawScheduleSerializedProgram B first).pc=.halt := by
    rw [hrun]
    exact hs.2.1
  have hspace : ∀ i≤B,
      bitStackStoredBits (bitStackRun rawScheduleSerializedProgram i first)≤H :=
    hs.2.2.2.2.2.2
  have hfirst : BitStackTM2.FirstStopSpecification := BitStackTM2.bit_stack_tm2_execution.2
  obtain ⟨j,v,hj,_,_,hrun2,_,hactive,hextra,hclock,hmax,hheight⟩ :=
    hfirst rawScheduleSerializedCompiled.states 191 rawScheduleSerializedProgram
      rawScheduleSerializedCompiled.entry first.tapes B H hhalt hspace
  have hcfg : BitStackTM2.stopped
      (bitStackRun rawScheduleSerializedProgram B first) v=final r v :=
    (congrArg (fun x => BitStackTM2.stopped x v) hrun).trans (by rfl)
  have hactual : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun rawScheduleTM2 (j+2) (initial A Ω T E Z)=
      some (final r v) := hrun2.trans (congrArg some hcfg)
  have hW : 1≤W := by dsimp only [W]; omega
  have hL : L≤W := by dsimp only [W]; omega
  have hw3 : W≤W^3 := width_le_cube W (by omega)
  have hone : 1≤W^3 := Nat.succ_le_of_lt (pow_pos (by omega : 0<W) 3)
  have hH : H≤(Cs+12)*W^3 := by
    dsimp only [H,B]
    nlinarith only [hL,hw3,hone]
  have hsteps : j+2≤(Cs+2)*W^3 := by
    change j≤Cs*W^3 at hj
    nlinarith only [hj,hone]
  have hmax' : 2*H+5≤(2*Cs+29)*W^3 := by
    nlinarith only [hH,hone]
  have hclock' : (j+2)*(2*H+5)≤Ct*W^6 := by
    have hmul := Nat.mul_le_mul hsteps hmax'
    calc
      (j+2)*(2*H+5)≤((Cs+2)*W^3)*((2*Cs+29)*W^3) := hmul
      _=Ct*W^6 := cubic_factors (Cs+2) (2*Cs+29) W
  have hCs : Cs+2≤C := by dsimp only [C]; omega
  have hCm : 2*Cs+29≤C := by dsimp only [C]; omega
  have hCh : Cs+12≤C := by dsimp only [C]; omega
  have hCt : Ct≤C := by dsimp only [C]; omega
  refine ⟨j+2,v,by omega,hsteps.trans (Nat.mul_le_mul_right (W^3) hCs),
    hactual,by rfl,hactive,?_,?_,?_,?_⟩
  · intro extra
    rw [show j+2+1+extra=j+3+extra by omega]
    exact hextra extra
  · exact hclock.trans (hclock'.trans (Nat.mul_le_mul_right (W^6) hCt))
  · exact hmax.trans (hmax'.trans (Nat.mul_le_mul_right (W^3) hCm))
  · exact hheight.trans (hH.trans (Nat.mul_le_mul_right (W^3) hCh))

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMachine
