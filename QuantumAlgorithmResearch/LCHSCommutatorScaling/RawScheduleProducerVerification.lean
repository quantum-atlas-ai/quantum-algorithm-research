import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMacro
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerInitialValues
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerSerialization
set_option backward.isDefEq.respectTransparency false
/-! Exact machine configurations and prefix resources of the frozen producer. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro BitStackAssembly

theorem raw_input_snoc (c : Command) (A Ω T E Z : BinaryRationalInput) :
    rawInput c A Ω T E Z =
      ⟨(compile c).entry,Fin.snoc (setupInputFrame A Ω T E Z) []⟩ := by
  apply congrArg (BitStackConfig.mk (compile c).entry)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last,Function.update_of_ne (by decide :
      (Fin.last 190 : Fin 191) ≠ 184)]
  · rw [Fin.snoc_castSucc]
    change Function.update (fun _ : Fin 191 => []) 184 _ j.castSucc =
      Function.update (fun _ : Register => []) (reg 184) _ j
    by_cases hj : j.val=184
    · have hc : j.castSucc=(184 : Fin 191) := Fin.ext hj
      have hd : j=reg 184 := Fin.ext hj
      rw [hc,hd,Function.update_self,Function.update_self]
    · have hc : j.castSucc≠(184 : Fin 191) := fun h => hj (congrArg Fin.val h)
      have hd : j≠reg 184 := fun h => hj (congrArg Fin.val h)
      simp only [Function.update_of_ne hc,Function.update_of_ne hd]

theorem primary_output_snoc (A Ω T E Z : BinaryRationalInput) (r : RawGeneratedSchedule) :
    (⟨rawScheduleCompiled.exit,Fin.snoc (dataOutputFrame A Ω T E Z r) []⟩ :
      BitStackConfig rawScheduleCompiled.states 191) = primaryOutput A Ω T E Z r := by
  apply congrArg (BitStackConfig.mk rawScheduleCompiled.exit)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last,outputTapes,show ¬(Fin.last 190).val<22 from by decide,
      show ¬(Fin.last 190).val<32 from by decide,if_false]
  · rw [Fin.snoc_castSucc]
    rfl

theorem serialized_output_snoc (r : RawGeneratedSchedule) :
    (⟨rawScheduleSerializedCompiled.exit,Fin.snoc (serializedDataFrame r) []⟩ :
      BitStackConfig rawScheduleSerializedCompiled.states 191) = serializedOutput r := by
  apply congrArg (BitStackConfig.mk rawScheduleSerializedCompiled.exit)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last,serializedOutputTapes,
      Function.update_of_ne (by decide : (Fin.last 190 : Fin 191) ≠ 185)]
  · rw [Fin.snoc_castSucc]
    change Function.update (fun _ : Register => []) (reg 185) _ j =
      Function.update (fun _ : Fin 191 => []) 185 _ j.castSucc
    by_cases hj : j.val=185
    · have hc : j.castSucc=(185 : Fin 191) := Fin.ext hj
      have hd : j=reg 185 := Fin.ext hj
      rw [hc,hd,Function.update_self,Function.update_self]
    · have hc : j.castSucc≠(185 : Fin 191) := fun h => hj (congrArg Fin.val h)
      have hd : j≠reg 185 := fun h => hj (congrArg Fin.val h)
      simp only [Function.update_of_ne hc,Function.update_of_ne hd]

theorem raw_input_stored (c : Command) (A Ω T E Z : BinaryRationalInput) :
    bitStackStoredBits (rawInput c A Ω T E Z)=
      2*(A.bits+Ω.bits+T.bits+E.bits+Z.bits)+10 := by
  have h := stored_update
    (⟨(compile c).entry,fun _ => []⟩ : BitStackConfig (compile c).states 191)
    (compile c).entry 184 (inputStream A Ω T E Z).reverse
  have hs : bitStackStoredBits (rawInput c A Ω T E Z)=(inputStream A Ω T E Z).length := by
    simpa only [rawInput,bitStackStoredBits,List.length_nil,List.length_reverse,
      Finset.sum_const_zero,Nat.add_zero,Nat.zero_add] using h
  exact hs.trans (raw_schedule_input_stream_length A Ω T E Z)

theorem compiled_input_execution (c : Command) (A Ω T E Z : BinaryRationalInput)
    (g : TapeFrame) (n B : ℕ) (he : Executes c (setupInputFrame A Ω T E Z) g n)
    (hn : n≤B) :
    let input := rawInput c A Ω T E Z
    let output : BitStackConfig (compile c).states 191 :=
      ⟨(compile c).exit,Fin.snoc g []⟩
    bitStackRun (compile c).program B input=output ∧
      (compile c).program output.pc=.halt ∧
      (∀ extra,bitStackRun (compile c).program (B+extra) input=output) ∧
      (∀ j,(bitStackRun (compile c).program j input).tapes 190=[]) ∧
      (∀ j,j≤B → bitStackStoredBits (bitStackRun (compile c).program j input)
        ≤2*(A.bits+Ω.bits+T.bits+E.bits+Z.bits)+10+B) := by
  have hc := binary_stack_macro_execution 190 c
  have hr := hc.2.2.2.2.2 (setupInputFrame A Ω T E Z) g n he
  have hB := hr.2.2.1 (B-n)
  have hsum : n+(B-n)=B := Nat.add_sub_of_le hn
  rw [hsum] at hB
  rw [raw_input_snoc c A Ω T E Z]
  refine ⟨hB,hc.2.1,?_,hr.2.2.2.1,?_⟩
  · intro extra
    have hh := hr.2.2.1 ((B-n)+extra)
    simpa only [←Nat.add_assoc,hsum] using hh
  · intro j hj
    have hh := run_stored (compile c).program
      (rawInput c A Ω T E Z) j
    rw [raw_input_stored] at hh
    rw [raw_input_snoc c A Ω T E Z] at hh
    omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
