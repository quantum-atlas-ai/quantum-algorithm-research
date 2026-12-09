import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerComposition
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerWidth
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerLayoutCost
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerCost
set_option backward.isDefEq.respectTransparency false
/-! The actual complete source execution, including original input parsing,
all schedule arithmetic, output copies, cleanup and optional serialization. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro
attribute [local irreducible] schedulePayloads

theorem setup_execution_chain (A Ω T E Z : BinaryRationalInput) :
    ExecutionChain [reverseMove (reg 184) (reg 185),parseTen,loadConstants,initFractions]
      (setupInputFrame A Ω T E Z) (initFrame A Ω T E Z) (setupCost A Ω T E Z) := by
  have h := ExecutionChain.cons (reverse_input_executes A Ω T E Z)
    (ExecutionChain.cons (parse_ten_executes A Ω T E Z)
      (ExecutionChain.cons (load_input_constants_executes A Ω T E Z)
        (ExecutionChain.cons (init_input_fractions_executes A Ω T E Z)
          (ExecutionChain.nil _))))
  simpa only [setupInputFrame,setupCost,Nat.add_zero] using h

theorem width_le_cube (W : ℕ) (hW : 0<W) : W≤W^3 := by
  have h : 1≤W := by omega
  have hh := Nat.mul_le_mul_left (W*W) h
  nlinarith

/-- A single uniform bound pays both primary execution and every step of
the subsequent physical serializer. The runtime input remains the original
ten framed binary words on stack 184. -/
theorem complete_source_execution :
  ∃ C : ℕ,0<C ∧ ∀ (A Ω T E Z : BinaryRationalInput),
    0<A.value → A.value<Ω.value →
    let r := (computedRawSchedule A Ω T E Z).value
    let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+r.frequencyBits+1
    ∃ n, Executes fullCommands (setupInputFrame A Ω T E Z)
      (dataOutputFrame A Ω T E Z r) n ∧
      n+serializationTailCost (dataOutputFrame A Ω T E Z r)≤C*W^3 := by
  obtain ⟨D,hD,hDag⟩ := complete_dag_cost_bound
  obtain ⟨K,hK,hTape⟩ := final_stage_uniform_tape_lengths
  refine ⟨D+344*K+2048,by omega,?_⟩
  intro A Ω T E Z ha haw
  dsimp only
  rw [←schedule_payloads_output A Ω T E Z]
  let s := schedulePayloads A Ω T E Z
  let W := A.bits+Ω.bits+T.bits+E.bits+Z.bits+s.output.frequencyBits+1
  have hW : 0<W := by dsimp only [W]; omega
  obtain ⟨f,nd,hnd,hchain,hstage⟩ := complete_dag_execution A Ω T E Z ha haw
  have hlength : ∀ r : Register,(f r).length≤K*W := hTape A Ω T E Z f hstage
  have hcopy := copy22_cost_le f (K*W) hlength
  have hclear := copy22_cleanup_cost_le f (K*W) hlength
  have hserial := final_serialization_tail_cost_le A Ω T E Z f hstage (K*W) hlength
  have hsetup := setup_cost_le A Ω T E Z
  have hsetup' : setupCost A Ω T E Z≤398*W := by
    have hw : A.bits+Ω.bits+T.bits+E.bits+Z.bits+1≤W := by dsimp only [W]; omega
    exact hsetup.trans (Nat.mul_le_mul_left 398 hw)
  have hdag := hDag A Ω T E Z ha haw
  change completeDAGCost s≤D*W^3 at hdag
  change nd≤completeDAGCost s at hnd
  have hnd' : nd≤D*W^3 := hnd.trans hdag
  have hedag : Executes rawScheduleCommands (initFrame A Ω T E Z) f (nd+1) := by
    rw [raw_schedule_commands_exact]
    exact execution_chain_executes _ _ _ _ hchain
  have hdg := chain_singleton _ _ _ _ hedag
  have hdelivery := copy22_cleanup_chain A Ω T E Z f hstage
  have hfull := execution_chain_append _ _ _ _ _ _ _ (setup_execution_chain A Ω T E Z)
    (execution_chain_append _ _ _ _ _ _ _ hdg hdelivery)
  let fuel := setupCost A Ω T E Z+
    ((nd+1)+(copy22Cost f+clearingCost (copy22Frame f) cleanupRegisters))+1
  have he : Executes fullCommands (setupInputFrame A Ω T E Z)
      (dataOutputFrame A Ω T E Z s.output) fuel :=
    execution_chain_executes _ _ _ _ hfull
  refine ⟨fuel,he,?_⟩
  change fuel+serializationTailCost (dataOutputFrame A Ω T E Z s.output)≤
    (D+344*K+2048)*W^3
  have hlinear : fuel+serializationTailCost (dataOutputFrame A Ω T E Z s.output)≤
      D*W^3+(344*K+398)*W+729 := by
    dsimp only [fuel]
    nlinarith only [hsetup',hnd',hcopy,hclear,hserial]
  have hw3 := width_le_cube W hW
  have hmul := Nat.mul_le_mul_left (344*K+398) hw3
  have hpos : 1≤W^3 := Nat.succ_le_of_lt (pow_pos hW 3)
  nlinarith only [hlinear,hmul,hpos]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
