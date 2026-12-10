module

import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintTotalShot
import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintComparisonFrames
import Mathlib.Tactic.FinCases

/-! # Strict consumers for a nonzero designated input column -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.G14SprintSourceMaskRegression

open Matrix
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm

/-- For any completion, an actual X before the input call selects its one-bit one column. -/
example (B : Matrix (Reg 1) (Reg 1) ℂ) (body : Word 1) :
    executeWord B ([.x .body 0, .inputF] ++ body) (Ket (ZeroStr 1)) =
      executeWord B body (B *ᵥ Ket (fun _ : Fin 1 => true)) := by
  have hseed : sourceMaskBits [0] (ZeroStr 1) = (fun _ : Fin 1 => true) := by
    funext w
    fin_cases w
    rfl
  have h := maskedPreparation_execute B [0] body
  rw [hseed] at h
  exact h

/-- The literal inverse restores the masked preparation in reverse order. -/
example :
    adjointWord ([.x .body (0 : Fin 1), .inputF, .gate .body (.t 0)] : Word 1) =
      [.gate .body (.tdg 0), .inputB, .x .body 0] := rfl

private def rawZeroTime : RawG14Input :=
  ⟨1, 0, 1 / 2, 1 / 2, 1, 0, [⟨2, [.x], [.z], false, false⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At zero time the actual raw emitter with designated input one produces a reflected
round with three extra X gates. Its serialized cache frame replays that paid word. -/
example :
    ∃ (out : FiniteSetup) (word : Word (reflectionWidth out.wires)),
      compileRawBounded rawZeroTime 0 = some out ∧
      emitCheckedRawMaskedShot rawZeroTime 0 (fun _ => true) 1 =
        some ⟨reflectionWidth out.wires, word⟩ ∧
      decodeAmplifiedFrame (reflectionWidth out.wires) (amplifiedFrameBits word) = some word ∧
      quantumCharge .forward word = 2 ∧ quantumCharge .adjoint word = 1 ∧
      quantumCharge .native word = 591 ∧
      ∃ tail : Word (reflectionWidth out.wires), ∀ B : Matrix (Reg (reflectionWidth out.wires))
        (Reg (reflectionWidth out.wires)) ℂ, executeWord B word (Ket (ZeroStr _)) =
          executeWord B tail (B *ᵥ Ket (fun w => decide (w.val = 2))) := by
  have hOut : (compileRawBounded rawZeroTime 0).map
      (fun out => (out.wires, out.forward.length)) = some (5, 104) := by decide +kernel
  cases h : compileRawBounded rawZeroTime 0 with
  | none =>
    rw [h] at hOut
    cases hOut
  | some out =>
    have hSize : (out.wires, out.forward.length) = (5, 104) := by
      rw [h] at hOut
      exact Option.some.inj hOut
    have hw : out.wires = 5 := congrArg Prod.fst hSize
    have hLen : out.forward.length = 104 := congrArg Prod.snd hSize
    have hWeight : ((List.finRange rawZeroTime.dataWires).filter (fun _ => true)).length = 1 := by
      decide +kernel
    obtain ⟨word, hemit, hlegal, hF, hB, hG⟩ :=
      emitCheckedRawMaskedShot_success rawZeroTime 0 out h (fun _ => true) 1
    refine ⟨out, word, rfl, hemit, decodeAmplifiedFrame_roundtrip _ hlegal, hF, hB, ?_, ?_⟩
    · rw [hG, hLen, hw, sourceReflectionCodes_length, hWeight]
      decide
    · have fit : rawZeroTime.labelWires + 2 + rawZeroTime.dataWires ≤ out.wires := by
        rw [hw]
        decide
      obtain ⟨tail, _, hRun⟩ :=
        emitCheckedRawMaskedShot_execute rawZeroTime 0 out h (fun _ => true) 1 fit word hemit
      have hAddress (i : Fin rawZeroTime.dataWires) :
          (rawSourceDataWire rawZeroTime out fit i).val = 2 := by
        rw [rawSourceDataWire_val]
        fin_cases i
        rfl
      have hSeed : sourceMaskBits (rawSourceMask rawZeroTime out fit (fun _ => true)) (ZeroStr _) =
          fun w => decide (w.val = 2) := by
        funext w
        apply Bool.eq_iff_iff.mpr
        rw [rawSourceMask_basis]
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨i, _, rfl⟩
          exact hAddress i
        · intro hval
          let bit : Fin rawZeroTime.dataWires := ⟨0, by decide⟩
          exact ⟨bit, trivial, Fin.ext ((hAddress bit).trans hval.symm)⟩
      exact ⟨tail, fun B => by rw [hRun, hSeed]⟩

end QuantumAlgorithmResearchTests.G14SprintSourceMaskRegression
