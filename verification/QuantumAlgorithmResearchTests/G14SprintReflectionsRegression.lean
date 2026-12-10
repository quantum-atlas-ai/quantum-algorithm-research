module

import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintTotalShot

/-! # Strict consumers for the paid physical source and success reflections -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.G14SprintReflectionsRegression

open Matrix
open Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

/-- On three active wires and two clean work wires the expanded source reflection costs
106 gates, makes no oracle call, and negates precisely the active all-zero source. -/
example :
    ∃ word, reflectionBody 5 .sourceReflection
        (thermalZeroReflection (n := 5) [0, 1, 2] 4 [3]) =
        some word ∧
      (∀ B (ψ : QState (Reg 5)),
        (∀ x, (¬(x 4 = false ∧ x 3 = false)) → ψ x = 0) →
        executeWord B word ψ = fun x =>
          (if x 0 = false ∧ x 1 = false ∧ x 2 = false then (-1 : ℂ) else 1) * ψ x) ∧
      quantumCharge .forward word = 0 ∧ quantumCharge .adjoint word = 0 ∧
      quantumCharge .sourceReflection word = 106 := by
  obtain ⟨w, hd, _, hr, hf, ha, hn⟩ :=
    physicalZeroReflection .sourceReflection ([0, 1, 2] : List (Fin 5)) 4 [3]
      (by decide) (by decide)
  exact ⟨w, hd, (by simpa using hr), hf, ha, hn⟩

/-- The clean-flag success reflection on the same register marks two label wires for
42 gates, leaving the data wire outside its predicate. -/
example :
    ∃ word, reflectionBody 5 .successReflection
        (thermalZeroReflection (n := 5) [0, 1] 4 []) =
        some word ∧
      (∀ B (ψ : QState (Reg 5)),
        (∀ x, x 4 ≠ false → ψ x = 0) →
        executeWord B word ψ = fun x =>
          (if x 0 = false ∧ x 1 = false then (-1 : ℂ) else 1) * ψ x) ∧
      quantumCharge .forward word = 0 ∧ quantumCharge .adjoint word = 0 ∧
      quantumCharge .successReflection word = 42 := by
  obtain ⟨w, hd, _, hr, hf, ha, hn⟩ :=
    physicalZeroReflection .successReflection ([0, 1] : List (Fin 5)) 4 []
      (by decide) (by decide)
  exact ⟨w, hd, (by simpa using hr), hf, ha, hn⟩

private def criticalRaw : RawG14Input :=
  ⟨1, 1 / 2, 1 / 2, 1 / 2, 1, 0, [⟨1, [.x], [.z], false, false⟩]⟩

/-- The literal critical input satisfies the same executable raw validator. -/
private theorem criticalRaw_legal : criticalRaw.legal = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- One amplified trial from the original critical rational input emits the whole
preparation, exact masks, reflected source and literal adjoint at their charged width. -/
example :
    ∃ (q : ℕ) (word : Word q), emitTotalRawShot criticalRaw criticalRaw_legal 1 = ⟨q, word⟩ ∧
      q = 11 ∧
      (∀ op ∈ word, opcodeLegal op) ∧
      quantumCharge .forward word = 2 ∧ quantumCharge .adjoint word = 1 ∧
      quantumCharge .native word = 804 := by
  have hcount : (compileRawBounded criticalRaw 0).map
      (fun out => out.forward.length) = some 176 := by decide +kernel
  cases h : compileRawBounded criticalRaw 0 with
  | none =>
    rw [h] at hcount
    cases hcount
  | some out =>
    have hlen : out.forward.length = 176 := by
      rw [h] at hcount
      exact Option.some.inj hcount
    have hwidth' : out.wires = 5 := by
      simpa [criticalRaw] using boundedSetup_width criticalRaw 0 out h
    have hdepth : Nat.find (raw_compile_halts criticalRaw criticalRaw_legal) = 0 :=
      (Nat.find_eq_zero _).mpr (Option.isSome_iff_exists.mpr ⟨out, h⟩)
    have htotal := compileRawTotal_receipt criticalRaw criticalRaw_legal
    rw [hdepth, h] at htotal
    have hout : compileRawTotal criticalRaw criticalRaw_legal = out := (Option.some.inj htotal).symm
    let total := compileRawTotal criticalRaw criticalRaw_legal
    have hwidth : total.wires = 5 := by simpa only [total, hout] using hwidth'
    have hsize : total.forward.length = 176 := by simpa only [total, hout] using hlen
    obtain ⟨word, hw, hl, hf, ha, hg⟩ := emitTotalRawShot_receipt criticalRaw criticalRaw_legal 1
    change quantumCharge .native word = total.forward.length +
      1 * (42 + total.forward.length + (sourceReflectionCodes total.wires).length +
        total.forward.length) at hg
    refine ⟨reflectionWidth total.wires, word, hw, ?_, hl, hf, ha, ?_⟩
    · rw [hwidth]
    · simpa [sourceReflectionCodes_length, hwidth, hsize] using hg

end QuantumAlgorithmResearchTests.G14SprintReflectionsRegression
