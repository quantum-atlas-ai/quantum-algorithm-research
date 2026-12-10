module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintReflectionLayout
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSynthesisAssembly

/-! # Total raw compilation through the emitted physical amplified shot -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

open G14SprintSetup

/-- Compile every legal raw input to an actual addressed shot at the specified round count.
The exact synthesis search terminates, and the phase predicates are selected from the raw layout. -/
def emitTotalRawShot (raw : RawG14Input) (legal : raw.legal = true) (rounds : ℕ) :
    (q : ℕ) × Word q :=
  let depth := Nat.find (raw_compile_halts raw legal)
  (emitCheckedRawShot raw depth rounds).get (by
    obtain ⟨word, hword, _⟩ :=
      emitCheckedRawShot_success raw depth (compileRawTotal raw legal)
        (compileRawTotal_receipt raw legal) rounds
    exact Option.isSome_iff_exists.mpr ⟨_, hword⟩)

/-- The total compiler returns a legal word whose actual directional and native counters
include the exact source and success reflection costs at every iteration. -/
theorem emitTotalRawShot_receipt (raw : RawG14Input) (legal : raw.legal = true)
    (rounds : ℕ) :
    let out := compileRawTotal raw legal
    ∃ word : Word (reflectionWidth out.wires),
      emitTotalRawShot raw legal rounds = ⟨reflectionWidth out.wires, word⟩ ∧
      (∀ op ∈ word, opcodeLegal op) ∧
      quantumCharge .forward word = rounds + 1 ∧ quantumCharge .adjoint word = rounds ∧
      quantumCharge .native word = out.forward.length +
        rounds * (42 + out.forward.length + (sourceReflectionCodes out.wires).length +
          out.forward.length) := by
  dsimp only
  obtain ⟨word, hd, hl, hf, ha, hn⟩ := emitCheckedRawShot_success raw _
    (compileRawTotal raw legal) (compileRawTotal_receipt raw legal) rounds
  refine ⟨word, ?_, hl, hf, ha, hn⟩
  unfold emitTotalRawShot
  exact Option.get_of_eq_some _ hd

open Qatlib.Foundations.PureStateMath

/-- The total emitter for a supplied basis string prepends the paid mask before querying
the ordinary oracle. The finite synthesis and reflection layout are unchanged. -/
def emitTotalRawMaskedShot (raw : RawG14Input) (legal : raw.legal = true)
    (i₀ : Reg raw.dataWires) (rounds : ℕ) : (q : ℕ) × Word q :=
  let depth := Nat.find (raw_compile_halts raw legal)
  (emitCheckedRawMaskedShot raw depth i₀ rounds).get (by
    obtain ⟨word, hword, _⟩ :=
      emitCheckedRawMaskedShot_success raw depth (compileRawTotal raw legal)
        (compileRawTotal_receipt raw legal) i₀ rounds
    exact Option.isSome_iff_exists.mpr ⟨_, hword⟩)

/-- Each one of the known source string is counted before the first oracle query and
in both traversals of the preparation at every coherent amplification round. -/
theorem emitTotalRawMaskedShot_receipt (raw : RawG14Input) (legal : raw.legal = true)
    (i₀ : Reg raw.dataWires) (rounds : ℕ) :
    let out := compileRawTotal raw legal
    let weight := ((List.finRange raw.dataWires).filter i₀).length
    ∃ word : Word (reflectionWidth out.wires),
      emitTotalRawMaskedShot raw legal i₀ rounds = ⟨reflectionWidth out.wires, word⟩ ∧
      (∀ op ∈ word, opcodeLegal op) ∧
      quantumCharge .forward word = rounds + 1 ∧ quantumCharge .adjoint word = rounds ∧
      quantumCharge .native word = (weight + out.forward.length) +
        rounds * (42 + (weight + out.forward.length) + (sourceReflectionCodes out.wires).length +
          (weight + out.forward.length)) := by
  dsimp only
  obtain ⟨word, hd, hl, hf, ha, hn⟩ := emitCheckedRawMaskedShot_success raw _
    (compileRawTotal raw legal) (compileRawTotal_receipt raw legal) i₀ rounds
  refine ⟨word, ?_, hl, hf, ha, hn⟩
  unfold emitTotalRawMaskedShot
  exact Option.get_of_eq_some _ hd

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution
