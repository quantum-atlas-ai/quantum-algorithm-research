module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetupCompile
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintExecutionLCUShared

/-! # Connect bounded raw compilation to charged replay of the resulting word -/

public section

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintReplay

open Matrix
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.LCHSNormalizedPreparation G14SprintSetup SprintExecution SprintExecution.ThreeTerm Turing

/-- A successful bounded raw compilation gives a literal inverse and a resident
scan that dispatches the same addressed word after one use of the supplied
oracle. The exact scan count and gate count refer to those emitted bytes. -/
theorem g14BoundedRawReplay (raw : RawG14Input) (depth : ℕ) (out : FiniteSetup)
    (h : compileRawBounded raw depth = some out)
    (B : Matrix (Reg out.wires) (Reg out.wires) ℂ) (source : QState (Reg out.wires)) :
    let bits := nativeWordBits out.forward
    let first := sequentialCacheEntry bits
    let steps := 2 * bits.length + 2
    let circuit := Step.query :: finiteCodeCircuit out.wires out.forward
    SourceTrace sequentialCacheProgram first first steps 0 ∧
      nativeCachedAttempt out.wires (sequentialCacheReads steps first) = some circuit ∧
      QueryCount circuit = 1 ∧ GateCount circuit = out.forward.length ∧
      Run B circuit source = nativeBlockMatrix out.wires out.prepare out.select *ᵥ (B *ᵥ source) ∧
      finiteCodeWordMatrix out.wires out.inverse = (finiteCodeWordMatrix out.wires out.forward)ᴴ := by
  obtain ⟨hlegal, _, hadj, _, _⟩ := compiled_inverse raw depth out h source
  have hall := List.all_eq_true.mp (show out.forward.all (finiteCodeLegal out.wires) = true from hlegal)
  have hp : finiteWordLegal out.wires out.prepare = true :=
    List.all_eq_true.mpr fun g hg => hall g (by simp [FiniteSetup.forward, hg])
  have hs : finiteWordLegal out.wires out.select = true :=
    List.all_eq_true.mpr fun g hg => hall g (by simp [FiniteSetup.forward, hg])
  have hw : nativeBlockWord out.prepare out.select = out.forward := by
    rw [nativeBlockWord, FiniteSetup.forward]
  have hRun := nativeAttempt_run out.wires out.prepare out.select B source
  obtain ⟨hScan, hDispatch⟩ := nativeCachedAttempt_replay out.wires out.prepare out.select hp hs
  dsimp only at hScan hDispatch ⊢
  rw [hw] at hScan hDispatch
  rw [nativeAttemptCircuit, hw] at hDispatch hRun
  obtain ⟨hq, hg⟩ := finiteCodeCircuit_counts out.wires out.forward
  exact ⟨hScan, hDispatch, by simp [hq], by simp [hg], hRun, hadj⟩

/-- The same successful raw compilation feeds the measured controller's decoder, including
the exact X masks. Its one-shot circuit uses the supplied ordinary input oracle and charges
every finite gate in the emitted word. -/
theorem g14BoundedRawMeasuredDispatch (raw : RawG14Input) (depth : ℕ) (out : FiniteSetup)
    (h : compileRawBounded raw depth = some out) :
    ∃ word, dispatchSharedAttempt out.wires (nativeWordBits out.forward) = some word ∧
      (∀ op ∈ word, opcodeLegal op) ∧
      (∀ B source, executeWord B word source =
        Run B (Step.query :: finiteCodeCircuit out.wires out.forward) source) ∧
      quantumCharge .forward word = 1 ∧ quantumCharge .adjoint word = 0 ∧
      quantumCharge .native word = out.forward.length := by
  have hlegal := (compiled_inverse raw depth out h (Ket (ZeroStr out.wires))).1
  exact dispatchSharedAttempt_legalWord out.forward hlegal

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintReplay
