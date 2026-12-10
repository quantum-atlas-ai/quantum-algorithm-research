module

import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSynthesisLedger
import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSynthesisNode
import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintReflectionLayout
import all QuantumAlgorithmResearch.Concepts.BitWordCompiler.NativeRotationSearch
import Mathlib.Tactic.NormNum

/-! # Strict consumers of the proof-erased terminating raw compiler -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.G14SprintSynthesisRegression

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.BlockEncoding.LCU
open QuantumAlgorithmResearch.LCHSNormalizedPreparation
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution (boundedSetup_width)
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit

/-- The total compiler's actual forward and reverse words are legal and undo each other
on every input to the emitted register. -/
example (r : RawG14Input) (hr : r.legal = true)
    (ψ : QState (Reg (compileRawTotal r hr).wires)) :
    let out := compileRawTotal r hr
    let depth := Nat.find (raw_compile_halts r hr)
    out.wires = 2 * r.labelWires + r.dataWires + 4 ∧
      out.forward.length ≤ r.blocks.length *
        (288 * (r.labelWires + 2) + 12 * depth + 132 + 15 * r.dataWires) ∧
      finiteWordLegal out.wires out.forward = true ∧
      finiteWordLegal out.wires out.inverse = true ∧
      finiteCodeWordMatrix out.wires out.inverse = (finiteCodeWordMatrix out.wires out.forward)ᴴ ∧
      Run 1 (finiteCodeCircuit out.wires (out.forward ++ out.inverse)) ψ = ψ ∧
      GateCount (finiteCodeCircuit out.wires (out.forward ++ out.inverse)) =
        2 * out.forward.length :=
  ⟨boundedSetup_width r _ _ (compileRawTotal_receipt r hr),
    compileRawBounded_forward_length r hr _ _ (compileRawTotal_receipt r hr),
    compiled_inverse r _ _ (compileRawTotal_receipt r hr) ψ⟩

private def criticalInput : RawG14Input :=
  ⟨1, 1 / 2, 1 / 2, 1 / 2, 1, 0, [⟨1, [.x], [.z], false, false⟩]⟩

/-- The positive-time critical test case passes the literal raw-input validator. -/
private theorem critical_legal : criticalInput.legal = true := by decide +kernel

/-- The critical example used in the search-cost obstruction has a non-special
root probability. This check stops before enumerating any candidate words. -/
example :
    let r : RawG14Input := ⟨1, 1 / 4, 1 / 16, 1 / 2, 1, 0, [⟨1, [.x], [.z], false, false⟩]⟩
    r.legal = true ∧
      computeRawSetup r = some ⟨3 / 2, [⟨1, 1 / 4, 1 / 4⟩]⟩ ∧
      (preparationTree (3 / 2) ⟨1, 1 / 4, 1 / 4⟩).root = 1 / 3 ∧
      (512 * (3 / 2) * sharedRadius r / r.accuracy).num.natAbs.log2 + 1 = 16 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The least-depth evaluator actually uses the critical 176-gate word. -/
example : (compileRawTotal criticalInput critical_legal).forward.length = 176 := by
  have h₀ : (compileRawBounded criticalInput 0).isSome = true := by decide +kernel
  have hdepth : Nat.find (raw_compile_halts criticalInput critical_legal) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' _ h₀)
  have hcount : (compileRawBounded criticalInput 0).map (fun out => out.forward.length) =
      some 176 := by decide +kernel
  have hreceipt := compileRawTotal_receipt criticalInput critical_legal
  rw [hdepth] at hreceipt
  simpa only [hreceipt, Option.map_some, Option.some.injEq] using hcount

set_option maxRecDepth 4096 in
/-- An irrational ( (sqrt{1-q},sqrt q) ) target with q = 3/4 has a finite native
paired word witnessed by the exact rational test, with a physical active-branch error bound. -/
example : ∃ word : List FiniteGateCode,
    boundedRotation (3 / 4) 2 5 0 1 = some word ∧
      ∃ A : Matrix Bool Bool ℂ,
        relabelGate (finTwoArrowEquiv Bool) (finiteCodeWordMatrix 2 word) =
          select (fun b : Bool => if b then A else 1) ∧
        ‖A - rotation (Real.sqrt (1 - (3 / 4 : ℚ))) (Real.sqrt (3 / 4 : ℚ))‖ ≤
          3 * (1 / (2 : ℝ) ^ 2) := by
  let x := (bisectHalfTangent (3 / 4) 2).1
  have hcert : rotationCertificate (doubledCayleyCos x) (doubledCayleySin x)
      (doubledCayleyDen x) (1 / (2 : ℚ) ^ 2) [0, 1, 1, 0, 2] = true := by decide +kernel
  have hsuccess : (findCertifiedRotation (doubledCayleyCos x) (doubledCayleySin x)
      (doubledCayleyDen x) (1 / (2 : ℚ) ^ 2) 5).isSome := by
    apply Option.isSome_iff_ne_none.mpr
    intro hn
    have he := (findCertifiedRotation_none_iff _ _ _ _ _).1 hn [0, 1, 1, 0, 2] (by decide)
    rw [hcert] at he
    contradiction
  obtain ⟨core, hcore⟩ := Option.isSome_iff_exists.mp hsuccess
  have hword : boundedRotation (3 / 4) 2 5 0 1 = some (pairedWord 0 1 (searchWordCore core)) := by
    unfold boundedRotation
    rw [ite_eq_right (by norm_num : (3 / 4 : ℚ) ≠ 0)]
    change (findCertifiedRotation (doubledCayleyCos x) (doubledCayleySin x)
      (doubledCayleyDen x) (1 / (2 : ℚ) ^ 2) 5).map
        (fun w => pairedWord 0 1 (searchWordCore w)) = _
    rw [hcore]
    rfl
  exact ⟨_, hword, bounded_rotation_probability_error _ (by norm_num) (by norm_num) _ _ _ hword⟩

end QuantumAlgorithmResearchTests.G14SprintSynthesisRegression
