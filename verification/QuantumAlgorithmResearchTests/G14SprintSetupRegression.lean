module

import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetupRaw
import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetupRotation
import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetupCompile
import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintReplay
import Qatlib.Concepts.GateVocabulary.GateVocab.GateVocabulary
import Mathlib.Tactic.NormNum

/-! # Strict consumers for the public-scale G14 setup and the finite inverse -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.G14SprintSetupRegression

open Matrix
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm (dispatchSharedAttempt nativeWordBits)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Matrix.Norms.L2Operator

/-- Opposite identity branches keep the public scale even on a zero row. -/
example : weights (3 : ℚ) ⟨0, 0, 0⟩ 0 = 3 / 2 ∧
    weights (3 : ℚ) ⟨0, 0, 0⟩ 1 = 3 / 2 ∧
    weights (3 : ℚ) ⟨0, 0, 0⟩ 2 = 0 ∧
    weights (3 : ℚ) ⟨0, 0, 0⟩ 3 = 0 := by
  decide +kernel

/-- A scaled signed row retains every exact branch coefficient. -/
example {I : Type} [DecidableEq I] (P Q : Matrix I I ℂ) :
    (∑ j : Fin 4, (weights 8 ⟨1, -2, 3⟩ j : ℂ) • selectBranches ⟨1, -2, 3⟩ P Q j) =
      (1 : ℂ) • (1 : Matrix I I ℂ) + ((-2 : ℂ) * Complex.I) • P + (3 : ℂ) • Q := by
  have h := coefficient_sum 8 ⟨1, -2, 3⟩ P Q
  norm_num [coefficientMatrix] at h ⊢
  exact h

/-- A zero-mass child uses zero probability and the nonempty child is normalized. -/
example :
    preparationTree 3 ⟨1, -1, -1⟩ = ⟨2 / 3, 0, 1 / 2⟩ ∧
    preparationTree 3 ⟨0, 0, 0⟩ = ⟨0, 1 / 2, 0⟩ := by
  decide +kernel

/-- All coherent branches use the identical scalar, which is outside the direct sum. -/
example {J I : Type} [DecidableEq J] [Fintype I] [DecidableEq I]
    (α : ℚ) (c : J → Coefficients) (P Q : J → Matrix I I ℂ)
    (hα : 0 < α) (hm : ∀ j, |(c j).c₀| + |(c j).c₁| + |(c j).c₂| ≤ α) :
    select (fun j => compress (prepareLift (amplitudes α (c j)))
      (select (selectBranches (c j) (P j) (Q j))) (prepareLift (amplitudes α (c j)))) =
    (α : ℂ)⁻¹ • select (fun j => coefficientMatrix (c j) (P j) (Q j)) :=
  padded_coherent_corner α c P Q hα hm

/-- The raw critical fixture uses negative rational time and a nonzero Pauli pair. -/
private def criticalInput (t : ℚ) : RawG14Input :=
  ⟨1, t, 1 / 2, 1 / 2, 1, 0, [⟨1, [.x], [.z], false, false⟩]⟩

/-- The literal critical input computes both signed terms and its positive public scale. -/
example : computeRawSetup (criticalInput (-1)) = some ⟨3, [⟨1, -1, -1⟩]⟩ := by
  decide +kernel

/-- The critical raw coefficients represent the actual shifted matrix exponential. -/
example {I : Type} [Fintype I] [DecidableEq I] (a t radius ε : ℚ)
    (P Q : Matrix I I ℂ) (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P)) :
    NormedSpace.exp ((t : ℂ) • ((Complex.I * (a : ℂ)) • P + (a : ℂ) • Q)) =
      (1 : Matrix I I ℂ) + (((a * t : ℚ) : ℂ) * Complex.I) • P + ((a * t : ℚ) : ℂ) • Q := by
  simpa only [raw_coefficients_critical, coefficientMatrix, Rat.cast_one, one_smul] using
    raw_critical_exponential a t radius ε P Q hP hQ hPQ

/-- The signed sine of the actual Hadamard core follows from its emitted matrix. -/
private theorem hadamard_search_sine :
    (QuantumAlgorithmResearch.LCHSNormalizedPreparation.searchActiveBlock [0] 1 0).re = -1 := by
  have hCore : coreMatrix (searchWordCore [0]) = Hadamard := by
    simp [searchWordCore, searchWordLetter, coreMatrix, CoreGate.matrix]
  have h := congrArg (fun M : Matrix Bool Bool ℂ => (M true false).re) (search_active_matrix [0])
  rw [hCore] at h
  simp only [relabelGate, boolEquivFin2] at h
  change (activeRotation Hadamard true false).re =
    (QuantumAlgorithmResearch.LCHSNormalizedPreparation.searchActiveBlock [0] 1 0).re at h
  rw [activeRotation, hadamard_conjTranspose,
    Qatlib.Concepts.GateVocabulary.GateVocab.hadamard_x_conjugation] at h
  norm_num [PauliZ, PauliX, permMatrix, Matrix.mul_apply, Fintype.sum_bool] at h
  exact h.symm

/-- A Hadamard core tests chronology through the exported overlap criterion. -/
example : pairedWord 0 1 [.h] = [.cx 0 1, .h 1, .cx 0 1, .h 1] ∧
    QuantumAlgorithmResearch.LCHSNormalizedPreparation.rotationCertificate 0 (-1) 1 0 [0] = true ∧
    QuantumAlgorithmResearch.LCHSNormalizedPreparation.rotationCertificate 0 1 1 0 [0] = false := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [QuantumAlgorithmResearch.LCHSNormalizedPreparation.rotationCertificate_iff_overlap]
    norm_num [hadamard_search_sine]
  · apply Bool.eq_false_iff.mpr
    intro h
    have hOverlap := (QuantumAlgorithmResearch.LCHSNormalizedPreparation.rotationCertificate_iff_overlap _ _ _ _ _).mp h
    norm_num [hadamard_search_sine] at hOverlap

/-- The same Hadamard word acts as identity on the inactive branch at the actual gate matrix. -/
example :
    relabelGate (finTwoArrowEquiv Bool)
      (finiteCodeWordMatrix 2 [.cx 0 1, .h 1, .cx 0 1, .h 1]) =
    select (fun b : Bool => if b then Hadamard * PauliX * Hadamardᴴ * PauliX else 1) := by
  have hWord : pairedWord 0 1 [.h] = [.cx 0 1, .h 1, .cx 0 1, .h 1] := rfl
  have hCore : coreMatrix [.h] = Hadamard := by simp [coreMatrix, CoreGate.matrix]
  simpa only [hWord, hCore, activeRotation] using paired_word_two_wire [.h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The two nontrivial critical fixtures compile using exact half-probability cores. -/
example :
    (compileRawBounded (criticalInput (1 / 2)) 0).map
      (fun out => (out.scale, out.prepare.length, out.select.length, out.forward.length)) =
        some (2, 36, 104, 176) ∧
    (compileRawBounded (criticalInput (-1 / 2)) 0).map
      (fun out => (out.scale, out.prepare.length, out.select.length, out.forward.length)) =
        some (2, 36, 112, 184) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The 176-gate critical compiler result reaches the actual measured retry decoder,
with its mask instructions and one ordinary preparation query fully counted. -/
example :
    ((compileRawBounded (criticalInput (1 / 2)) 0).bind fun out =>
      (dispatchSharedAttempt out.wires (nativeWordBits out.forward)).map fun word =>
        (quantumCharge .forward word, quantumCharge .adjoint word, quantumCharge .native word)) =
      some (1, 0, 176) := by
  have hCount : (compileRawBounded (criticalInput (1 / 2)) 0).map
      (fun out => out.forward.length) = some 176 := by decide +kernel
  cases h : compileRawBounded (criticalInput (1 / 2)) 0 with
  | none =>
    rw [h] at hCount
    cases hCount
  | some out =>
    have hLen : out.forward.length = 176 := by
      rw [h] at hCount
      exact Option.some.inj hCount
    obtain ⟨word, hDecode, _, _, hF, hA, hG⟩ :=
      QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintReplay.g14BoundedRawMeasuredDispatch _ _ out h
    simp only [Option.bind_some, hDecode, Option.map_some, hF, hA, hG, hLen]

/-- The compiler's own reverse word is checked on the same register and execution. -/
example (r : RawG14Input) (d : ℕ) (out : FiniteSetup)
    (h : compileRawBounded r d = some out) (ψ : QState (Reg out.wires)) :
    finiteWordLegal out.wires out.forward = true ∧
    finiteWordLegal out.wires (finiteWordAdjoint out.forward) = true ∧
    finiteCodeWordMatrix out.wires (finiteWordAdjoint out.forward) =
      (finiteCodeWordMatrix out.wires out.forward)ᴴ ∧
    Run 1 (finiteCodeCircuit out.wires (out.forward ++ finiteWordAdjoint out.forward)) ψ = ψ ∧
    GateCount (finiteCodeCircuit out.wires (out.forward ++ finiteWordAdjoint out.forward)) =
      2 * out.forward.length :=
  compiled_inverse r d out h ψ

end QuantumAlgorithmResearchTests.G14SprintSetupRegression
