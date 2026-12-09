import Qatlib.Concepts.QsvtCore.QueryLowerBound.SubroutineExpansion
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit

/-!
# The actual four-pulse ordinary forward-query word

The instruction list is in the existing operator-product order. Its evaluation
is `R (G1 R G1) (G2 R G2) (G3 R G3)`, where `R = U0† U`. Thus the physical time
order is the third conjugated pulse first and the unconjugated pulse last.

Only the unknown `U` appears as an oracle instruction, always `.forward`.
`U0†` is a fixed gate formed from the known calibration matrix. This file does
not supply that calibration for free, a near-identity promise, a pinching error
estimate, an eigenphase readout, or a probability guarantee for the full route.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation



/-- The explicit fourteen-instruction word, independent of the unknown oracle. -/
noncomputable def localPinchingWord {I : Type}
    (U0 G1 G2 G3 : Matrix I I ℂ) : List (AdjointStep I) :=
  [.gate U0.conjTranspose, .forward,
   .gate G1, .gate U0.conjTranspose, .forward, .gate G1,
   .gate G2, .gate U0.conjTranspose, .forward, .gate G2,
   .gate G3, .gate U0.conjTranspose, .forward, .gate G3]

/-- The actual product implemented by the word, with its order made explicit. -/
noncomputable def localPinchingBlock {I : Type} [Fintype I]
    (U U0 G1 G2 G3 : Matrix I I ℂ) : Matrix I I ℂ :=
  let R := U0.conjTranspose * U
  R * (G1 * R * G1) * (G2 * R * G2) * (G3 * R * G3)

private theorem localPinchingWord_evaluate
    {I : Type} [Fintype I] [DecidableEq I]
    (U U0 G1 G2 G3 : Matrix I I ℂ) :
    evaluate U (localPinchingWord U0 G1 G2 G3) =
      localPinchingBlock U U0 G1 G2 G3 := by
  simp [localPinchingWord, localPinchingBlock, evaluate, instructionMatrix,
    Matrix.mul_assoc]

/-- Repeating the same actual word realizes the ordinary power, charges every
 oracle and fixed gate, and never introduces a backward oracle instruction. -/
theorem localPinchingWord_repeat_semantics_cost
    {I : Type} [Fintype I] [DecidableEq I]
    (U U0 G1 G2 G3 : Matrix I I ℂ) (n : ℕ) :
    evaluate U (repeatAdjointWord (localPinchingWord U0 G1 G2 G3) n) =
      (localPinchingBlock U U0 G1 G2 G3) ^ n ∧
    adjointQueryCount (repeatAdjointWord (localPinchingWord U0 G1 G2 G3) n) = 4 * n ∧
    adjointGateCount (repeatAdjointWord (localPinchingWord U0 G1 G2 G3) n) = 10 * n ∧
    (∀ s ∈ repeatAdjointWord (localPinchingWord U0 G1 G2 G3) n,
      s ≠ Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.backward) := by
  obtain ⟨he, hq, hg, _⟩ :=
    repeat_adjoint_word_semantics_cost U (localPinchingWord U0 G1 G2 G3) n
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [localPinchingWord_evaluate] using he
  · simpa [localPinchingWord, adjointQueryCount, Nat.mul_comm] using hq
  · simpa [localPinchingWord, adjointGateCount, Nat.mul_comm] using hg
  · intro s hs
    change s ∈ (List.replicate n (localPinchingWord U0 G1 G2 G3)).flatten at hs
    obtain ⟨cs, hcs, hs⟩ := List.mem_flatten.mp hs
    have hcs' : cs = localPinchingWord U0 G1 G2 G3 := List.eq_of_mem_replicate hcs
    subst cs
    intro hback
    subst s
    simpa [localPinchingWord] using hs

/-- Supplied-oracle validity and known gatewise validity imply physical unitarity
 of every repeated word, including the empty word at `n = 0`. -/
theorem localPinchingWord_repeat_unitary
    {I : Type} [Fintype I] [DecidableEq I]
    (U U0 G1 G2 G3 : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup I ℂ)
    (hG1 : G1 ∈ Matrix.unitaryGroup I ℂ) (hG2 : G2 ∈ Matrix.unitaryGroup I ℂ)
    (hG3 : G3 ∈ Matrix.unitaryGroup I ℂ) (n : ℕ) :
    evaluate U (repeatAdjointWord (localPinchingWord U0 G1 G2 G3) n) ∈
      Matrix.unitaryGroup I ℂ := by
  have hU0adj : U0.conjTranspose ∈ Matrix.unitaryGroup I ℂ :=
    Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0
  have hword : WellFormedAdjointCircuit (localPinchingWord U0 G1 G2 G3) := by
    simp [localPinchingWord, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.gate_cons_iff,
      Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.forward_cons_iff, hU0adj, hG1, hG2, hG3]
  have hrepeat : WellFormedAdjointCircuit
      (repeatAdjointWord (localPinchingWord U0 G1 G2 G3) n) :=
    (repeat_adjoint_word_semantics_cost U (localPinchingWord U0 G1 G2 G3) n).2.2.2 hword
  exact hrepeat.evaluate_unitary hU

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

/-- The calibration identity is transported through all four actual forward calls.
The fourth power is a global phase, not a controlled-oracle operation. -/
theorem localPinchingBlock_of_projective_residual
    {I : Type} [Fintype I] [DecidableEq I]
    (U U0 R G1 G2 G3 : Matrix I I ℂ) (ζ : ℂ)
    (hres : U0.conjTranspose * U = ζ • R) :
    localPinchingBlock U U0 G1 G2 G3 =
      ζ ^ 4 • localPinchingBlock R 1 G1 G2 G3 := by
  simp only [localPinchingBlock, hres, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  ring

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
