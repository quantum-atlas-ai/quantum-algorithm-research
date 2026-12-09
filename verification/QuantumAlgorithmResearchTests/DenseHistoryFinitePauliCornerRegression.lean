import QuantumAlgorithmResearch.DenseHistory.FinitePauliCornerHermitian
import QuantumAlgorithmResearch.DenseHistory.FinitePauliSourceApproximation
import QuantumAlgorithmResearch.DenseHistory.FinitePauliSourceInline
import QuantumAlgorithmResearch.DenseHistory.FinitePauliReferenceCorner
import QuantumAlgorithmResearch.DenseHistory.FinitePauliTotalEvolution
import QuantumAlgorithmResearch.DenseHistory.PauliActualSourceBudget
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Clean source-corner and actual-query-elimination boundary consumers.
The zero-mass fixture deliberately retains its X entry: zero rounded mass
does not turn the actual nonempty SELECT into an identity instruction word.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryFinitePauliCornerRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical Matrix.Norms.L2Operator

private def zeroEntry : PauliDyadicWeights.Entry 1 := ⟨.inl 0,0⟩
private def zeroPacket : PauliDyadicWeights.Packet 1 := ⟨[zeroEntry],1⟩

example : PauliDyadicWeights.mass zeroPacket=0 := rfl

private theorem zero_width : FinitePauliSourceWord.labelWidth zeroPacket=0 := by
  simp [FinitePauliSourceWord.labelWidth,PauliDyadicWeights.weights,zeroPacket,
    zeroEntry,PauliDyadicWeights.weight]

-- A zero coefficient remains a real table entry at the actual qH=0 label.
-- Its SELECT data action is X, even though the scaled Hamiltonian is zero.
example (s : Reg (FinitePauliSourceWord.wireCount
      (FinitePauliSourceWord.labelWidth zeroPacket) 1))
    (x : Reg (FinitePauliSourceWord.labelWidth zeroPacket)) :
    FinitePauliSelectAction.runWord (FinitePauliSourceWord.ordinarySelect zeroPacket)
      (Qatlib.Foundations.PureStateMath.Ket (FinitePauliComparisonAction.cleanInput _ 1 s x))=
        Qatlib.Foundations.PureStateMath.Ket (FinitePauliComparisonAction.cleanInput _ 1
          (FinitePauliSelectAction.pauliOutput _ 1 (.inl 0) s) x) := by
  have hv : booleanWordLSBValue (FinitePauliSourceWord.labelWidth zeroPacket) x <
      2^FinitePauliSourceWord.labelWidth zeroPacket :=
    (bitVecEquiv _ (fun k => x (Fin.rev k))).isLt
  have hp : 2^FinitePauliSourceWord.labelWidth zeroPacket=1 := by rw [zero_width,pow_zero]
  rw [hp] at hv
  have hz : booleanWordLSBValue (FinitePauliSourceWord.labelWidth zeroPacket) x=0 := by omega
  have hget : zeroPacket.entries[booleanWordLSBValue
      (FinitePauliSourceWord.labelWidth zeroPacket) x]?=some zeroEntry := by
    rw [hz]
    rfl
  have h := FinitePauliSelectDiagonal.select_get_some zeroPacket x s zeroEntry hget
  simpa [zeroEntry,PauliDyadicWeights.negative,PauliSparseSemantics.phase] using h

-- This interpretation works also for empty/zero-mass packets. Positive scale
-- is required only by later normalized-encoding/evolution consumers.
example {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ) :
    (FinitePauliCornerHermitian.tildeHamiltonian p kH).IsHermitian ∧
      ‖FinitePauliCornerHermitian.tildeHamiltonian p kH‖≤(PauliDyadicWeights.scale p:ℝ) :=
  ⟨FinitePauliCornerHermitian.tildeHamiltonian_hermitian p kH,
    FinitePauliCornerHermitian.tildeHamiltonian_norm_le_scale p kH⟩

-- The uniform approximation theorem consumes the concrete all-aH-zero frame.
example {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ) :
    ‖(PauliDyadicWeights.scale p:ℝ) • FinitePauliCornerHermitian.actualCorner p kH-
      (PauliDyadicWeights.scale p:ℝ) • compress
        (FinitePauliCornerHermitian.frame0 (FinitePauliSourceWord.labelWidth p) n)
        (FinitePauliSourceApproximation.referenceSandwich p)
        (FinitePauliCornerHermitian.frame0 (FinitePauliSourceWord.labelWidth p) n)‖≤
      2*(PauliDyadicWeights.scale p:ℝ)*(1/(2:ℝ)^kH) :=
  FinitePauliSourceApproximation.scaled_compression_error p kH _
    (FinitePauliCornerHermitian.frame0_isometry _ _)

-- Every real source occurrence in the repeated outer word is expanded and
-- paid. This includes each backward call and the new OAA scratch placement.
example {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ)
    (weights : List ℕ) (k K r : ℕ) (τ : ℚ)
    (seed : Reg (FinitePauliPortSource.sourceAux p)) (port : Fin K) :
    adjointQueryCount (TaylorQueryInstructions.compile
      (FinitePauliSourceInline.instructions p kH weights k K r τ seed port))=0 ∧
    adjointGateCount (TaylorQueryInstructions.compile
      (FinitePauliSourceInline.instructions p kH weights k K r τ seed port))=
      adjointGateCount (TaylorQueryInstructions.compile
        (TaylorCoherentRepeat.instructions weights k K (FinitePauliPortSource.sourceAux p) n r τ seed))+
        (3*r*K)*(FinitePauliSourceWord.controlled p kH).length :=
  FinitePauliSourceInline.instructions_resources p kH weights k K r τ seed port

-- The zero packet's SELECT above is nontrivial, while its total evolution
-- constructor explicitly bypasses that source with a real empty finite word.
example (kH : ℕ) (T : ℚ) (s : ℕ) :
    FinitePauliTotalEvolution.instructions zeroPacket kH T s=[] := by
  apply FinitePauliTotalEvolution.instructions_of_nonpos
  norm_num [PauliDyadicWeights.scale,PauliDyadicWeights.mass,PauliDyadicWeights.weights,
    PauliDyadicWeights.weight,zeroPacket,zeroEntry]

-- The exact reference identity is for the same finite signed packet. It
-- requires admissibility and positive mass, not a supplied source-success law.
example {n : ℕ} (p : PauliDyadicWeights.Packet n) (hD : 0<p.denominator)
    (hW : 0 < PauliDyadicWeights.mass p) (kH : ℕ) :
    ‖FinitePauliCornerHermitian.tildeHamiltonian p kH-
      PauliDyadicWeights.reconstructedCut p‖≤
      2*(PauliDyadicWeights.scale p:ℝ)*(1/(2:ℝ)^kH) :=
  FinitePauliReferenceCorner.tildeHamiltonian_error p kH hD hW

-- This concrete source-budget consumer has no caller hsource, including
-- the zero-mass case. The remaining compiler quarter is not assumed here.
example (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) (hκ : 0<κ) :
    ‖PauliSourceBudget.originalCut n R h J-
      PauliActualSourceBudget.actualHamiltonian n R hRn κ h J‖≤3*(κ:ℝ)/4 :=
  PauliActualSourceBudget.original_actual_error n R hRn κ h J hκ

-- Every finite packet has a real paid evolution word and a full-output
-- bound for its induced Hamiltonian, without positivity or source certificates.
example {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ) (T : ℚ) (s : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (FinitePauliTotalEvolution.evolutionMatrix p kH T s *ᵥ
          FinitePauliEvolution.embedState p T s ψ-
        FinitePauliEvolution.embedState p T s
          (hamiltonianEvolution (FinitePauliCornerHermitian.tildeHamiltonian p kH) (T:ℝ) *ᵥ ψ))‖≤
      (1/(2:ℝ)^s)*‖toEuclidean_fromVec ψ‖ :=
  FinitePauliTotalEvolution.actual_hamiltonian_consumer p kH T s ψ

end QuantumAlgorithmResearchTests.DenseHistoryFinitePauliCornerRegression
