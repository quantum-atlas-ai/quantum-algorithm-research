import Qatlib.Concepts.Execution.CircuitCompile.InstrumentCircuitTransport
import Qatlib.Concepts.AdversaryBounds.AdvDuality.VariableKrausStatistics
import Qatlib.Concepts.AdversaryBounds.AdvDuality.KrausCircuitMixed
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudePurificationWorkspace
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.Execution.CircuitCompile

/-!
# A common observed implementation of finite CP instrument families

The native programs carry abstract CP instruments. Their Kraus decompositions,
a common finite outcome-memory width, and all report decoders are constructed
from the known family, before the unknown ordinary oracle is chosen. Padding
retains every seed, including seeds that later receive zero probability.

The identities concern actual unconditioned event masses and expected query
counts. They hold for arbitrary oracle matrices; the oracle remains the original
data operator tensored with identity on the enlarged workspace.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix
open scoped Classical ComplexOrder

private theorem instrument_simulation_initial_density {D s n : ℕ}
    (e : (Fin D × Fin s) ≃ Fin n) (zero : Fin s)
    (rho : Operator D) (hrho : IsDensityOperator rho) :
    IsDensityOperator (relabelGate e (TensorGate rho (outerProduct (Qatlib.Foundations.PureStateMath.Ket zero)))) := by
  constructor
  · exact (hrho.1.kronecker (outerProduct_posSemidef (Qatlib.Foundations.PureStateMath.Ket zero))).submatrix e.symm
  · change (∑ i, (TensorGate rho (outerProduct (Qatlib.Foundations.PureStateMath.Ket zero))) (e.symm i) (e.symm i)) = 1
    rw [e.symm.sum_comp (fun i => (TensorGate rho (outerProduct (Qatlib.Foundations.PureStateMath.Ket zero))) i i)]
    simp only [tensorGate_apply, Fintype.sum_prod_type, outerProduct_apply, ket_apply]
    simpa [Matrix.trace] using hrho.2

/-- Produce physical observed programs and seed-dependent densities on one
common identity workspace, preserving every decoded accuracy event and actual
query expectation. No caller Kraus representation or memory bound is required. -/
theorem instrument_circuit_observed_simulation {d r : ℕ} (k : ℕ)
    (P : Fin r → InstrumentCircuit (d*k))
    (hP : ∀ j, instrumentCircuitWellFormed (P j))
    (rho : Fin r → Operator (d*k)) (hrho : ∀ j, IsDensityOperator (rho j))
    (decode : Fin r → List (ℕ × ℕ) → ℝ) :
    ∃ (l : ℕ) (R : Fin r → ObservedCircuit (Fin (d*l)))
      (sigma : Fin r → Operator (d*l)) (report : Fin r → List (ℕ × ℕ) → ℝ),
      (∀ j, observedWellFormed (R j)) ∧
      (∀ j, IsDensityOperator (sigma j)) ∧
      ∀ U : Operator d,
        (∀ (j : Fin r) (a epsilon : ℝ),
          mixedObservedEventMass (amplitudeOracleLift l U) (R j) (sigma j)
            (fun _ rec => decide (|report j rec-a| ≤ epsilon)) =
          instrumentCircuitEventMass (amplitudeOracleLift k U) (P j) (rho j)
            (fun _ rec => decide (|decode j rec-a| ≤ epsilon))) ∧
        (∀ j : Fin r,
          mixedExpectedQueries (amplitudeOracleLift l U) (R j) (sigma j) =
          instrumentCircuitExpectedQueries (amplitudeOracleLift k U) (P j) (rho j)) := by
  let V : Fin r → VariableKrausCircuit (d*k) := fun j => compileInstrumentCircuit (P j)
  have hV : ∀ j, variableKrausWellFormed (V j) := fun j =>
    compileInstrumentCircuit_wellFormed (P j) (hP j)
  let S : ℕ := (Finset.univ.sup (fun j : Fin r => variableKrausWidth (V j))) + 1
  have hfit (j : Fin r) : variableKrausFits S (V j) := by
    apply variableKraus_fits_of_width_le
    exact (Finset.le_sup (f := fun j : Fin r => variableKrausWidth (V j))
      (Finset.mem_univ j)).trans (Nat.le_succ _)
  let Q := fun j => padVariableKraus S (V j)
  have hQ : ∀ j, krausCircuitWellFormed (Q j) := fun j =>
    padVariableKraus_wellFormed (V j) S (hfit j) (hV j)
  let zero : Fin S := ⟨0, by dsimp [S]; omega⟩
  let e := amplitudePurificationEquiv d k S
  let R := fun j => relabelObserved e (compileKrausCircuit zero (Q j) (hQ j))
  let sigma := fun j => relabelGate e (TensorGate (rho j) (outerProduct (Qatlib.Foundations.PureStateMath.Ket zero)))
  let report := fun j rec =>
    decode j (restoreInstrumentRecord (P j) (restoreVariableKrausRecord (V j) rec))
  refine ⟨k*S, R, sigma, report, ?_, ?_, ?_⟩
  · intro j
    exact relabelObserved_wellFormed e _
      (compileKrausCircuit_wellFormed zero (Q j) (hQ j))
  · intro j
    exact instrument_simulation_initial_density e zero (rho j) (hrho j)
  · intro U
    constructor
    · intro j a epsilon
      dsimp only [R, sigma, report, e]
      rw [← amplitude_purification_oracle k S U]
      rw [kraus_compiled_event]
      exact (variableKraus_padding_event (amplitudeOracleLift k U) (V j) S
        (hfit j) (rho j) (fun _ rec => decide
          (|decode j (restoreInstrumentRecord (P j) rec)-a| ≤ epsilon))).trans
        (instrumentCircuit_compile_event (amplitudeOracleLift k U) (P j) (rho j)
          (fun _ rec => decide (|decode j rec-a| ≤ epsilon)))
    · intro j
      dsimp only [R, sigma, e]
      rw [← amplitude_purification_oracle k S U]
      rw [kraus_compiled_expected]
      exact (variableKraus_padding_expected (amplitudeOracleLift k U) (V j) S
        (hfit j) (rho j)).trans
        (instrumentCircuit_compile_expected (amplitudeOracleLift k U) (P j) (rho j))

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
