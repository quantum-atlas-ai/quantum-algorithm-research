import QuantumAlgorithmResearch.DenseHistory.BinaryClockPhysicalTime
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteEnvironmentEvolution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
The actual original-H binary word with an arbitrary passive purifier. Every
forward/backward source token is retained. The supplied interface is the same
single CU tensored with identity on the purifier; this adds no unknown control.
The full physical frame retains the old simulator/OAA/enable/AND work.

The all-vector original-H theorem first gives a rectangular operator bound;
its tensor extension then covers arbitrary clock/data/purifier entanglement
without a dimension factor. No product-state or branch-normalization premise
is used. Purifier preparation, observable access and readout are not emitted
here, and known gates remain charged matrix macros.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BinaryClockPurifier

open Matrix
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

noncomputable local instance executionDecidableEq (q : ℕ) :
    DecidableEq (BinaryClockSingleCU.New q W) := BinaryClockSingleCU.newDecidableEq q W

theorem operator_error (q : ℕ) (α T : ℚ) (k : ℕ) (H : Matrix I I ℂ)
    (U : Matrix W W ℂ) (F : Matrix W I ℂ) (hα : 0 < α) (hH : H.IsHermitian)
    (h : ProjectedUnitaryEncoding (BinaryClockPhysicalTime.normalized α H) U F F) :
    ‖evaluate (BinaryClockSingleCU.oracle q U)
        (BinaryClockPhysicalTime.instructions q F α T k) * BinaryClockPhysicalTime.initialFrame q F -
      BinaryClockPhysicalTime.initialFrame q F * BinaryClockPhysicalTime.physicalTarget q H T‖ ≤
      ((q + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
  apply PauliFiniteEnvironmentEvolution.operator_error_of_full_output _ _ _ _ (by positivity)
  exact BinaryClockPhysicalTime.full_output_error q α T k H U F hα hH h

section Purifier

variable {E : Type} [Fintype E] [DecidableEq E]

noncomputable def lift (q : ℕ) (M : Matrix (BinaryClockSingleCU.New q W)
    (BinaryClockSingleCU.New q W) ℂ) :
    Matrix (BinaryClockSingleCU.New q W × E) (BinaryClockSingleCU.New q W × E) ℂ :=
  M ⊗ₖ (1 : Matrix E E ℂ)

omit [Fintype W] [Fintype E] in
private theorem lift_one (q : ℕ) : lift (W := W) (E := E) q 1 = 1 :=
  Matrix.one_kronecker_one

omit [DecidableEq W] in
private theorem lift_mul (q : ℕ) (M N : Matrix (BinaryClockSingleCU.New q W)
    (BinaryClockSingleCU.New q W) ℂ) : lift (E := E) q (M * N) = lift q M * lift q N := by
  simp only [lift, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype W] [DecidableEq W] [Fintype E] in
private theorem lift_adjoint (q : ℕ) (M : Matrix (BinaryClockSingleCU.New q W)
    (BinaryClockSingleCU.New q W) ℂ) : lift (E := E) q Mᴴ = (lift q M)ᴴ := by
  simp only [lift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

noncomputable def instructions (q : ℕ) (F : Matrix W I ℂ) (α T : ℚ) (k : ℕ) :
    List (AdjointStep (BinaryClockSingleCU.New q W × E)) :=
  phaseLiftWord (lift q) (BinaryClockPhysicalTime.instructions q F α T k)

noncomputable def oracle (q : ℕ) (U : Matrix W W ℂ) :
    Matrix (BinaryClockSingleCU.New q W × E) (BinaryClockSingleCU.New q W × E) ℂ :=
  lift q (BinaryClockSingleCU.oracle q U)

noncomputable def initialFrame (q : ℕ) (F : Matrix W I ℂ) :
    Matrix (BinaryClockSingleCU.New q W × E) ((Reg q × I) × E) ℂ :=
  BinaryClockPhysicalTime.initialFrame q F ⊗ₖ (1 : Matrix E E ℂ)

noncomputable def target (q : ℕ) (H : Matrix I I ℂ) (T : ℚ) :
    Matrix ((Reg q × I) × E) ((Reg q × I) × E) ℂ :=
  BinaryClockPhysicalTime.physicalTarget q H T ⊗ₖ (1 : Matrix E E ℂ)

theorem evaluate_matrix (q : ℕ) (U : Matrix W W ℂ) (F : Matrix W I ℂ)
    (α T : ℚ) (k : ℕ) :
    evaluate (oracle (E := E) q U) (instructions q F α T k) =
      lift q (evaluate (BinaryClockSingleCU.oracle q U)
        (BinaryClockPhysicalTime.instructions q F α T k)) :=
  phaseLiftWord_evaluate (lift q) (lift_one q) (lift_mul q) (lift_adjoint q)
    (BinaryClockSingleCU.oracle q U) (BinaryClockPhysicalTime.instructions q F α T k)

theorem initialFrame_isometry (q : ℕ) (α : ℚ) (H : Matrix I I ℂ)
    (U : Matrix W W ℂ) (F : Matrix W I ℂ) (hH : H.IsHermitian)
    (h : ProjectedUnitaryEncoding (BinaryClockPhysicalTime.normalized α H) U F F) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (initialFrame (E := E) q F) :=
  PauliFiniteEnvironmentEvolution.tensor_frame_isometry _
    (BinaryClockPhysicalTime.initialFrame_isometry q α H U F hH h)

/-- Same actual emitted word, arbitrary joint input and every physical work
coordinate retained. The purifier dimension does not enter the bound. -/
theorem full_output_error (q : ℕ) (α T : ℚ) (k : ℕ) (H : Matrix I I ℂ)
    (U : Matrix W W ℂ) (F : Matrix W I ℂ) (hα : 0 < α) (hH : H.IsHermitian)
    (h : ProjectedUnitaryEncoding (BinaryClockPhysicalTime.normalized α H) U F F)
    (Ψ : Qatlib.Foundations.PureStateMath.QState ((Reg q × I) × E)) :
    ‖toEuclidean_fromVec
      (evaluate (oracle q U) (instructions q F α T k) *ᵥ (initialFrame q F *ᵥ Ψ) -
        initialFrame q F *ᵥ (target q H T *ᵥ Ψ))‖ ≤
      (((q + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) * ‖toEuclidean_fromVec Ψ‖ := by
  rw [evaluate_matrix]
  exact PauliFiniteEnvironmentEvolution.tensor_full_output_error _ _ _ _
    (operator_error q α T k H U F hα hH h) Ψ

theorem resources (q : ℕ) (α T : ℚ) (k : ℕ) (H : Matrix I I ℂ)
    (U : Matrix W W ℂ) (F : Matrix W I ℂ) (hH : H.IsHermitian)
    (h : ProjectedUnitaryEncoding (BinaryClockPhysicalTime.normalized α H) U F F) :
    WellFormedAdjointCircuit (instructions (E := E) q F α T k) ∧
      adjointQueryCount (instructions (E := E) q F α T k) =
        adjointQueryCount (BinaryClockPhysicalTime.instructions q F α T k) ∧
      adjointGateCount (instructions (E := E) q F α T k) =
        adjointGateCount (BinaryClockPhysicalTime.instructions q F α T k) := by
  have hw := (BinaryClockPhysicalTime.resources q α T k H U F hH h).1
  exact ⟨phaseLiftWord_wellFormed (lift q)
    (fun _ hM => tensorGate_unitary hM (Submonoid.one_mem _)) hw,
    phaseLiftWord_counts (lift (E := E) q) _⟩

theorem inverse_resources (q : ℕ) (α T : ℚ) (k : ℕ) (H : Matrix I I ℂ)
    (U : Matrix W W ℂ) (F : Matrix W I ℂ) (hH : H.IsHermitian)
    (h : ProjectedUnitaryEncoding (BinaryClockPhysicalTime.normalized α H) U F F) :
    WellFormedAdjointCircuit (adjointCircuit (instructions (E := E) q F α T k)) ∧
      adjointQueryCount (adjointCircuit (instructions (E := E) q F α T k)) =
        adjointQueryCount (BinaryClockPhysicalTime.instructions q F α T k) ∧
      adjointGateCount (adjointCircuit (instructions (E := E) q F α T k)) =
        adjointGateCount (BinaryClockPhysicalTime.instructions q F α T k) := by
  have hr := resources (E := E) q α T k H U F hH h
  exact ⟨hr.1.adjointCircuit, (adjointQueryCount_adjointCircuit _).trans hr.2.1,
    (adjointGateCount_adjointCircuit _).trans hr.2.2⟩

end Purifier

end QuantumAlgorithmResearch.DenseHistory.BinaryClockPurifier
