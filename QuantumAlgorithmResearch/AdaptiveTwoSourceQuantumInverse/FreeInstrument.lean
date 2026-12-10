module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.InstrumentDensity
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.FinRange

/-!

# Collapsing free instrument subtrees between oracle calls
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Matrix
open scoped BigOperators

@[expose] public section

variable {A O R : Type} [Fintype A] [Fintype O]

/-- A finite instrument supplies a complete common Kraus refinement. Completeness is
proved for the actual refined operators from the channel's trace-preserving law. -/
theorem finiteInstrument_complete [DecidableEq A] (I : FiniteInstrument O A A) :
    ∃ K : O → (A × A) → Matrix A A ℂ,
      (∀ o, I.branch o = MatrixMap.of_kraus (K o) (K o)) ∧
      ∀ ψ : Amplitudes A,
        (∑ o, ∑ j, ‖(K o j).toEuclideanLin ψ‖ ^ 2) = ‖ψ‖ ^ 2 := by
  obtain ⟨K, hK⟩ := instrument_kraus_decomposition I
  refine ⟨K, hK, fun ψ => ?_⟩
  have h := congrArg (fun n : ℝ => n ^ 2) (instrumentLift_norm I K hK ψ)
  simpa only [EuclideanSpace.norm_sq_eq, instrumentLift, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, Fintype.sum_prod_type, stackedInstrument, Matrix.mulVec] using h

/-- A free computation ends at a label, or performs an arbitrary finite complete
Kraus family and continues separately on each resolved outcome. A label can denote
either a terminal result or the next charged call. -/
inductive FreeInstrumentTree (A R : Type) [Fintype A]
  | boundary (label : R)
  | node (n : ℕ) (K : Fin n → AmplitudeOperator A)
      (complete : ∀ ψ, (∑ j, ‖K j ψ‖ ^ 2) = ‖ψ‖ ^ 2) (child : Fin n → FreeInstrumentTree A R)

namespace FreeInstrumentTree

/-- A general finite CP instrument becomes a free node keeping the physical outcome
and hiding the chosen Kraus refinement. -/
noncomputable def instrumentNode [DecidableEq A]
    (I : FiniteInstrument O A A) (child : O → FreeInstrumentTree A R) :
    FreeInstrumentTree A R := by
  have := finiteInstrument_complete I
  let K := Classical.choose this
  have hK := (Classical.choose_spec this).2
  let e := Fintype.equivFin (O × (A × A))
  refine .node (Fintype.card (O × (A × A))) (fun j =>
    (K (e.symm j).1 (e.symm j).2).toEuclideanLin.toContinuousLinearMap) ?_
    (fun j => child (e.symm j).1)
  intro ψ
  rw [← hK ψ, ← Fintype.sum_prod_type (f := fun p : O × (A × A) =>
    ‖(K p.1 p.2).toEuclideanLin ψ‖ ^ 2)]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- The operational execution traverses the actual outcomes in order. -/
noncomputable def run : FreeInstrumentTree A R → Amplitudes A → List (R × Amplitudes A)
  | .boundary y, ψ => [(y, ψ)]
  | .node n K _ child, ψ => (List.finRange n).flatMap (fun j => run (child j) (K j ψ))

/-- Compile a free subtree into one family of pathwise Kraus products. Its order and
labels preserve repetitions of the same coarse outcome. -/
noncomputable def collapse : FreeInstrumentTree A R → List (R × AmplitudeOperator A)
  | .boundary y => [(y, 1)]
  | .node n K _ child => (List.finRange n).flatMap (fun j =>
      (collapse (child j)).map fun p => (p.1, p.2 * K j))

/-- The collapsed instrument preserves every resolved boundary amplitude. -/
theorem collapse_eval (tree : FreeInstrumentTree A R) (ψ : Amplitudes A) :
    (tree.collapse.map fun p => (p.1, p.2 ψ)) = tree.run ψ := by
  induction tree generalizing ψ with
  | boundary y => rfl
  | node n K complete child ih =>
    simp only [collapse, run, List.map_flatMap, List.map_map, Function.comp_def, mul_apply_eq_comp]
    exact congrArg ((List.finRange n).flatMap ·) (funext fun j => ih j (K j ψ))

/-- Ordinary tree execution preserves the total mass. This proves completeness of the
single collapsed instrument even when different branches use different free circuits. -/
theorem run_complete (tree : FreeInstrumentTree A R) (ψ : Amplitudes A) :
    ((tree.run ψ).map fun p => ‖p.2‖ ^ 2).sum = ‖ψ‖ ^ 2 := by
  induction tree generalizing ψ with
  | boundary y => simp [run]
  | node n K complete child ih =>
    have hSum (xs : List (Fin n)) :
        ((xs.flatMap fun j => run (child j) (K j ψ)).map fun p => ‖p.2‖ ^ 2).sum =
          (xs.map fun j => ‖K j ψ‖ ^ 2).sum := by
      induction xs with
      | nil => rfl
      | cons j js hjs =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ih, hjs, List.map_cons, List.sum_cons]
    exact (hSum (List.finRange n)).trans (complete ψ)

/-- The generated free Kraus family is complete. No budget field accounts for free operations. -/
theorem collapse_complete (tree : FreeInstrumentTree A R) (ψ : Amplitudes A) :
    (tree.collapse.map fun p => ‖p.2 ψ‖ ^ 2).sum = ‖ψ‖ ^ 2 := by
  rw [← tree.run_complete ψ, ← tree.collapse_eval ψ, List.map_map]
  rfl

end FreeInstrumentTree

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
