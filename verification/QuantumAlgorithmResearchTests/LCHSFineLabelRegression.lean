import QuantumAlgorithmResearch.LCHSCommutatorScaling.FineLabel
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Independent full G108 contract and actual four-outcome measurement,
coherence and subsequent-reset consumers. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace Qatlib.Tests.LCHSFineLabelRegression
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

/-- All three frozen layers, independently expanded. -/
def G108 : Prop :=
  (∀ n : ℕ,
    observedWellFormed (FineLabel.program n) ∧
    observedLeafCount (FineLabel.program n) = 4 ∧
    Function.Bijective (FineLabel.outcome n) ∧
    FineLabel.labelSet n (false, false) = localPhysicalFinSuccess n ∧
    (∀ (j : Fin 2) (b : Fin 2),
      Projector (Finset.univ.filter fun x : FineLabel.Basis n => FineLabel.readout n j x = b) =
        tensorPauliWireGate (localPhysicalQubits n) (FineLabel.labelWire n j) (Projector {b})) ∧
    (∀ (O : Operator (2 ^ localPhysicalQubits n)) (i : FineLabel.Leaf n),
      let l := observedLeaf O (FineLabel.program n) i
      let z := FineLabel.outcome n i
      l.operator = FineLabel.labelProjector n z ∧
      l.accepted = FineLabel.accept z ∧
      l.queries = 0 ∧ l.gates = 0 ∧ l.measurements = 2 ∧
      l.outcomes = [(2, (boolEquivFin2 z.1).val),
                    (2, (boolEquivFin2 z.2).val)])) ∧
  (∀ (n : ℕ) (z : FineLabel.Outcome) (X : Operator (2 ^ localPhysicalQubits n)),
    (FineLabel.instrument n).branch z X = conjBranch (FineLabel.labelProjector n z) X) ∧
  (∀ (n : ℕ) (X : Operator (2 ^ localPhysicalQubits n)),
    (FineLabel.acceptedInstrument n).branch true X =
      (localPhysicalFlagInstrument n).branch true X ∧
    Matrix.trace ((FineLabel.acceptedInstrument n).branch false X) =
      Matrix.trace ((localPhysicalFlagInstrument n).branch false X) ∧
    (∀ κ : LocalResetLeaf n,
      (QuantumAlgorithmResearch.DenseHistory.wireResetInstrument (localPhysicalQubits n)).branch κ
          ((FineLabel.acceptedInstrument n).branch false X) =
        (QuantumAlgorithmResearch.DenseHistory.wireResetInstrument (localPhysicalQubits n)).branch κ
          ((localPhysicalFlagInstrument n).branch false X)))

example : G108 ↔ FineLabel.FineLabelSpecification := Iff.rfl

example : G108 := FineLabel.fine_label

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.FineLabel.fine_label

private def leaf0 (i : Fin 4) : FineLabel.Leaf 0 :=
  ⟨i.val, by change i.val < 4; exact i.isLt⟩

/-- Every real leaf, including a first-bit rejection, still measures both
labels and records them in chronological order. The data register is empty. -/
theorem four_leaf_histories (i : Fin 4) :
    let l := observedLeaf (1 : Operator 8) (FineLabel.program 0) (leaf0 i)
    l.measurements = 2 ∧ l.queries = 0 ∧ l.gates = 0 ∧
      l.outcomes = [(2, i.val / 2), (2, i.val % 2)] := by
  have h := (FineLabel.fine_label.1 0).2.2.2.2.2 (1 : Operator 8) (leaf0 i)
  refine ⟨h.2.2.2.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  have hh := h.2.2.2.2.2
  fin_cases i <;> norm_num [leaf0, FineLabel.outcome, boolEquivFin2] at hh ⊢ <;> exact hh

private def point (a b w : Bool) : FineLabel.Basis 0 :=
  bitVecEquiv 3 ![a, b, w]

private theorem point_labels (a b w : Bool) :
    FineLabel.readout 0 0 (point a b w) = boolEquivFin2 a ∧
      FineLabel.readout 0 1 (point a b w) = boolEquivFin2 b := by
  cases a <;> cases b <;> cases w <;> decide

private theorem point_mem (a b w : Bool) (z : FineLabel.Outcome) :
    point a b w ∈ FineLabel.labelSet 0 z ↔ z = (a, b) := by
  rcases z with ⟨z₀,z₁⟩
  cases a <;> cases b <;> cases w <;> cases z₀ <;> cases z₁ <;> decide

/-- No input positivity or nonzero outcome mass is needed for the branch law. -/
theorem zero_operator (z : FineLabel.Outcome) :
    (FineLabel.instrument 0).branch z (0 : Operator 8) = 0 :=
  map_zero _

private theorem projected_ket (z : FineLabel.Outcome) (a b w : Bool) :
    FineLabel.labelProjector 0 z *ᵥ Qatlib.Foundations.PureStateMath.Ket (point a b w) =
      if z = (a,b) then Qatlib.Foundations.PureStateMath.Ket (point a b w) else 0 := by
  change Collapse (Qatlib.Foundations.PureStateMath.Ket (point a b w)) (FineLabel.labelSet 0 z) = _
  funext x
  by_cases hx : x = point a b w
  · subst x
    by_cases hz : z = (a,b) <;> simp [collapse_apply, point_mem, Qatlib.Foundations.PureStateMath.Ket, hz]
  · by_cases hz : z = (a,b) <;> simp [collapse_apply, Qatlib.Foundations.PureStateMath.Ket, hx, hz]

/-- The label test accepts dirty work: work cleanliness is not postselected. -/
theorem dirty_work_success :
    (FineLabel.instrument 0).branch (false,false)
        (outerProduct (Qatlib.Foundations.PureStateMath.Ket (point false false true))) =
      outerProduct (Qatlib.Foundations.PureStateMath.Ket (point false false true)) := by
  rw [FineLabel.fine_label.2.1, conjBranch_outerProduct, projected_ket]
  simp

/-- A real nonzero input has a zero-mass 00 branch, with no normalization
of that impossible outcome smuggled into the statement. -/
theorem impossible_success :
    (FineLabel.instrument 0).branch (false,false)
        (outerProduct (Qatlib.Foundations.PureStateMath.Ket (point false true false))) = 0 := by
  rw [FineLabel.fine_label.2.1, conjBranch_outerProduct, projected_ket]
  ext i j
  norm_num [outerProduct]

private def coherent : Operator 8 :=
  (1/2 : ℂ) • outerProduct
    (Qatlib.Foundations.PureStateMath.Ket (point false true false) + Qatlib.Foundations.PureStateMath.Ket (point true false false))

private theorem sandwich_entry (n : ℕ) (z : FineLabel.Outcome)
    (X : Operator (2 ^ localPhysicalQubits n)) (i j : FineLabel.Basis n) :
    conjBranch (FineLabel.labelProjector n z) X i j =
      if i ∈ FineLabel.labelSet n z ∧ j ∈ FineLabel.labelSet n z then X i j else 0 := by
  rw [conjBranch_apply, FineLabel.labelProjector, projector_conjTranspose]
  simp only [Projector, Matrix.diagonal_mul, Matrix.mul_diagonal]
  split_ifs <;> simp_all

private theorem fine_failure_sum (n : ℕ) (X : Operator (2 ^ localPhysicalQubits n)) :
    (FineLabel.acceptedInstrument n).branch false X =
      conjBranch (FineLabel.labelProjector n (false,true)) X +
      conjBranch (FineLabel.labelProjector n (true,false)) X +
      conjBranch (FineLabel.labelProjector n (true,true)) X := by
  simp only [FineLabel.acceptedInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen,
    Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, FineLabel.accept,
    Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
    Bool.true_eq_false, ite_true, ite_false, add_zero]
  simp only [LinearMap.add_apply]
  rw [FineLabel.fine_label.2.1, FineLabel.fine_label.2.1, FineLabel.fine_label.2.1]
  ac_rfl

private theorem coarse_failure (n : ℕ) (X : Operator (2 ^ localPhysicalQubits n)) :
    (localPhysicalFlagInstrument n).branch false X =
      conjBranch (1 - Projector (localPhysicalFinSuccess n)) X := by
  change (∑ i ∈ Finset.univ.filter (fun i : Fin 2 =>
      (observedLeaf 1 (localPhysicalFlagProgram n) i).accepted = false),
      (observedInstrument 1 (by simp) (localPhysicalFlagProgram n)
        (by exact ⟨projector_isOrthogonalProjector _, trivial, trivial⟩)).branch i) X = _
  rw [LinearMap.sum_apply]
  simp only [Finset.sum_filter, Fin.sum_univ_two]
  simp [observedLeaf, localPhysicalFlagProgram, observedKrausLeaves,
    Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend, observedInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch]

/-- Fine failure destroys the 01/10 coherence, while coarse failure retains
its nonzero off-diagonal entry. Thus the physical failed maps really differ. -/
theorem coherence_failure_obstruction :
    (FineLabel.acceptedInstrument 0).branch false coherent ≠
      (localPhysicalFlagInstrument 0).branch false coherent := by
  intro h
  have he := congrArg (fun X : Operator 8 =>
    X (point false true false) (point true false false)) h
  rw [fine_failure_sum, coarse_failure] at he
  have hp : point false true false ≠ point true false false := by decide
  have h₀ : point false true false ∉ localPhysicalFinSuccess 0 := by
    rw [← (FineLabel.fine_label.1 0).2.2.2.1]
    exact (point_mem false true false (false,false)).not.mpr (by decide)
  have h₁ : point true false false ∉ localPhysicalFinSuccess 0 := by
    rw [← (FineLabel.fine_label.1 0).2.2.2.1]
    exact (point_mem true false false (false,false)).not.mpr (by decide)
  simp only [Matrix.add_apply, sandwich_entry, point_mem] at he
  norm_num [conjBranch_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    projector_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Projector, Matrix.diagonal_mul, Matrix.mul_diagonal,
    h₀, h₁, coherent, Matrix.smul_apply, outerProduct, Qatlib.Foundations.PureStateMath.Ket, hp, Ne.symm hp] at he

/-- The differing failure densities become identical after every actual reset
leaf, so that leaf's reset-correction ledger can be retained. -/
theorem coherence_reset_refinement (κ : LocalResetLeaf 0) :
    (wireResetInstrument (localPhysicalQubits 0)).branch κ
        ((FineLabel.acceptedInstrument 0).branch false coherent) =
      (wireResetInstrument (localPhysicalQubits 0)).branch κ
        ((localPhysicalFlagInstrument 0).branch false coherent) :=
  (FineLabel.fine_label.2.2 0 coherent).2.2 κ

#print axioms four_leaf_histories
#print axioms dirty_work_success
#print axioms impossible_success
#print axioms coherence_failure_obstruction
#print axioms coherence_reset_refinement

end Qatlib.Tests.LCHSFineLabelRegression
