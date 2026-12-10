import QuantumAlgorithmResearch.LCHSCommutatorScaling.FineLabelModel
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! The actual two-wire measurement, its four unnormalized branches and the
reset-leaf simulation of the earlier binary label test. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.FineLabel

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

theorem leaf_count (n : ℕ) : observedLeafCount (program n) = 4 := by
  norm_num [program, observedLeafCount, Fin.sum_univ_two]

theorem outcome_bijective (n : ℕ) : Function.Bijective (outcome n) := by
  let f : Fin 4 → Outcome := fun i =>
    (decide (i.val / 2 = 1), decide (i.val % 2 = 1))
  have hf : Function.Bijective f := by decide
  change Function.Bijective (f ∘ finCongr (leaf_count n))
  exact hf.comp (finCongr (leaf_count n)).bijective

private theorem zero_label_iff (b : Reg 2) :
    (boolEquivFin2 (b 0) = 0 ∧ boolEquivFin2 (b 1) = 0) ↔
      b = explicitThreeLabelCode none := by
  constructor
  · intro h
    funext j
    fin_cases j
    · exact boolEquivFin2.injective h.1
    · exact boolEquivFin2.injective h.2
  · intro h
    rw [h]
    decide

theorem zero_set (n : ℕ) :
    labelSet n (false, false) = localPhysicalFinSuccess n := by
  ext y
  simp only [labelSet, localPhysicalFinSuccess, Finset.mem_map_equiv,
    localPhysicalSuccessSet, Finset.mem_filter, Finset.mem_univ, true_and]
  let b : Reg 2 := ((localDataJoin n).symm
    ((reflectionSplit (2+n) ((localPhysicalFinCode n).symm y)).1)).1
  change (boolEquivFin2 (b 0) = 0 ∧ boolEquivFin2 (b 1) = 0) ↔
    b = explicitThreeLabelCode none
  exact zero_label_iff b

private theorem two_projectors (n : ℕ) (b₀ b₁ : Bool) :
    Projector (Finset.univ.filter (fun x : Basis n =>
        readout n 1 x = boolEquivFin2 b₁)) *
      Projector (Finset.univ.filter (fun x : Basis n =>
        readout n 0 x = boolEquivFin2 b₀)) = labelProjector n (b₀,b₁) := by
  unfold labelProjector Projector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases h₀ : readout n 0 x = boolEquivFin2 b₀ <;>
    by_cases h₁ : readout n 1 x = boolEquivFin2 b₁ <;>
    simp [labelSet, h₀, h₁]

/-- The list is the real syntax-driven enumeration, including impossible
outcomes. It records both measurements in chronological order. -/
theorem kraus_leaves (n : ℕ) (O : Operator (2 ^ localPhysicalQubits n)) :
    observedKrausLeaves O (program n) =
      [⟨labelProjector n (false,false), true, 0, 0, 2, [(2,0),(2,0)]⟩,
       ⟨labelProjector n (false,true), false, 0, 0, 2, [(2,0),(2,1)]⟩,
       ⟨labelProjector n (true,false), false, 0, 0, 2, [(2,1),(2,0)]⟩,
       ⟨labelProjector n (true,true), false, 0, 0, 2, [(2,1),(2,1)]⟩] := by
  norm_num [program, observedKrausLeaves, List.ofFn_succ,
    Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend, boolEquivFin2]
  exact ⟨two_projectors n false false, two_projectors n false true,
    two_projectors n true false, two_projectors n true true⟩

theorem leaf_spec (n : ℕ) (O : Operator (2 ^ localPhysicalQubits n))
    (i : Leaf n) :
    let l := observedLeaf O (program n) i
    let z := outcome n i
    l.operator = labelProjector n z ∧ l.accepted = accept z ∧
      l.queries = 0 ∧ l.gates = 0 ∧ l.measurements = 2 ∧
      l.outcomes = [(2,(boolEquivFin2 z.1).val), (2,(boolEquivFin2 z.2).val)] := by
  change Fin 4 at i
  fin_cases i <;>
    simp [observedLeaf, kraus_leaves, outcome, accept, boolEquivFin2]

theorem instruction : InstructionSpecification := by
  intro n
  refine ⟨(by intro b₀ b₁; trivial), leaf_count n, outcome_bijective n,
    zero_set n, ?_, leaf_spec n⟩
  intro j b
  exact wire_reset_measure_local (localPhysicalQubits n) (labelWire n j) b

theorem branch_eq (n : ℕ) (z : Outcome)
    (X : Operator (2 ^ localPhysicalQubits n)) :
    (instrument n).branch z X = conjBranch (labelProjector n z) X := by
  obtain ⟨i, hi⟩ := (outcome_bijective n).2 z
  have hset : Finset.univ.filter (fun j : Leaf n => outcome n j = z) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      exact (outcome_bijective n).1 (hj.trans hi.symm)
    · intro hj
      subst j
      exact hi
  change (∑ j ∈ Finset.univ.filter (fun j : Leaf n => outcome n j = z),
    conjBranch (observedLeaf 1 (program n) j).operator) X = _
  rw [hset, Finset.sum_singleton, (leaf_spec n 1 i).1, hi]

theorem branches : BranchSpecification := branch_eq

theorem accepted_true_eq (n : ℕ) (X : Operator (2 ^ localPhysicalQubits n)) :
    (acceptedInstrument n).branch true X =
      conjBranch (labelProjector n (false,false)) X := by
  change (∑ z ∈ Finset.univ.filter (fun z : Outcome => accept z = true),
    (instrument n).branch z) X = _
  rw [LinearMap.sum_apply]
  simp [Finset.sum_filter, Fintype.sum_prod_type, accept, branch_eq]

/-- The actual failed state is the incoherent sum of the three failed labels. -/
theorem accepted_false_eq (n : ℕ) (X : Operator (2 ^ localPhysicalQubits n)) :
    (acceptedInstrument n).branch false X =
      conjBranch (labelProjector n (false,true)) X +
        conjBranch (labelProjector n (true,false)) X +
        conjBranch (labelProjector n (true,true)) X := by
  change (∑ z ∈ Finset.univ.filter (fun z : Outcome => accept z = false),
    (instrument n).branch z) X = _
  rw [LinearMap.sum_apply]
  simp [Finset.sum_filter, Fintype.sum_prod_type, accept, branch_eq,
    add_comm, add_assoc]

private theorem coarse_branch_eq (n : ℕ) (o : Bool)
    (X : Operator (2 ^ localPhysicalQubits n)) :
    (localPhysicalFlagInstrument n).branch o X =
      conjBranch (if o then labelProjector n (false,false)
        else 1 - labelProjector n (false,false)) X := by
  have h : (localPhysicalFlagInstrument n).branch o X =
      conjBranch (if o then Projector (localPhysicalFinSuccess n)
        else 1 - Projector (localPhysicalFinSuccess n)) X := by
    change (∑ i ∈ Finset.univ.filter (fun i : Fin 2 =>
      (observedLeaf 1 (localPhysicalFlagProgram n) i).accepted = o),
      (observedInstrument 1 (by simp) (localPhysicalFlagProgram n)
        (by exact ⟨projector_isOrthogonalProjector _, trivial, trivial⟩)).branch i) X = _
    rw [LinearMap.sum_apply]
    simp only [Finset.sum_filter, Fin.sum_univ_two]
    cases o <;> simp [observedLeaf, localPhysicalFlagProgram, observedKrausLeaves,
      Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend, observedInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch]
  simpa only [labelProjector, zero_set] using h

private theorem projector_complement {D : ℕ} (S : Finset (Fin D)) :
    1 - Projector S = Projector Sᶜ := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S <;> simp [Projector, hi]
  · simp [Projector, hij]

theorem projector_conj_entry {D : ℕ} (S : Finset (Fin D)) (X : Operator D)
    (i j : Fin D) :
    conjBranch (Projector S) X i j = if i ∈ S ∧ j ∈ S then X i j else 0 := by
  rw [conjBranch_apply, projector_conjTranspose]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [Projector, Matrix.mul_diagonal, Matrix.diagonal_mul, hi, hj]

/-- Fine and coarse failure have identical diagonals, including on arbitrary
non-Hermitian and unnormalized operators. Their off-diagonals need not agree. -/
theorem failure_diagonal (n : ℕ) (X : Operator (2 ^ localPhysicalQubits n))
    (i : Basis n) :
    (acceptedInstrument n).branch false X i i =
      (localPhysicalFlagInstrument n).branch false X i i := by
  rw [accepted_false_eq, coarse_branch_eq]
  simp only [Bool.false_eq_true, ite_false, Matrix.add_apply, labelProjector]
  rw [projector_complement]
  simp only [projector_conj_entry, and_self, Finset.mem_compl,
    labelSet, Finset.mem_filter, Finset.mem_univ, true_and]
  generalize h₀ : readout n 0 i = b₀
  generalize h₁ : readout n 1 i = b₁
  fin_cases b₀ <;> fin_cases b₁ <;> simp [boolEquivFin2]

theorem failure_trace (n : ℕ) (X : Operator (2 ^ localPhysicalQubits n)) :
    Matrix.trace ((acceptedInstrument n).branch false X) =
      Matrix.trace ((localPhysicalFlagInstrument n).branch false X) := by
  apply Finset.sum_congr rfl
  intro i _
  exact failure_diagonal n X i

private theorem reset_kraus_output {D : ℕ} (zero b : Fin D) (X : Operator D) :
    resetKraus zero b * X * (resetKraus zero b)ᴴ =
      X b b • outerProduct (Qatlib.Foundations.PureStateMath.Ket zero) := by
  ext i j
  by_cases hi : i = zero <;> by_cases hj : j = zero <;>
    simp [resetKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, outerProduct, Qatlib.Foundations.PureStateMath.Ket, hi, hj]

/-- Every actual reset leaf reads just one computational diagonal entry. -/
theorem reset_leaf_of_diagonal_eq (m : ℕ) (X Y : Operator (2 ^ m))
    (h : ∀ i, X i i = Y i i)
    (κ : Fin (observedLeafCount (wireResetProgram m))) :
    (wireResetInstrument m).branch κ X = (wireResetInstrument m).branch κ Y := by
  obtain ⟨e, he⟩ := wire_reset_leaf_encoding m
  have hk := he (e.symm κ)
  rw [e.apply_symm_apply] at hk
  change (observedLeaf 1 (wireResetProgram m) κ).operator * X *
      (observedLeaf 1 (wireResetProgram m) κ).operatorᴴ =
    (observedLeaf 1 (wireResetProgram m) κ).operator * Y *
      (observedLeaf 1 (wireResetProgram m) κ).operatorᴴ
  rw [hk, reset_kraus_output, reset_kraus_output, h]

theorem failure_reset_leaf (n : ℕ) (X : Operator (2 ^ localPhysicalQubits n))
    (κ : LocalResetLeaf n) :
    (wireResetInstrument (localPhysicalQubits n)).branch κ
        ((acceptedInstrument n).branch false X) =
      (wireResetInstrument (localPhysicalQubits n)).branch κ
        ((localPhysicalFlagInstrument n).branch false X) :=
  reset_leaf_of_diagonal_eq (localPhysicalQubits n) _ _ (failure_diagonal n X) κ

theorem coarse_reset : CoarseResetSpecification := by
  intro n X
  refine ⟨?_, failure_trace n X, failure_reset_leaf n X⟩
  rw [accepted_true_eq, coarse_branch_eq]
  simp

/-- Full physical instruction, four-branch, and actual reset-leaf endpoint. -/
theorem fine_label : FineLabelSpecification :=
  ⟨instruction, branches, coarse_reset⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.FineLabel
