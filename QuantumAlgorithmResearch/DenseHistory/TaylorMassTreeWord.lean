import QuantumAlgorithmResearch.DenseHistory.TaylorFiniteInstructions
import QuantumAlgorithmResearch.DenseHistory.TaylorPrefixMasses
import QuantumAlgorithmResearch.DenseHistory.TaylorTreeAddresses
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! Actual finite probability-tree word assembled from integer masses and
canonical physical addresses. Reference from-zero preparation is a separate
obligation; the theorem here compares the two complete physical words. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorMassTreeWord

open Matrix TaylorControlledNode TaylorPrefixNode
open TaylorPrefixMasses TaylorTreeAddresses TaylorFiniteInstructions
open scoped Matrix.Norms.L2Operator

/-- An invalid raw depth emits nothing. Producer membership supplies the
label bound, positive mass and left-mass bound used by the correctness theorem. -/
def nodeInstructions (q : ℕ) (v : PrefixDescriptor) (b : ℕ) :
    List (Instruction (physicalWidth q)) :=
  if hd : v.depth < q then
    if v.depth = 0 then finiteRootInstructions (targetWire q v.depth hd) v.leftMass v.totalMass b
    else prefixInstructions (controls q v.depth hd) (desiredPattern q v.depth v.label)
      (works q) (targetWire q v.depth hd) v.leftMass v.totalMass b
  else []

noncomputable def referenceNodeSteps (q : ℕ) (v : PrefixDescriptor) :
    List (ReflectionGate (physicalWidth q)) :=
  if hd : v.depth < q then
    if v.depth = 0 then referenceRootSteps (targetWire q v.depth hd) v.leftMass v.totalMass
    else referencePrefixSteps (controls q v.depth hd) (desiredPattern q v.depth v.label)
      (works q) (targetWire q v.depth hd) v.leftMass v.totalMass
  else []

theorem node_correct (weights : List ℕ) (q : ℕ) (v : PrefixDescriptor)
    (hv : v ∈ positiveDescriptors weights q) (b : ℕ) :
    reflectionLegal ((nodeInstructions q v b).map interpret) ∧
      reflectionLegal (referenceNodeSteps q v) ∧
      ‖reflectionProgramMatrix ((nodeInstructions q v b).map interpret) -
        reflectionProgramMatrix (referenceNodeSteps q v)‖ ≤ 4/(2:ℝ)^b ∧
      (nodeInstructions q v b).length ≤ 32*q+4 := by
  obtain ⟨hd, _, hD, hAD, _, _⟩ := positiveDescriptors_spec weights q v hv
  simp only [nodeInstructions, referenceNodeSteps, dif_pos hd]
  by_cases hz : v.depth = 0
  · simp only [if_pos hz, interpret_finiteRootInstructions, finiteRootInstructions_length]
    refine ⟨(rootSteps_legal_length _ _ _ b).1, ?_,
      rootSteps_error _ _ _ b hD hAD, by omega⟩
    intro g hg
    have hg' : g = .inl (targetWire q v.depth hd, idealRotation v.leftMass v.totalMass) := by
      simpa only [referenceRootSteps, List.mem_singleton] using hg
    subst g
    exact idealRotation_unitary _ _ hD hAD
  · simp only [if_neg hz, interpret_prefixInstructions]
    have hpos : 0 < v.depth := by omega
    have hf := address_frame q v.depth hd
    have hn := controls_nonempty q v.depth hd hpos
    refine ⟨(prefixSteps_legal_cost _ _ _ _ hf hn _ _ b).1,
      referencePrefixSteps_legal _ _ _ _ hf hn _ _,
      prefixSteps_error _ _ _ _ hf hn _ _ b hD hAD, ?_⟩
    rw [prefixInstructions_length, (prefixSteps_legal_cost _ _ _ _ hf hn _ _ b).2]
    have hc := falseCount_le (controls q v.depth hd) (desiredPattern q v.depth v.label)
    rw [controls_length] at hc ⊢
    omega

/-- No real matrix operation is called while producing this list. -/
def produceInstructions (weights : List ℕ) (b : ℕ) :
    List (Instruction (physicalWidth (width weights))) :=
  (produce weights).flatMap (fun v => nodeInstructions (width weights) v b)

noncomputable def referenceWord (weights : List ℕ) :
    List (ReflectionGate (physicalWidth (width weights))) :=
  (produce weights).flatMap (referenceNodeSteps (width weights))

theorem interpreted_produce (weights : List ℕ) (b : ℕ) :
    (produceInstructions weights b).map interpret =
      (produce weights).flatMap (fun v => (nodeInstructions (width weights) v b).map interpret) := by
  simp only [produceInstructions, List.map_flatMap]

theorem produce_legal (weights : List ℕ) (b : ℕ) :
    reflectionLegal ((produceInstructions weights b).map interpret) := by
  rw [interpreted_produce]
  intro g hg
  obtain ⟨v, hv, hg⟩ := List.mem_flatMap.mp hg
  exact (node_correct weights (width weights) v hv b).1 g hg

theorem referenceWord_legal (weights : List ℕ) : reflectionLegal (referenceWord weights) := by
  intro g hg
  obtain ⟨v, hv, hg⟩ := List.mem_flatMap.mp hg
  exact (node_correct weights (width weights) v hv 0).2.1 g hg

theorem produce_unitary (weights : List ℕ) (b : ℕ) :
    reflectionProgramMatrix ((produceInstructions weights b).map interpret) ∈
      Matrix.unitaryGroup (Reg (physicalWidth (width weights))) ℂ :=
  reflectionProgramMatrix_unitary _ (produce_legal weights b)

/-- Whole-register error, including dirty work, against the same filtered tree
with ideal node rotations and the same physical AND/mask extensions. -/
theorem produce_error (weights : List ℕ) (b : ℕ) :
    ‖reflectionProgramMatrix ((produceInstructions weights b).map interpret) -
      reflectionProgramMatrix (referenceWord weights)‖ ≤
        4*((produce weights).length:ℝ)/(2:ℝ)^b := by
  rw [interpreted_produce]
  simp only [referenceWord, flatMap_matrix]
  have h := l2_norm_list_map_prod_sub_prod_le_of_le (produce weights).reverse
    (fun v => reflectionProgramMatrix ((nodeInstructions (width weights) v b).map interpret))
    (fun v => reflectionProgramMatrix (referenceNodeSteps (width weights) v))
    (4/(2:ℝ)^b)
    (fun v hv => l2_norm_unitary_le_one (reflectionProgramMatrix_unitary _
      (node_correct weights (width weights) v (List.mem_reverse.mp hv) b).1))
    (fun v hv => l2_norm_unitary_le_one (reflectionProgramMatrix_unitary _
      (node_correct weights (width weights) v (List.mem_reverse.mp hv) b).2.1))
    (fun v hv => (node_correct weights (width weights) v (List.mem_reverse.mp hv) b).2.2.1)
  simp only [List.length_reverse] at h
  calc
    _ ≤ ((produce weights).length:ℝ)*(4/(2:ℝ)^b) := h
    _ = 4*((produce weights).length:ℝ)/(2:ℝ)^b := by ring

private theorem flatMap_length_bound (weights : List ℕ) (q b : ℕ)
    (vs : List PrefixDescriptor) (hvs : ∀ v ∈ vs, v ∈ positiveDescriptors weights q) :
    (vs.flatMap (fun v => nodeInstructions q v b)).length ≤ (32*q+4)*vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hv := (node_correct weights q v (hvs v (by simp)) b).2.2.2
    have ht := ih (fun w hw => hvs w (by simp [hw]))
    simp only [List.flatMap_cons, List.length_append]
    calc
      _ ≤ (32*q+4)+(32*q+4)*vs.length := Nat.add_le_add hv ht
      _ = (32*q+4)*(v::vs).length := by
        simp [Nat.mul_add, Nat.add_comm]

theorem produce_length (weights : List ℕ) (b : ℕ) :
    (produceInstructions weights b).length ≤
      (32*width weights+4)*(produce weights).length :=
  flatMap_length_bound weights (width weights) b _ (fun _ hv => hv)

theorem produce_length_le_twice (weights : List ℕ) (hne : 0 < weights.length) (b : ℕ) :
    (produceInstructions weights b).length ≤ (32*width weights+4)*(2*weights.length) := by
  have hn := TaylorPrefixMasses.produce_length_le_twice weights hne
  exact (produce_length weights b).trans (Nat.mul_le_mul_left _ (by omega))

theorem produce_singleton (w b : ℕ) : produceInstructions [w] b = [] := by
  simp [produceInstructions]

theorem produce_empty (b : ℕ) : produceInstructions [] b = [] := by
  simp [produceInstructions]

end QuantumAlgorithmResearch.DenseHistory.TaylorMassTreeWord
