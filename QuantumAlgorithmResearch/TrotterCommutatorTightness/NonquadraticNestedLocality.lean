import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSpatialSupport
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Actual matrix nested paths consume the formal epsilon residues and
their proved intervals. Parameter evaluation is used only in the direction
from a nonzero actual matrix to a nonzero formal residue. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Polynomial Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The central epsilon factor passes through every actual signed adjoint. -/
theorem taggedAdList_epsilonShift {N : ℕ} (us : List (TaggedStage N))
    (p : Joint (RegisterMatrix N)) :
    taggedAdList us (epsilonShift p) = epsilonShift (taggedAdList us p) := by
  induction us generalizing p with
  | nil => rfl
  | cons u us ih =>
    simp only [taggedAdList]
    rw [epsilonShift_commutator, ih]

/-- Joint evaluation preserves the left fold and its inner-first order. -/
theorem jointEval_taggedAdList {N : ℕ} (us : List (TaggedStage N))
    (p : Joint (RegisterMatrix N)) (ε g : ℝ) :
    jointEval ε g (taggedAdList us p) =
      (us.map (fun u => jointEval ε g (taggedValue u))).foldl
        (fun D X => pfComm X D) (jointEval ε g p) := by
  induction us generalizing p with
  | nil => rfl
  | cons u us ih =>
    simp only [taggedAdList, List.map_cons, List.foldl_cons]
    rw [ih]
    simp only [map_sub, map_mul, pfComm]

/-- The first actual bracket is [b,a], exactly as in pfNestedCommList. -/
theorem actual_nested_epsilonShift {N : ℕ} (a b : TaggedStage N)
    (us : List (TaggedStage N)) (ε g : ℝ) :
    pfNestedCommList ((a::b::us).map (fun u => jointEval ε g (taggedValue u))) =
      jointEval ε g (epsilonShift (nestedResidue a b us)) := by
  have hroot : jointEval ε g (epsilonShift (taggedPairCore b a)) =
      pfComm (jointEval ε g (taggedValue b)) (jointEval ε g (taggedValue a)) := by
    rw [← taggedValue_commutator_epsilonShift]
    simp only [map_sub, map_mul, pfComm]
  calc
    _ = (us.map (fun u => jointEval ε g (taggedValue u))).foldl
        (fun D X => pfComm X D)
        (pfComm (jointEval ε g (taggedValue b)) (jointEval ε g (taggedValue a))) := rfl
    _ = (us.map (fun u => jointEval ε g (taggedValue u))).foldl
        (fun D X => pfComm X D)
        (jointEval ε g (epsilonShift (taggedPairCore b a))) := by rw [hroot]
    _ = jointEval ε g (taggedAdList us (epsilonShift (taggedPairCore b a))) :=
      (jointEval_taggedAdList us _ ε g).symm
    _ = _ := by rw [taggedAdList_epsilonShift]; rfl

theorem actual_nested_residue_eval {N : ℕ} (a b : TaggedStage N)
    (us : List (TaggedStage N)) (ε g : ℝ) :
    pfNestedCommList ((a::b::us).map (fun u => jointEval ε g (taggedValue u))) =
      ε • jointEval ε g (nestedResidue a b us) := by
  rw [actual_nested_epsilonShift, jointEval_epsilonShift]

theorem nestedResidue_ne_zero_of_actual {N : ℕ} (a b : TaggedStage N)
    (us : List (TaggedStage N)) (ε g : ℝ)
    (hne : pfNestedCommList
      ((a::b::us).map (fun u => jointEval ε g (taggedValue u))) ≠ 0) :
    nestedResidue a b us ≠ 0 := by
  intro hz
  apply hne
  rw [actual_nested_epsilonShift, hz, epsilonShift_zero, map_zero]

/-- The interval and its extension count follow from actual nonvanishing. -/
theorem actual_nested_locality {N : ℕ} (a b : TaggedStage N)
    (us : List (TaggedStage N)) (ε g : ℝ)
    (hne : pfNestedCommList
      ((a::b::us).map (fun u => jointEval ε g (taggedValue u))) ≠ 0) :
    ∃ lo hi, lo≤hi ∧ hi-lo≤2+us.length ∧
      SpatialSupport lo hi (nestedResidue a b us) ∧
      (touchingLabels N lo hi).card≤7+3*us.length :=
  nestedResidue_locality a b us (nestedResidue_ne_zero_of_actual a b us ε g hne)

theorem actual_nested_locality_length {N : ℕ} (a b : TaggedStage N)
    (us : List (TaggedStage N)) (m : ℕ) (hm : us.length=m) (ε g : ℝ)
    (hne : pfNestedCommList
      ((a::b::us).map (fun u => jointEval ε g (taggedValue u))) ≠ 0) :
    ∃ lo hi, lo≤hi ∧ hi-lo≤2+m ∧
      SpatialSupport lo hi (nestedResidue a b us) ∧
      (touchingLabels N lo hi).card≤7+3*m := by
  simpa only [hm] using actual_nested_locality a b us ε g hne

/-- A position-indexed path maps to the very same positions of the original
matrix list. Repeated indices and negatively scaled positions remain. -/
theorem original_indexed_path_map (N k n : ℕ) (ε g : ℝ) (idx : Fin n → ℕ)
    (hidx : ∀ i, idx i < (taggedStages N k).length) :
    (List.ofFn (fun i => (taggedStages N k).get ⟨idx i, hidx i⟩)).map
        (fun u => jointEval ε g (taggedValue u)) =
      List.ofFn (fun i => (recursiveSuzukiGenerators (input N ε g) k).getD (idx i) 0) := by
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  have h := congrArg (fun xs : List (RegisterMatrix N) => xs.getD (idx i) 0)
    (taggedStages_map_actual N k ε g)
  try dsimp only at h
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hidx i),
    List.getElem_map, List.getElem_map] at h
  simpa only [List.get_eq_getElem, Function.comp_def] using h

/-- An empty outer path still has the reversed two-letter inner root. -/
theorem empty_tail_reversed_root {N : ℕ} (a b : TaggedStage N) (ε g : ℝ) :
    pfNestedCommList
        [jointEval ε g (taggedValue a), jointEval ε g (taggedValue b)] =
      jointEval ε g (epsilonShift (taggedPairCore b a)) := by
  simpa only [List.map_cons, List.map_nil, nestedResidue, taggedAdList] using
    actual_nested_epsilonShift a b [] ε g

/-- Zero transverse parameter kills every actual nested path of length at least two. -/
theorem zero_epsilon_actual_nested {N : ℕ} (a b : TaggedStage N)
    (us : List (TaggedStage N)) (g : ℝ) :
    pfNestedCommList ((a::b::us).map (fun u => jointEval 0 g (taggedValue u))) = 0 := by
  rw [actual_nested_residue_eval, zero_smul]

#print axioms taggedAdList_epsilonShift
#print axioms jointEval_taggedAdList
#print axioms actual_nested_epsilonShift
#print axioms actual_nested_residue_eval
#print axioms nestedResidue_ne_zero_of_actual
#print axioms actual_nested_locality
#print axioms actual_nested_locality_length
#print axioms original_indexed_path_map
#print axioms empty_tail_reversed_root
#print axioms zero_epsilon_actual_nested
end TrotterNonquadraticResearch
