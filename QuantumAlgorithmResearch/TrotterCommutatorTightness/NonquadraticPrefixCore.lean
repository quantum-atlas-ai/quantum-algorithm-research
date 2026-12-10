import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLeadingCoefficient
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticNestedLocality
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticCompositionTuples
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Exact joint-parameter epsilon residues of the actual normalized prefix
coefficients. Lists retain their original positions and signed scalings. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Polynomial Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

def taggedNestedResidue {N : ℕ} (xs : List (TaggedStage N)) :
    Joint (RegisterMatrix N) :=
  match xs with
  | a::b::us => nestedResidue a b us
  | _ => 0

/-- A path of at least two positions has the exact formal epsilon residue. -/
theorem taggedNestedResidue_eval {N : ℕ} (xs : List (TaggedStage N))
    (hlen : 2 ≤ xs.length) (ε g : ℝ) :
    pfNestedCommList (xs.map (fun u => jointEval ε g (taggedValue u))) =
      jointEval ε g (epsilonShift (taggedNestedResidue xs)) := by
  cases xs with
  | nil => simp at hlen
  | cons a xs =>
    cases xs with
    | nil => simp at hlen
    | cons b us => exact actual_nested_epsilonShift a b us ε g

/-- Each original prefix composition retains its inverse factorial weight. -/
def taggedConjCore {N : ℕ} (xs : List (TaggedStage N)) (B : TaggedStage N)
    (p : ℕ) : Joint (RegisterMatrix N) :=
  ∑ q : ↥(pfCompositions xs.length p),
    (∏ i, ((q.val i).factorial : ℝ))⁻¹ •
      taggedNestedResidue (B :: compositionTagWord xs q.val)

def taggedPrefixCore {N : ℕ} (xs : List (TaggedStage N)) (p : ℕ) :
    Joint (RegisterMatrix N) :=
  ∑ j : Fin xs.length, taggedConjCore (xs.take j.val) (xs.get j) p

def originalLeadingCore (N k : ℕ) : Joint (RegisterMatrix N) :=
  (((2*k+3 : ℕ) : ℝ)⁻¹) • taggedPrefixCore (taggedStages N k) (2*(k+1))

private theorem composition_sum_cast {R : Type} [AddCommMonoid R]
    (s t p : ℕ) (h : s=t) (F : (Fin s → ℕ) → R) :
    (∑ q ∈ pfCompositions s p, F q) =
      ∑ q ∈ pfCompositions t p, F (fun i => q (Fin.cast h i)) := by
  subst t
  rfl

/-- Mapping values transports the complete finite composition domain and
retains the source's innermost-first repetition order. -/
private theorem mapped_ordered_coefficient {N : ℕ} (xs : List (TaggedStage N))
    (B : TaggedStage N) (p : ℕ) (ε g : ℝ) :
    pfConjCoeff (xs.map (fun u => jointEval ε g (taggedValue u)))
        (jointEval ε g (taggedValue B)) p =
      ∑ q ∈ pfCompositions xs.length p,
        (∏ i, ((q i).factorial : ℝ))⁻¹ •
          pfNestedCommList ((B :: compositionTagWord xs q).map
            (fun u => jointEval ε g (taggedValue u))) := by
  let f := fun u : TaggedStage N => jointEval ε g (taggedValue u)
  change pfConjCoeff (xs.map f) (f B) p = _
  rw [pfConjCoeff_ordered,
    composition_sum_cast _ _ p (List.length_map (f := f))]
  apply Finset.sum_congr rfl
  intro q _
  have hw : (∏ i : Fin (xs.map f).length,
      ((q (Fin.cast (List.length_map (f := f)) i)).factorial : ℝ)) =
      ∏ i : Fin xs.length, ((q i).factorial : ℝ) :=
    Equiv.prod_comp (finCongr (List.length_map (f := f)))
      (fun i => ((q i).factorial : ℝ))
  rw [hw, ← compositionTagWord_matrix, compositionTagWord_map]
  rfl

/-- The actual conjugation coefficient has an exact joint-polynomial
epsilon residue at every positive order, for all real parameter values. -/
theorem taggedConjCore_eval {N : ℕ} (xs : List (TaggedStage N)) (B : TaggedStage N)
    (p : ℕ) (hp : 0 < p) (ε g : ℝ) :
    pfConjCoeff (xs.map (fun u => jointEval ε g (taggedValue u)))
        (jointEval ε g (taggedValue B)) p =
      jointEval ε g (epsilonShift (taggedConjCore xs B p)) := by
  rw [mapped_ordered_coefficient, jointEval_epsilonShift, taggedConjCore, map_sum,
    Finset.smul_sum, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro q _
  have hlen : 2 ≤ (B :: compositionTagWord xs q.val).length := by
    rw [List.length_cons, compositionTagWord_length,
      (pfCompositions_mem q.val).mp q.property]
    omega
  rw [taggedNestedResidue_eval _ hlen ε g, jointEval_epsilonShift, map_smul]
  exact smul_comm _ _ _

/-- Prefix summation retains every original prefix endpoint and its position. -/
theorem taggedPrefixCore_eval {N : ℕ} (xs : List (TaggedStage N))
    (p : ℕ) (hp : 0 < p) (ε g : ℝ) :
    prefixCoefficient (xs.map (fun u => jointEval ε g (taggedValue u))) p =
      jointEval ε g (epsilonShift (taggedPrefixCore xs p)) := by
  let f := fun u : TaggedStage N => jointEval ε g (taggedValue u)
  let e : Fin xs.length ≃ Fin (xs.map f).length :=
    finCongr (List.length_map (f := f)).symm
  change prefixCoefficient (xs.map f) p = _
  unfold prefixCoefficient
  rw [← Equiv.sum_comp e, jointEval_epsilonShift, taggedPrefixCore,
    map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hval : (e j).val = j.val := rfl
  rw [hval, ← List.map_take]
  have hget : (xs.map f).getD j.val 0 = f (xs.get j) := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using j.isLt)]
    simp only [List.getElem_map, List.get_eq_getElem]
  rw [hget]
  exact (taggedConjCore_eval (xs.take j.val) (xs.get j) p hp ε g).trans
    (jointEval_epsilonShift _ ε g)

/-- The original leading coefficient is evaluation of the constructed joint
residue. Matching is supplied by the actual original Suzuki word. -/
theorem originalLeading_eq_core (N k : ℕ) (ε g : ℝ) :
    originalLeading N k ε g = jointEval ε g (epsilonShift (originalLeadingCore N k)) := by
  rw [originalLeading_eq_prefix, ← taggedStages_map_actual N k ε g, List.map_map]
  change (((2*(k+1)+1 : ℕ) : ℝ)⁻¹) •
      prefixCoefficient
        ((taggedStages N k).map (fun u => jointEval ε g (taggedValue u))) (2*(k+1)) = _
  rw [taggedPrefixCore_eval _ _ (by omega) ε g, jointEval_epsilonShift,
    jointEval_epsilonShift, originalLeadingCore, map_smul]
  rw [show 2*(k+1)+1=2*k+3 by omega]
  exact smul_comm _ _ _

theorem originalLeading_eq_epsilonCore (N k : ℕ) (ε g : ℝ) :
    originalLeading N k ε g = ε • jointEval ε g (originalLeadingCore N k) := by
  rw [originalLeading_eq_core, jointEval_epsilonShift]

#print axioms taggedNestedResidue
#print axioms taggedNestedResidue_eval
#print axioms taggedConjCore
#print axioms taggedPrefixCore
#print axioms originalLeadingCore
#print axioms taggedConjCore_eval
#print axioms taggedPrefixCore_eval
#print axioms originalLeading_eq_core
#print axioms originalLeading_eq_epsilonCore
end TrotterNonquadraticResearch
