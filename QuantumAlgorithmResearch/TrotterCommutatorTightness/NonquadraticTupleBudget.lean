import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticCompositionTuples
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticNestedLocality
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticNestedMass
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Full tuples of actual stage positions consume the epsilon residue mass.
Repeated positions and signed stage coefficients remain in the list enumeration. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Polynomial Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Every actual nested path of length at least two pays its epsilon factor once. -/
theorem actual_nested_norm_le {N : ℕ} (a b : TaggedStage N)
    (us : List (TaggedStage N)) (ε g : ℝ) (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    ‖pfNestedCommList ((a::b::us).map (fun u => jointEval ε g (taggedValue u)))‖ ≤
      |ε| * jointMass (nestedResidue a b us) := by
  rw [actual_nested_epsilonShift]
  exact (jointEval_epsilon_bound _ ε g hε hg (epsilonShift_constant _ g)).trans
    (mul_le_mul_of_nonneg_left (jointMass_epsilonShift_le _) (abs_nonneg ε))

/-- Exact enumeration uses every list position, even when values coincide. -/
theorem actual_raw_tuple_decomposition {N : ℕ} (xs : List (TaggedStage N))
    (m : ℕ) (ε g : ℝ) :
    pfCommAlphaSelf (xs.map (fun u => jointEval ε g (taggedValue u))) (m+2) =
      (xs.map (fun a => (xs.map (fun b =>
        ∑ idx : Fin m → Fin xs.length,
          ‖pfNestedCommList ((a::b::List.ofFn (fun i => xs.get (idx i))).map
            (fun u => jointEval ε g (taggedValue u)))‖)).sum)).sum := by
  have hid : pfCommAlphaSelf (xs.map (fun u => jointEval ε g (taggedValue u))) (m+2) =
      ∑ idx : Fin (m+2) → Fin xs.length,
        ‖pfNestedCommList ((List.ofFn (fun i => xs.get (idx i))).map
          (fun u => jointEval ε g (taggedValue u)))‖ := by
    let e : Fin (xs.map (fun u => jointEval ε g (taggedValue u))).length ≃
        Fin xs.length := finCongr (by simp)
    let E : (Fin (m+2) → Fin xs.length) ≃
        (Fin (m+2) → Fin (xs.map (fun u => jointEval ε g (taggedValue u))).length) :=
      Equiv.arrowCongr (Equiv.refl _) e.symm
    unfold pfCommAlphaSelf
    rw [← Equiv.sum_comp E]
    apply Finset.sum_congr rfl
    intro idx _
    apply congrArg (fun ys : List (RegisterMatrix N) => ‖pfNestedCommList ys‖)
    unfold pfChosenList
    rw [← List.ofFn_eq_map, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp [Function.comp_def, E, e, Equiv.arrowCongr]
  rw [hid, sum_tuple_cons (m+1)]
  simp_rw [sum_tuple_cons m]
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  simp_rw [← sum_get_positions]

/-- The recursive tail mass is the sum over all position tuples, without a
nonempty-list or a nonvanishing-residue premise. -/
theorem taggedTailMass_tuple_eq {N : ℕ} (xs : List (TaggedStage N))
    (m : ℕ) (q : Joint (RegisterMatrix N)) :
    taggedTailMass xs m q =
      ∑ idx : Fin m → Fin xs.length,
        jointMass (taggedAdList (List.ofFn (fun i => xs.get (idx i))) q) := by
  induction m generalizing q with
  | zero => simp [taggedTailMass, taggedAdList]
  | succ m ih =>
    rw [sum_tuple_cons m]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, taggedAdList]
    simp_rw [← ih]
    exact (sum_get_positions xs _).symm

/-- The full raw matrix budget is bounded by the full formal residue sum.
The two root positions are enumerated before the remaining arbitrary tail. -/
theorem raw_tagged_nested_budget {N : ℕ} (xs : List (TaggedStage N))
    (m : ℕ) (ε g : ℝ) (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    pfCommAlphaSelf (xs.map (fun u => jointEval ε g (taggedValue u))) (m+2) ≤
      |ε| * taggedNestedMass xs m := by
  rw [actual_raw_tuple_decomposition]
  calc
    _ ≤ (xs.map (fun a => (xs.map (fun b =>
        ∑ idx : Fin m → Fin xs.length,
          |ε| * jointMass (nestedResidue a b
            (List.ofFn (fun i => xs.get (idx i)))))).sum)).sum := by
      apply List.sum_le_sum
      intro a _
      apply List.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro idx _
      exact actual_nested_norm_le a b _ ε g hε hg
    _ = _ := by
      simp only [nestedResidue, ← Finset.mul_sum, ← taggedTailMass_tuple_eq,
        List.sum_map_mul_left, taggedNestedMass]

/-- The exact original Suzuki list consumes the tagged tuple mass. -/
theorem raw_original_nested_mass_budget (N k m : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    pfCommAlphaSelf (recursiveSuzukiGenerators (input N ε g) k) (m+2) ≤
      |ε| * taggedNestedMass (taggedStages N k) m := by
  rw [← taggedStages_map_actual N k ε g, List.map_map]
  exact raw_tagged_nested_budget _ m ε g hε hg

/-- A dimension-linear full raw tuple bound for the uncompressed original word. -/
theorem raw_original_nested_budget (N k m : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    pfCommAlphaSelf (recursiveSuzukiGenerators (input N ε g) k) (m+2) ≤
      |ε| * (10*(N : ℝ)*(7/3 : ℝ)^(2*k)*extensionConstant k 0 m) :=
  (raw_original_nested_mass_budget N k m ε g hε hg).trans
    (mul_le_mul_of_nonneg_left (taggedNestedMass_linear N k m) (abs_nonneg ε))

/-- The zero-site boundary has no tuples, at every nesting depth at least two. -/
theorem raw_original_zero_sites (k m : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    pfCommAlphaSelf (recursiveSuzukiGenerators (input 0 ε g) k) (m+2) = 0 := by
  apply le_antisymm
  · simpa only [Nat.cast_zero, mul_zero, zero_mul] using
      raw_original_nested_budget 0 k m ε g hε hg
  · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

/-- At zero transverse parameter every tuple of length at least two vanishes;
the coupling need not lie in the norm-estimate parameter window. -/
theorem raw_original_zero_epsilon (N k m : ℕ) (g : ℝ) :
    pfCommAlphaSelf (recursiveSuzukiGenerators (input N 0 g) k) (m+2) = 0 := by
  rw [← taggedStages_map_actual N k 0 g, List.map_map]
  change pfCommAlphaSelf
    ((taggedStages N k).map (fun u => jointEval 0 g (taggedValue u))) (m+2) = 0
  rw [actual_raw_tuple_decomposition]
  simp only [zero_epsilon_actual_nested, norm_zero, Finset.sum_const_zero]
  simp

#print axioms actual_nested_norm_le
#print axioms sum_get_positions
#print axioms sum_tuple_cons
#print axioms actual_raw_tuple_decomposition
#print axioms taggedTailMass_tuple_eq
#print axioms raw_tagged_nested_budget
#print axioms raw_original_nested_mass_budget
#print axioms raw_original_nested_budget
#print axioms raw_original_zero_sites
#print axioms raw_original_zero_epsilon
end TrotterNonquadraticResearch
