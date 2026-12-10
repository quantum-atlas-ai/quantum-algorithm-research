import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticOriginalPrefixCone
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLeadingCoefficient
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.GeneralOrder.ConjugationWordRemainders Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterConnectedIsingResearch (coefficientExp coefficientExp_coeff coefficientExp_smul coefficientWord)
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem coefficientExp_map {R S : Type} [Ring R] [Ring S] [Algebra ℝ R] [Algebra ℝ S]
    (f : R →ₐ[ℝ] S) (X : R) (a : ℝ) :
    PowerSeries.map f.toRingHom (coefficientExp X a) = coefficientExp (f X) a := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, coefficientExp_coeff]
  change f ((a^n/(n.factorial : ℝ)) • X^n) = (a^n/(n.factorial : ℝ)) • (f X)^n
  rw [map_smul, map_pow]

theorem coefficientWord_map {R S : Type} [Ring R] [Ring S] [Algebra ℝ R] [Algebra ℝ S]
    (f : R →ₐ[ℝ] S) (xs : List R) :
    PowerSeries.map f.toRingHom (coefficientWord xs) = coefficientWord (xs.map f) := by
  simp only [coefficientWord, map_list_prod, List.map_map, Function.comp_def, coefficientExp_map]

private theorem coefficientExp_neg {R : Type} [Ring R] [Algebra ℝ R] (X : R) (a : ℝ) :
    coefficientExp (-X) a = coefficientExp X (-a) := by
  simpa only [neg_one_smul, mul_neg_one] using coefficientExp_smul X (-1) a

/-- The normalized matrix coefficient series with its ordinary reversed
negative exponential inverse. No commutative coefficient-ring hypothesis is used. -/
def matrixConjSeries {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) : PowerSeries (Matrix I I ℂ) :=
  coefficientWord xs * PowerSeries.C B * coefficientWord (xs.reverse.map Neg.neg)

theorem sourceSeriesWord_eval {N : ℕ} (xs : List (TaggedStage N)) (a ε g : ℝ) :
    PowerSeries.map (jointEval ε g).toRingHom (sourceSeriesWord xs a) =
      ((xs.map (fun z => jointEval ε g (taggedValue z))).map
        (fun X => coefficientExp X a)).prod := by
  simp only [sourceSeriesWord, sourceSeriesExp, map_list_prod, List.map_map,
    Function.comp_def, coefficientExp_map]

theorem sourceSeriesConjList_eval {N : ℕ} (xs : List (TaggedStage N))
    (q : Joint (RegisterMatrix N)) (ε g : ℝ) :
    PowerSeries.map (jointEval ε g).toRingHom
      (sourceSeriesConjList xs 1 (PowerSeries.C q)) =
        matrixConjSeries (xs.map (fun z => jointEval ε g (taggedValue z))) (jointEval ε g q) := by
  simp only [sourceSeriesConjList, map_mul, sourceSeriesWord_eval, PowerSeries.map_C,
    matrixConjSeries, coefficientWord, List.map_map, List.map_reverse, Function.comp_def,
    coefficientExp_neg]
  rfl

theorem sourceSeriesConjList_coeff_eval {N : ℕ} (xs : List (TaggedStage N))
    (q : Joint (RegisterMatrix N)) (ε g : ℝ) (n : ℕ) :
    jointEval ε g (PowerSeries.coeff n (sourceSeriesConjList xs 1 (PowerSeries.C q))) =
      PowerSeries.coeff n
        (matrixConjSeries (xs.map (fun z => jointEval ε g (taggedValue z))) (jointEval ε g q)) := by
  have h := congrArg (PowerSeries.coeff n) (sourceSeriesConjList_eval xs q ε g)
  rw [PowerSeries.coeff_map] at h
  exact h

theorem originalPrefix_eval_list (N k : ℕ) (j : Fin (taggedStages N k).length) (ε g : ℝ) :
    ((taggedStages N k).take j.val).map (fun z => jointEval ε g (taggedValue z)) =
      (recursiveSuzukiGenerators (input N ε g) k).take j.val := by
  have h := taggedStages_map_actual N k ε g
  rw [List.map_map] at h
  try dsimp only [Function.comp_def] at h
  rw [List.map_take, h]

theorem originalPrefix_eval_target (N k : ℕ) (j : Fin (taggedStages N k).length) (ε g : ℝ) :
    jointEval ε g (taggedValue ((taggedStages N k).get j)) =
      (recursiveSuzukiGenerators (input N ε g) k).getD j.val 0 := by
  have h := congrArg (fun xs : List (RegisterMatrix N) => xs.getD j.val 0)
    (taggedStages_map_actual N k ε g)
  try dsimp only at h
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using j.isLt),
    List.getElem_map, List.getElem_map] at h
  simpa only [List.get_eq_getElem] using h

theorem originalPrefix_actual_index_bound (N k : ℕ)
    (j : Fin (taggedStages N k).length) (ε g : ℝ) :
    j.val < (recursiveSuzukiGenerators (input N ε g) k).length := by
  rw [← taggedStages_map_actual N k ε g]
  simpa only [List.length_map] using j.isLt

/-- The matrix series is for the actual original prefix and its actual next
stage. The cone and all occurrence bounds are outputs of the proved source cone. -/
theorem originalPrefix_cone_matrix_series (N k : ℕ)
    (j : Fin (taggedStages N k).length) (ε g : ℝ) :
    let hs := recursiveSuzukiGenerators (input N ε g) k
    ∃ (ys : List (TaggedStage N)) (lo hi : ℕ),
      lo ≤ hi ∧ hi-lo ≤ 2+2*5^k ∧ ys.length ≤ 64*(5^k)^2 ∧
      2*(ys.map (fun z => jointMass (taggedValue z))).sum ≤ 192*((5 : ℝ)^k)^2 ∧
      matrixConjSeries (hs.take j.val) (hs.getD j.val 0) =
        matrixConjSeries (ys.map (fun z => jointEval ε g (taggedValue z))) (hs.getD j.val 0) ∧
      ∃ ws : List (TaggedStage N), ws.Perm ((taggedStages N k).take j.val) ∧ ys.Sublist ws := by
  try dsimp only
  obtain ⟨ys,lo,hi,ho,hw,hlen,hmass,he,_hsp,hsub⟩ := originalPrefix_cone N k j
  have hm := congrArg (PowerSeries.map (jointEval ε g).toRingHom) he
  rw [sourceSeriesConjList_eval, sourceSeriesConjList_eval,
    originalPrefix_eval_list, originalPrefix_eval_target] at hm
  exact ⟨ys,lo,hi,ho,hw,hlen,hmass,hm,hsub⟩

theorem matrix_reverse_neg_word {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (t : ℝ) :
    suzukiExponentialWord (xs.reverse.map Neg.neg) t =
      Ring.inverse (suzukiExponentialWord xs t) := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  induction xs with
  | nil => simp [suzukiExponentialWord]
  | cons X xs ih =>
    have hr : suzukiExponentialWord ((X::xs).reverse.map Neg.neg) t =
        suzukiExponentialWord (xs.reverse.map Neg.neg) t * NormedSpace.exp (t • (-X)) := by
      simp only [List.reverse_cons, List.map_append, suzukiExponentialWord,
        List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    have hf : suzukiExponentialWord (X::xs) t =
        NormedSpace.exp (t • X)*suzukiExponentialWord xs t := rfl
    rw [hr, ih, hf, Ring.inverse_mul (Or.inl (NormedSpace.isUnit_exp (t • X))), Ring.inverse_exp]
    rw [smul_neg]

private theorem coefficientWord_coeff {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (n : ℕ) :
    PowerSeries.coeff n (coefficientWord xs) = suzukiSeries xs n := by
  simpa using TrotterNearOppositeResearch.coefficientWord_matrix_map
    (AlgHom.id ℝ (Matrix I I ℂ)) xs n

private theorem matrixConjSeries_convergence {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (t : ℝ) :
    Summable (fun n => ‖t^n • PowerSeries.coeff n (matrixConjSeries xs B)‖) ∧
      HasSum (fun n => t^n • PowerSeries.coeff n (matrixConjSeries xs B)) (pfConjWord xs B t) := by
  let ys := xs.reverse.map Neg.neg
  let f := fun n => (t^n • suzukiSeries xs n)*B
  let g := fun n => t^n • suzukiSeries ys n
  have hf : Summable (fun n => ‖f n‖) :=
    ((general_trotter_norm_summable xs t).mul_right ‖B‖).of_nonneg_of_le
      (fun n => norm_nonneg (f n)) (fun n => norm_mul_le _ _)
  have hg : Summable (fun n => ‖g n‖) := general_trotter_norm_summable ys t
  have hnorm := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  have hsum := hnorm.of_norm.hasSum
  have hfval : HasSum f (suzukiExponentialWord xs t*B) := (suzukiSeries_hasSum xs t).mul_right B
  have hgval : HasSum g (suzukiExponentialWord ys t) := suzukiSeries_hasSum ys t
  have hvalue : (∑' n, ∑ ij ∈ Finset.antidiagonal n, f ij.1*g ij.2) = pfConjWord xs B t := by
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg,
      hfval.tsum_eq, hgval.tsum_eq, matrix_reverse_neg_word, ← pfConjWord_eq_word_conjugation]
  have heq (n : ℕ) : t^n • PowerSeries.coeff n (matrixConjSeries xs B) =
      ∑ ij ∈ Finset.antidiagonal n, f ij.1*g ij.2 := by
    rw [matrixConjSeries, PowerSeries.coeff_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [PowerSeries.coeff_mul_C, coefficientWord_coeff, coefficientWord_coeff]
    simp only [f,g,ys,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    congr 1
    rw [← Finset.mem_antidiagonal.mp hij, pow_add]
    ring
  constructor
  · simp_rw [heq]
    exact hnorm
  · simp_rw [heq]
    exact hvalue ▸ hsum

theorem matrixConjSeries_norm_summable {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (t : ℝ) :
    Summable (fun n => ‖t^n • PowerSeries.coeff n (matrixConjSeries xs B)‖) :=
  (matrixConjSeries_convergence xs B t).1

/-- The normalized formal coefficients converge absolutely to the actual
matrix word conjugation at every real time, without a skewness premise. -/
theorem matrixConjSeries_hasSum {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (t : ℝ) :
    HasSum (fun n => t^n • PowerSeries.coeff n (matrixConjSeries xs B)) (pfConjWord xs B t) :=
  (matrixConjSeries_convergence xs B t).2

/-- The same finite source cone represents the actual prefix conjugation at
all real times. Its target remains the next original stage, including repetitions. -/
theorem originalPrefix_cone_actual (N k : ℕ)
    (j : Fin (taggedStages N k).length) (ε g : ℝ) :
    let hs := recursiveSuzukiGenerators (input N ε g) k
    ∃ (ys : List (TaggedStage N)) (lo hi : ℕ),
      lo ≤ hi ∧ hi-lo ≤ 2+2*5^k ∧ ys.length ≤ 64*(5^k)^2 ∧
      2*(ys.map (fun z => jointMass (taggedValue z))).sum ≤ 192*((5 : ℝ)^k)^2 ∧
      matrixConjSeries (hs.take j.val) (hs.getD j.val 0) =
        matrixConjSeries (ys.map (fun z => jointEval ε g (taggedValue z))) (hs.getD j.val 0) ∧
      (∀ t : ℝ, pfConjWord (hs.take j.val) (hs.getD j.val 0) t =
        pfConjWord (ys.map (fun z => jointEval ε g (taggedValue z))) (hs.getD j.val 0) t) ∧
      ∃ ws : List (TaggedStage N), ws.Perm ((taggedStages N k).take j.val) ∧ ys.Sublist ws := by
  try dsimp only
  obtain ⟨ys,lo,hi,ho,hw,hlen,hmass,he,hsub⟩ := originalPrefix_cone_matrix_series N k j ε g
  refine ⟨ys,lo,hi,ho,hw,hlen,hmass,he,?_,hsub⟩
  intro t
  have h1 := matrixConjSeries_hasSum
    ((recursiveSuzukiGenerators (input N ε g) k).take j.val)
    ((recursiveSuzukiGenerators (input N ε g) k).getD j.val 0) t
  rw [he] at h1
  exact h1.unique (matrixConjSeries_hasSum _ _ t)

#print axioms coefficientExp_map
#print axioms coefficientWord_map
#print axioms matrixConjSeries
#print axioms sourceSeriesWord_eval
#print axioms sourceSeriesConjList_eval
#print axioms sourceSeriesConjList_coeff_eval
#print axioms originalPrefix_eval_list
#print axioms originalPrefix_eval_target
#print axioms originalPrefix_actual_index_bound
#print axioms originalPrefix_cone_matrix_series
#print axioms matrix_reverse_neg_word
#print axioms matrixConjSeries_norm_summable
#print axioms matrixConjSeries_hasSum
#print axioms originalPrefix_cone_actual
end TrotterNonquadraticResearch
