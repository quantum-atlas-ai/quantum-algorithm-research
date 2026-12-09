import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticPrefixCore
import Qatlib.Concepts.TrotterFormula.GeneralOrder.TrotterPrefixCounting
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Unaggregated weighted composition and prefix sums. The functional sees
each original position word before any matrix-valued terms are added. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators

def taggedConjTermSum {N : ℕ} (xs : List (TaggedStage N)) (B : TaggedStage N)
    (p : ℕ) (f : List (TaggedStage N) → ℝ) : ℝ :=
  ∑ q : ↥(pfCompositions xs.length p),
    (∏ i, ((q.val i).factorial : ℝ))⁻¹ * f (B :: compositionTagWord xs q.val)

def taggedPrefixTermSum {N : ℕ} (xs : List (TaggedStage N))
    (p : ℕ) (f : List (TaggedStage N) → ℝ) : ℝ :=
  ∑ j : Fin xs.length, taggedConjTermSum (xs.take j.val) (xs.get j) p f

private theorem inverse_factorial_weight_nonneg {s : ℕ} (q : Fin s → ℕ) :
    (0 : ℝ) ≤ (∏ i, ((q i).factorial : ℝ))⁻¹ :=
  inv_nonneg.mpr (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))

theorem taggedConjTermSum_nonneg {N : ℕ} (xs : List (TaggedStage N))
    (B : TaggedStage N) (p : ℕ) (f : List (TaggedStage N) → ℝ)
    (hf : ∀ ys, 0 ≤ f ys) : 0 ≤ taggedConjTermSum xs B p f := by
  apply Finset.sum_nonneg
  intro q _
  exact mul_nonneg (inverse_factorial_weight_nonneg q.val) (hf _)

theorem taggedPrefixTermSum_nonneg {N : ℕ} (xs : List (TaggedStage N))
    (p : ℕ) (f : List (TaggedStage N) → ℝ) (hf : ∀ ys, 0 ≤ f ys) :
    0 ≤ taggedPrefixTermSum xs p f := by
  apply Finset.sum_nonneg
  intro j _
  exact taggedConjTermSum_nonneg _ _ p f hf

theorem taggedConjTermSum_mono {N : ℕ} (xs : List (TaggedStage N))
    (B : TaggedStage N) (p : ℕ) (f g : List (TaggedStage N) → ℝ)
    (hfg : ∀ ys, f ys ≤ g ys) :
    taggedConjTermSum xs B p f ≤ taggedConjTermSum xs B p g := by
  apply Finset.sum_le_sum
  intro q _
  exact mul_le_mul_of_nonneg_left (hfg _) (inverse_factorial_weight_nonneg q.val)

theorem taggedPrefixTermSum_mono {N : ℕ} (xs : List (TaggedStage N))
    (p : ℕ) (f g : List (TaggedStage N) → ℝ) (hfg : ∀ ys, f ys ≤ g ys) :
    taggedPrefixTermSum xs p f ≤ taggedPrefixTermSum xs p g := by
  apply Finset.sum_le_sum
  intro j _
  exact taggedConjTermSum_mono _ _ p f g hfg

theorem taggedConjTermSum_add {N : ℕ} (xs : List (TaggedStage N))
    (B : TaggedStage N) (p : ℕ) (f g : List (TaggedStage N) → ℝ) :
    taggedConjTermSum xs B p (fun ys => f ys + g ys) =
      taggedConjTermSum xs B p f + taggedConjTermSum xs B p g := by
  simp only [taggedConjTermSum, mul_add, Finset.sum_add_distrib]

theorem taggedPrefixTermSum_add {N : ℕ} (xs : List (TaggedStage N))
    (p : ℕ) (f g : List (TaggedStage N) → ℝ) :
    taggedPrefixTermSum xs p (fun ys => f ys + g ys) =
      taggedPrefixTermSum xs p f + taggedPrefixTermSum xs p g := by
  simp only [taggedPrefixTermSum, taggedConjTermSum_add, Finset.sum_add_distrib]

theorem taggedConjTermSum_const_mul {N : ℕ} (xs : List (TaggedStage N))
    (B : TaggedStage N) (p : ℕ) (c : ℝ) (f : List (TaggedStage N) → ℝ) :
    taggedConjTermSum xs B p (fun ys => c * f ys) = c * taggedConjTermSum xs B p f := by
  unfold taggedConjTermSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem taggedPrefixTermSum_const_mul {N : ℕ} (xs : List (TaggedStage N))
    (p : ℕ) (c : ℝ) (f : List (TaggedStage N) → ℝ) :
    taggedPrefixTermSum xs p (fun ys => c * f ys) = c * taggedPrefixTermSum xs p f := by
  simp only [taggedPrefixTermSum, taggedConjTermSum_const_mul, Finset.mul_sum]

@[simp] theorem taggedConjTermSum_zero {N : ℕ} (xs : List (TaggedStage N))
    (B : TaggedStage N) (p : ℕ) : taggedConjTermSum xs B p (fun _ => 0) = 0 := by
  simp only [taggedConjTermSum, mul_zero, Finset.sum_const_zero]

@[simp] theorem taggedPrefixTermSum_zero {N : ℕ} (xs : List (TaggedStage N))
    (p : ℕ) : taggedPrefixTermSum xs p (fun _ => 0) = 0 := by
  simp only [taggedPrefixTermSum, taggedConjTermSum_zero, Finset.sum_const_zero]

theorem taggedConjTermSum_le_tuples {N : ℕ} (xs : List (TaggedStage N))
    (B : TaggedStage N) (p : ℕ) (f : List (TaggedStage N) → ℝ)
    (hf : ∀ ys, 0 ≤ f ys) :
    taggedConjTermSum xs B p f ≤
      ∑ v : Fin p → Fin xs.length, f (B :: List.ofFn (fun i => xs.get (v i))) := by
  have h := composition_weighted_sum_le_tuples xs.length p
    (fun v => f (B :: List.ofFn (fun i => xs.get (v i)))) (fun _ => hf _)
  simpa only [taggedConjTermSum, compositionTuple_map_get] using h

/-- Both injections concern original positions. This includes zero order
and empty source lists, without assuming values at distinct positions differ. -/
theorem taggedPrefixTermSum_le_tuples {N : ℕ} (xs : List (TaggedStage N))
    (p : ℕ) (f : List (TaggedStage N) → ℝ) (hf : ∀ ys, 0 ≤ f ys) :
    taggedPrefixTermSum xs p f ≤
      ∑ v : Fin (p+1) → Fin xs.length, f (List.ofFn (fun i => xs.get (v i))) := by
  let F := fun v : Fin (p+1) → Fin xs.length => f (List.ofFn (fun i => xs.get (v i)))
  have hj (j : Fin xs.length) :
      taggedConjTermSum (xs.take j.val) (xs.get j) p f ≤
        ∑ v : Fin p → Fin j.val, F (pfPrefixTuple j v) := by
    have hlen : (xs.take j.val).length = j.val := by
      rw [List.length_take, Nat.min_eq_left j.isLt.le]
    let e : (Fin p → Fin (xs.take j.val).length) ≃ (Fin p → Fin j.val) :=
      Equiv.arrowCongr (Equiv.refl _) (finCongr hlen)
    have hsum :
        (∑ v : Fin p → Fin (xs.take j.val).length,
          f (xs.get j :: List.ofFn (fun i => (xs.take j.val).get (v i)))) =
        ∑ v : Fin p → Fin j.val, F (pfPrefixTuple j v) := by
      apply Fintype.sum_equiv e
      intro v
      apply congrArg f
      change xs.get j :: List.ofFn (fun i => (xs.take j.val).get (v i)) =
        List.ofFn (fun i => xs.get (pfPrefixTuple j (e v) i))
      have hzero : pfPrefixTuple j (e v) 0 = j := by simp [pfPrefixTuple]
      rw [List.ofFn_succ, hzero]
      apply congrArg (List.cons (xs.get j))
      apply congrArg List.ofFn
      funext i
      have hi : ¬ i.succ.val = 0 := by simp
      simp only [pfPrefixTuple, dif_neg hi]
      simp only [List.get_eq_getElem, List.getElem_take]
      simp [e, Equiv.arrowCongr]
    exact (taggedConjTermSum_le_tuples _ _ p f hf).trans_eq hsum
  calc
    _ ≤ ∑ j : Fin xs.length, ∑ v : Fin p → Fin j.val, F (pfPrefixTuple j v) :=
      Finset.sum_le_sum (fun j _ => hj j)
    _ ≤ ∑ v : Fin (p+1) → Fin xs.length, F v :=
      pfPrefixTuple_sum_le p xs.length F (fun _ => hf _)

#print axioms taggedConjTermSum
#print axioms taggedPrefixTermSum
#print axioms taggedConjTermSum_nonneg
#print axioms taggedPrefixTermSum_nonneg
#print axioms taggedConjTermSum_mono
#print axioms taggedPrefixTermSum_mono
#print axioms taggedConjTermSum_add
#print axioms taggedPrefixTermSum_add
#print axioms taggedConjTermSum_const_mul
#print axioms taggedPrefixTermSum_const_mul
#print axioms taggedConjTermSum_zero
#print axioms taggedPrefixTermSum_zero
#print axioms taggedConjTermSum_le_tuples
#print axioms taggedPrefixTermSum_le_tuples
end TrotterNonquadraticResearch
