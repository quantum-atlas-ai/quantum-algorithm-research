import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.ExactWidthZero
import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.Gates

/-!

Combined contracts with the original path interaction graph and exact output encoding.
-/

namespace QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

open scoped BigOperators ComplexConjugate

/-- The original path phase with a coefficient-four term for each unordered adjacency edge. -/
noncomputable def quadraticPathPhase {m : ℕ}
    (adj : Fin m → Fin m → Bool) (a : Fin m → Fin 8) (global : ℂ) (x : Bits (Fin m)) : ℂ :=
  edgelessPhase a global x *
    ∏ i, ∏ j, if i < j ∧ adj i j = true then czEntry (x i) (x j) else 1

/-- Width-zero singleton cuts imply the exact arithmetic evaluator applies to the original quadratic phase. -/
theorem widthZeroPathMarginal {m r : ℕ} (adj : Fin m → Fin m → Bool)
    (loopless : ∀ i, adj i i = false) (widthZero : ∀ i, cutRank adj {i} = 0)
    (a : Fin m → Fin 8) (obs : Fin r → SparseRow (Fin m)) (unobs : List (SparseRow (Fin m)))
    (v : Bits (Fin r)) (global κ : ℂ) (hg : global * conj global = 1)
    (hnormalized : prefixProbability (sparseMap (Fin.elim0 : Fin 0 → SparseRow (Fin m)))
      (sparseMap (unobs ++ List.ofFn obs).get) (quadraticPathPhase adj a global) κ 0 = 1) :
    embedQsqrt2 (widthZeroPrefixExact a obs unobs v) =
      prefixProbability (sparseMap obs) (sparseMap unobs.get) (quadraticPathPhase adj a global) κ v := by
  have h := edgeless_of_singleton_cutRank_zero adj loopless widthZero
  have hphase : quadraticPathPhase adj a global = edgelessPhase a global := by
    funext x
    simp [quadraticPathPhase, h]
  rw [hphase] at hnormalized ⊢
  exact widthZeroPrefixExact_correct a obs unobs v global κ hg hnormalized

/-- An oracle answer in the standard two-coordinate format gives the independent-set count. -/
theorem hardPrefixCoordinates_decodes {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (E : Finset (L × R)) (answer : Qsqrt2)
    (hanswer : embedQsqrt2 answer = hardPrefixProbability E (Fintype.card L + Fintype.card R + 1)) :
    answer.im = 0 ∧
    decodeHardQuery (Fintype.card L + Fintype.card R) E.card answer.re =
      (independentVertexSets E).card := by
  let p := reducedProbability E (Fintype.card L + Fintype.card R + 1)
  have hcoord : answer = ⟨p, 0⟩ := by
    apply embedQsqrt2.injective
    rw [hanswer, hardPrefixProbability_correct, embedQsqrt2_apply]
    simp [p]
  rw [hcoord]
  exact ⟨rfl, (decodeHardQuery_correct E).trans (independentAssignments_card E)⟩

end QuantumAlgorithmResearch.OutputMarginalsPathRankWidth
