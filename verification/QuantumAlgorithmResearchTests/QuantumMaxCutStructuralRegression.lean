import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingNormSummation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.IncidentProjectorCompression
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SixPageBookAndDoubleRoofedNonagon
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.SixPageBookAndDoubleRoofedNonagon

-- Independent graph description: the spine and both six-edge stars.
private def expectedBook6Edges : Finset (Fin 8 × Fin 8) :=
  {(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7)}

example : Fintype.card Book6OrderedIdx = 704 := by
  simp [Book6OrderedIdx, QuantumAlgorithmResearch.QuantumMaxCutConstructive.BlockGraphAndSevenVertexApproximation.Book5MatchingIdx,
    QuantumAlgorithmResearch.QuantumMaxCutConstructive.BlockGraphAndSevenVertexApproximation.Book5OrderedIdx,
    QuantumAlgorithmResearch.QuantumMaxCutConstructive.SevenCycleUnconditionalAndSixVertex.Book4MatchingIdx,
    QuantumAlgorithmResearch.QuantumMaxCutConstructive.SevenCycleUnconditionalAndSixVertex.Book4OrderedIdx]
example : Fintype.card Book6MatchingIdx = 1408 := by
  simp [Book6OrderedIdx, Book6MatchingIdx, QuantumAlgorithmResearch.QuantumMaxCutConstructive.BlockGraphAndSevenVertexApproximation.Book5MatchingIdx,
    QuantumAlgorithmResearch.QuantumMaxCutConstructive.BlockGraphAndSevenVertexApproximation.Book5OrderedIdx,
    QuantumAlgorithmResearch.QuantumMaxCutConstructive.SevenCycleUnconditionalAndSixVertex.Book4MatchingIdx,
    QuantumAlgorithmResearch.QuantumMaxCutConstructive.SevenCycleUnconditionalAndSixVertex.Book4OrderedIdx]

example : Function.Injective (fun e : Fin 13 =>
    (book6Src (0 : Fin 8) 1 2 3 4 5 6 7 e,
      book6Dst (0 : Fin 8) 1 2 3 4 5 6 7 e)) := by decide

example : Finset.univ.image (fun e : Fin 13 =>
    (book6Src (0 : Fin 8) 1 2 3 4 5 6 7 e,
      book6Dst (0 : Fin 8) 1 2 3 4 5 6 7 e)) = expectedBook6Edges := by decide

example (m : Book6MatchingIdx) :
    ∀ e ∈ book6Cand (0 : Fin 8) 1 2 3 4 5 6 7 m, e ∈ expectedBook6Edges := by
  rcases m with ⟨r6, ⟨⟨r5, ⟨⟨r4, j⟩, b5⟩⟩, b6⟩⟩
  cases r6 <;> cases r5 <;> fin_cases r4 <;> cases b5 <;> cases b6 <;>
    revert j <;> decide

-- Physical contraction consumes actual n-qubit vectors, with arbitrary spectators.
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState TriangleSpectralBound IncidentProjectorCompression

example {V : Type*} [DecidableEq V] [Fintype V]
    (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    embedTwoQubit u v qmcEdgeTerm * embedTwoQubit u w qmcEdgeTerm *
      embedTwoQubit u v qmcEdgeTerm = (1 / 4 : ℂ) • embedTwoQubit u v qmcEdgeTerm :=
  embedTwoQubit_qmcEdgeTerm_compress_shared u v w huv hvw huw

example {V : Type*} [DecidableEq V] [Fintype V]
    (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (ψ : (V → Fin 2) → ℂ) :
    (∑ x : V → Fin 2, Complex.normSq
      ((embedTwoQubit u v qmcEdgeTerm *ᵥ (embedTwoQubit u w qmcEdgeTerm *ᵥ ψ)) x)) =
      (1 / 4 : ℝ) * ∑ x : V → Fin 2,
        Complex.normSq ((embedTwoQubit u w qmcEdgeTerm *ᵥ ψ) x) :=
  incidentSingletProjectors_mulVec_normSq u v w huv hvw huw ψ

open MatchingNormSummation

-- Full literal cancellation type: the quantum local hypotheses remain to be supplied.
example {I : Type*} [Fintype I] [DecidableEq I]
    (Adj : I → I → Prop) [DecidableRel Adj]
    (hsymm : ∀ ⦃x y⦄, Adj x y → Adj y x) (hirr : ∀ e, ¬ Adj e e)
    (w a : I → ℝ) (hw : ∀ e, 0 ≤ w e) (eigenvalue B : ℝ)
    (hlocal : ∀ e,
      eigenvalue * a e ≤ (w e + (disjointWeight Adj w e + B - w e) / 2) * a e +
        (1 / 2 : ℝ) * (∑ f : I, if Adj e f then w f * a f else 0))
    (hpositive : 0 < ∑ e : I, w e * a e) :
    eigenvalue ≤ ((∑ e : I, w e) + B) / 2 :=
  bound_of_weighted_local_inequalities Adj hsymm hirr w a hw eigenvalue B hlocal hpositive
