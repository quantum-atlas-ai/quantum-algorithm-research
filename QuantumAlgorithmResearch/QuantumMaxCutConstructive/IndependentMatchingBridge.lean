import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SimpleGraphProjectorGeometry
set_option backward.isDefEq.respectTransparency false
/-!
# Independent edge sets as physical matchings

A finite set of nonconflicting indexed edges gives a list whose endpoints are
all distinct, hence a valid matching for the existing global-state construction.
For simple indexed edges, list membership is exactly membership of the original
edge index, and no reversed edge occurs. The weighted indicator sum therefore
agrees with the weight of the finite edge set, including empty and zero-weight
cases. This finite representation does not assert an efficient matching solver.
-/

set_option autoImplicit false

open scoped BigOperators
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState SimpleGraphProjectorGeometry

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.IndependentMatchingBridge

/-- A finite collection of indexed edges with no pairwise endpoint conflict. -/
def IndependentEdges {E V : Type*} (src dst : E → V) (S : Finset E) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ¬ EdgeAdjacent src dst e f

/-- Turn a finite edge set into the oriented list consumed by the physical
matching-state API. Validity is supplied separately by independence. -/
noncomputable def edgeSetMatching {E V : Type*}
    (src dst : E → V) (S : Finset E) : List (V × V) :=
  S.toList.map (fun e => (src e, dst e))

@[simp]
theorem independentEdges_empty {E V : Type*} (src dst : E → V) :
    IndependentEdges src dst ∅ := by
  simp [IndependentEdges]

@[simp]
theorem edgeSetMatching_empty {E V : Type*} (src dst : E → V) :
    edgeSetMatching src dst ∅ = [] := by
  simp [edgeSetMatching]

private theorem not_mem_matchingVertices_map
    {E V : Type*} (src dst : E → V) (u : V) (L : List E)
    (hs : ∀ f ∈ L, u ≠ src f) (hd : ∀ f ∈ L, u ≠ dst f) :
    u ∉ matchingVertices (L.map (fun e => (src e, dst e))) := by
  intro hu
  unfold matchingVertices at hu
  rcases List.mem_flatMap.mp hu with ⟨p, hp, hup⟩
  rcases List.mem_map.mp hp with ⟨f, hf, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hup
  exact hup.elim (hs f hf) (hd f hf)

private theorem isValidMatching_map_of_independent
    {E V : Type*} (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (L : List E) (hL : L.Nodup)
    (hind : ∀ e ∈ L, ∀ f ∈ L, e ≠ f → ¬ EdgeAdjacent src dst e f) :
    IsValidMatching (L.map (fun e => (src e, dst e))) := by
  induction L with
  | nil => simp [IsValidMatching, matchingVertices]
  | cons e L ih =>
      rcases List.nodup_cons.mp hL with ⟨heL, hL⟩
      have hef : ∀ f ∈ L, e ≠ f := by
        intro f hf h
        subst f
        exact heL hf
      have hconf : ∀ f ∈ L, ¬ EdgeAdjacent src dst e f := by
        intro f hf
        exact hind e List.mem_cons_self f (List.mem_cons_of_mem _ hf) (hef f hf)
      have hends : ∀ f ∈ L,
          src e ≠ src f ∧ src e ≠ dst f ∧ dst e ≠ src f ∧ dst e ≠ dst f := by
        intro f hf
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact fun h => hconf f hf ⟨hef f hf, Or.inl h⟩
        · exact fun h => hconf f hf ⟨hef f hf, Or.inr (Or.inl h)⟩
        · exact fun h => hconf f hf ⟨hef f hf, Or.inr (Or.inr (Or.inl h))⟩
        · exact fun h => hconf f hf ⟨hef f hf, Or.inr (Or.inr (Or.inr h))⟩
      change IsValidMatching ((src e, dst e) :: L.map (fun f => (src f, dst f)))
      refine isValidMatching_cons_iff.mpr ⟨hne e, ?_, ?_, ?_⟩
      · exact not_mem_matchingVertices_map src dst (src e) L
          (fun f hf => (hends f hf).1) (fun f hf => (hends f hf).2.1)
      · exact not_mem_matchingVertices_map src dst (dst e) L
          (fun f hf => (hends f hf).2.2.1) (fun f hf => (hends f hf).2.2.2)
      · apply ih hL
        intro f hf g hg hfg
        exact hind f (List.mem_cons_of_mem _ hf) g (List.mem_cons_of_mem _ hg) hfg

/-- Independent loop-free edge indices yield a genuine vertex-disjoint
matching. Unoriented endpoint injectivity is not needed for this direction. -/
theorem edgeSetMatching_isValid
    {E V : Type*} (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (S : Finset E) (hS : IndependentEdges src dst S) :
    IsValidMatching (edgeSetMatching src dst S) := by
  apply isValidMatching_map_of_independent src dst hne S.toList (Finset.nodup_toList S)
  intro e he f hf hef
  exact hS e (Finset.mem_toList.mp he) f (Finset.mem_toList.mp hf) hef

/-- In a simple indexed graph, oriented edge membership in the matching list
is exactly membership in the original finite edge set. -/
theorem mem_edgeSetMatching_iff
    {E V : Type*} (src dst : E → V)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (S : Finset E) (e : E) :
    (src e, dst e) ∈ edgeSetMatching src dst S ↔ e ∈ S := by
  unfold edgeSetMatching
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨f, hf, hpair⟩
    have hfe : f = e := hsimple f e
      (Or.inl ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩)
    subst f
    exact Finset.mem_toList.mp hf
  · intro he
    exact List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩

/-- The list orientation is consistent with every indexed graph edge. -/
theorem reverse_not_mem_edgeSetMatching
    {E V : Type*} (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (S : Finset E) (e : E) :
    (dst e, src e) ∉ edgeSetMatching src dst S := by
  intro h
  unfold edgeSetMatching at h
  rcases List.mem_map.mp h with ⟨f, _hf, hpair⟩
  have hfe : f = e := hsimple f e
    (Or.inr ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩)
  subst f
  exact hne e (congrArg Prod.fst hpair)

/-- The existing edge indicator has the exact independent-set semantics. -/
theorem edgeSetMatching_indicator
    {E V : Type*} [DecidableEq E] [DecidableEq V] (src dst : E → V)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (S : Finset E) (e : E) :
    (if (src e, dst e) ∈ edgeSetMatching src dst S then (1 : ℝ) else 0) =
      if e ∈ S then 1 else 0 := by
  simp only [mem_edgeSetMatching_iff src dst hsimple S e]

/-- Exact weight preservation; there is no positivity or nonempty-set premise. -/
theorem edgeSetMatching_weight
    {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (src dst : E → V)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (w : E → ℝ) (S : Finset E) :
    (∑ e : E, w e * (if (src e, dst e) ∈ edgeSetMatching src dst S then 1 else 0)) =
      ∑ e ∈ S, w e := by
  simp_rw [edgeSetMatching_indicator src dst hsimple S]
  simp [mul_ite]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.IndependentMatchingBridge
