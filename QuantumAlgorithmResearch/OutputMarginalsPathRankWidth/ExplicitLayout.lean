import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.PathMarginal
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-! Deterministic wire numbering and certificates from an explicit adjacency table. -/

namespace QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

open scoped BigOperators ComplexConjugate

/-- A labelled bipartite graph represented by its row-major Boolean adjacency table.
The input encoding includes an explicit vertex roster (or unary side lengths). -/
structure BipartiteTable (l r : ℕ) where
  adjacency : Fin (l * r) → Bool

namespace BipartiteTable

variable {l r : ℕ} (g : BipartiteTable l r)

/-- The set of present entries in the explicit table. -/
def edgeCodes : Finset (Fin (l * r)) := Finset.univ.filter fun i => g.adjacency i

/-- The underlying simple graph, in the coordinates used by the counting theorem. -/
def edges : Finset (Fin l × Fin r) :=
  Finset.univ.filter fun p => g.adjacency (finProdFinEquiv p)

/-- The forward edge numbering reads the sorted codes and the inverse finds their indices. -/
def edgeOrder : Fin g.edgeCodes.card ≃ g.edges :=
  (g.edgeCodes.orderIsoOfFin rfl).toEquiv.trans <|
    Equiv.subtypeEquiv finProdFinEquiv.symm fun i => by
      simp only [edgeCodes, edges, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply]

/-- The radix exponent and number of copies of each edge. -/
abbrev repeats : ℕ := l + r + 1

/-- The number of three-port blocks in the query. -/
abbrev blocks : ℕ := g.edgeCodes.card * repeats (l := l) (r := r)

/-- The number of physical wires in the query. -/
abbrev wires : ℕ := l + r + g.blocks * 3

/-- The semantic port of a generated query. -/
abbrev Port := HardPort g.edges (repeats (l := l) (r := r))

/-- Blocks are indexed first by edge number, then by copy number. -/
def blockOrder : Fin g.blocks ≃ g.edges × Fin (repeats (l := l) (r := r)) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr g.edgeOrder (Equiv.refl _))

/-- Row-major numbering within the repeated path blocks. -/
def blockPortOrder : Fin (g.blocks * 3) ≃ (g.edges × Fin (repeats (l := l) (r := r))) × Fin 3 :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr g.blockOrder (Equiv.refl _))

/-- Physical wire labels put all dedicated anchors first, then the block ports. -/
def portOrder : Fin g.wires ≃ g.Port :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr finSumFinEquiv.symm g.blockPortOrder).trans (Equiv.sumComm _ _)

/-- The physical label of a dedicated wire is the corresponding prefix position. -/
theorem portOrder_anchor (v : Fin l ⊕ Fin r) :
    g.portOrder.symm (.inr v) = (finSumFinEquiv v).castAdd (g.blocks * 3) := by
  rfl

/-- The group's dedicated anchor followed by its non-anchor ports in physical order. -/
def group (v : Fin l ⊕ Fin r) : List g.Port :=
  Sum.inr v :: ((List.ofFn fun i => Sum.inl (g.blockPortOrder i)).filter
    fun p : g.Port => decide (portOwner p = v))

/-- The group lists contain precisely the ports owned by their specified vertex. -/
theorem mem_group (v : Fin l ⊕ Fin r) (p : g.Port) :
    p ∈ g.group v ↔ portOwner p = v := by
  cases p with
  | inl b =>
    have hb : Sum.inl b ∈ (List.ofFn fun i => (Sum.inl (g.blockPortOrder i) : g.Port)) := by
      rw [List.mem_ofFn]
      exact ⟨g.blockPortOrder.symm b, by simp⟩
    simp [group, hb]
  | inr u =>
    have hu : Sum.inr u ∉ (List.ofFn fun i => (Sum.inl (g.blockPortOrder i) : g.Port)) := by
      simp [List.mem_ofFn]
    simp [group, hu, portOwner]

/-- Neither the anchor nor any of the enumerated block ports is repeated within a group. -/
theorem group_nodup (v : Fin l ⊕ Fin r) : (g.group v).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · simp [List.mem_ofFn]
  · exact List.Nodup.filter _ (List.nodup_ofFn_ofInjective
      (fun _ _ h => g.blockPortOrder.injective (Sum.inl.inj h)))

/-- The number of non-anchor wires owned by a vertex, computed by filtering the port table. -/
def tail (v : Fin l ⊕ Fin r) : ℕ := (g.group v).length - 1

/-- Every group has its dedicated wire in addition to its tail. -/
theorem tail_succ (v : Fin l ⊕ Fin r) : g.tail v + 1 = (g.group v).length := by
  simp [tail, group]

/-- Read a fibre from its list and invert it by finding the port in the same list. -/
def fibreOrder (v : Fin l ⊕ Fin r) : Fin (g.tail v + 1) ≃ {p : g.Port // portOwner p = v} :=
  (finCongr (g.tail_succ v)).trans <|
    ((g.group_nodup v).getEquiv (g.group v)).trans (Equiv.subtypeEquivRight (g.mem_group v))

/-- A computable equivalence from the ordered chains to semantic ports. -/
def layout : GroupPort g.tail ≃ g.Port :=
  (Equiv.sigmaCongrRight g.fibreOrder).trans (Equiv.sigmaFiberEquiv portOwner)

/-- The explicitly generated equivalence preserves owners. -/
theorem layout_owner (i : GroupPort g.tail) : portOwner (g.layout i) = i.1 :=
  (g.fibreOrder i.1 i.2).property

/-- The first element of the generated chain is its dedicated wire. -/
theorem layout_anchor (v : Fin l ⊕ Fin r) : g.layout ⟨v, 0⟩ = .inr v := by
  rfl

/-- The decomposition uses the same blocks and anchors as the physical wire enumeration. -/
def tree : CutTree g.Port :=
  forestTree (List.ofFn g.blockOrder) (List.ofFn (fun i => finSumFinEquiv.symm i))

/-- The generated decomposition covers every wire once and certifies width one for a nonempty graph. -/
theorem tree_certificate :
    g.tree.leaves.toFinset = Finset.univ ∧ g.tree.leaves.Nodup ∧
      (∀ s ∈ g.tree.cuts, cutRank forestAdj s ≤ 1) ∧
      (g.edges.Nonempty → ∃ s ∈ g.tree.cuts, cutRank forestAdj s = 1) := by
  let bs := List.ofFn g.blockOrder
  let vs := List.ofFn (fun i => (finSumFinEquiv.symm i : Fin l ⊕ Fin r))
  have hb (p : g.edges × Fin (repeats (l := l) (r := r))) : p ∈ bs := by
    rw [List.mem_ofFn]
    exact ⟨g.blockOrder.symm p, g.blockOrder.apply_symm_apply p⟩
  have hv (v : Fin l ⊕ Fin r) : v ∈ vs := by
    rw [List.mem_ofFn]
    exact ⟨finSumFinEquiv v, finSumFinEquiv.symm_apply_apply v⟩
  have hbs : bs.length = Fintype.card (g.edges × Fin (repeats (l := l) (r := r))) :=
    List.length_ofFn.trans (by simpa using Fintype.card_congr g.blockOrder)
  have hvs : vs.length = Fintype.card (Fin l ⊕ Fin r) := by simp [vs]
  obtain ⟨hc, hn⟩ := forestTree_valid bs vs hb hv hbs hvs
  refine ⟨hc, hn, forestTree_width_le_one bs vs, ?_⟩
  rintro ⟨e, he⟩
  exact forestTree_has_rank_one bs vs (⟨e, he⟩, 0) (hb _)

/-- The Born marginal on the generated owner-preserving layout. -/
noncomputable def gateProbability : ℂ :=
  ∑ u : Bits (Σ v : Fin l ⊕ Fin r, Fin (g.tail v)),
    gateAmplitude g.layout forestPhase 0 u * conj (gateAmplitude g.layout forestPhase 0 u)

/-- The generated layout and the original counting layout have the same zero-prefix probability. -/
theorem gateProbability_eq :
    g.gateProbability = hardPrefixProbability g.edges (repeats (l := l) (r := r)) := by
  rw [hardPrefixProbability_correct, ← layoutPrefixProbability_correct g.layout g.layout_owner]
  simp only [gateProbability, gateAmplitude_shared, prefixProbability, layoutObs, layoutUnobs,
    AddMonoidHom.comp_apply]

end BipartiteTable

end QuantumAlgorithmResearch.OutputMarginalsPathRankWidth
