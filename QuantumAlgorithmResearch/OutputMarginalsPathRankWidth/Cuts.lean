import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Dedup

/-! Rank certificates for the concrete forest of three-vertex phase blocks. -/

namespace QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

/-- The binary matrix of crossing edges on a cut. -/
def cutMatrix {V : Type*} (adj : V → V → Bool) (s : Finset V) :
    Matrix {i : V // i ∈ s} {i : V // i ∉ s} (ZMod 2) :=
  fun i j => if adj i.val j.val then 1 else 0

/-- The rank over the binary field of the crossing adjacency matrix. -/
noncomputable def cutRank {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (s : Finset V) : ℕ :=
  (cutMatrix adj s).rank

/-- A nonzero binary cut matrix has positive rank. -/
theorem cutRank_pos_of_edge {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (s : Finset V) {i j : V} (hi : i ∈ s) (hj : j ∉ s)
    (he : adj i j = true) : 0 < cutRank adj s := by
  let A := cutMatrix adj s
  have hn : A.col ⟨j, hj⟩ ≠ 0 := by
    intro hz
    have hh := congrFun hz (⟨i, hi⟩ : {i // i ∈ s})
    simp [A, Matrix.col, cutMatrix, he] at hh
  rw [cutRank, Matrix.rank_eq_finrank_span_cols]
  rw [Module.finrank_pos_iff_of_free]
  exact nontrivial_of_ne ⟨A.col ⟨j, hj⟩, Submodule.subset_span (Set.mem_range_self _)⟩ 0
    (fun h => hn (congrArg Subtype.val h))

/-- A singleton cut detects every incident edge. -/
theorem edgeless_of_singleton_cutRank_zero {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (loopless : ∀ i, adj i i = false)
    (h : ∀ i, cutRank adj {i} = 0) :
    ∀ i j, adj i j = false := by
  intro i j
  by_cases hij : j = i
  · simpa [hij] using loopless i
  · cases he : adj i j
    · rfl
    · have hp := cutRank_pos_of_edge adj {i} (i := i) (j := j) (by simp) (by simpa) he
      rw [h] at hp
      exact False.elim (Nat.lt_irrefl 0 hp)

/-- If all crossing edges are incident to one vertex, the cut has rank at most one. -/
theorem cutRank_le_one_of_center {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (s : Finset V) (c : V)
    (h : ∀ i ∈ s, ∀ j ∉ s, adj i j = true → i = c ∨ j = c) :
    cutRank adj s ≤ 1 := by
  classical
  unfold cutRank
  by_cases hc : c ∈ s
  · let rows : Finset ↥s := {⟨c, hc⟩}
    have hrow : Function.support (cutMatrix adj s).row ⊆ ↑rows := by
      intro i hi
      by_contra! hn
      apply hi
      ext j
      change (if adj i.val j.val then 1 else 0 : ZMod 2) = 0
      cases he : adj i.val j.val
      · rfl
      · exact False.elim ((h i.val i.property j.val j.property he).elim
          (fun e => hn (Finset.mem_singleton.mpr (Subtype.ext e)))
          (fun e => j.property (e ▸ hc)))
    simpa [rows] using (cutMatrix adj s).rank_le_card_of_support_subset rows hrow
  · rw [← Matrix.rank_transpose (cutMatrix adj s)]
    let rows : Finset {j : V // j ∉ s} := {⟨c, hc⟩}
    have hrow : Function.support (cutMatrix adj s).transpose.row ⊆ ↑rows := by
      intro j hj
      by_contra! hn
      apply hj
      ext i
      change (if adj i.val j.val then 1 else 0 : ZMod 2) = 0
      cases he : adj i.val j.val
      · rfl
      · exact False.elim ((h i.val i.property j.val j.property he).elim
          (fun e => hc (e ▸ i.property))
          (fun e => hn (Finset.mem_singleton.mpr (Subtype.ext e))))
    simpa [rows] using (cutMatrix adj s).transpose.rank_le_card_of_support_subset rows hrow

/-- Ports of disjoint path blocks, together with isolated ports. -/
abbrev ForestPort (B I : Type*) := (B × Fin 3) ⊕ I

/-- Edges join the center to the two outer ports of the same block. -/
def forestAdj {B I : Type*} [DecidableEq B] : ForestPort B I → ForestPort B I → Bool
  | .inl (b, i), .inl (c, j) => decide (b = c ∧ ((i = 1 ∧ j ≠ 1) ∨ (i ≠ 1 ∧ j = 1)))
  | _, _ => false

/-- A cut is either a union of whole blocks, or lies entirely inside a single block. -/
def BlockCut {B I : Type*} (s : Finset (ForestPort B I)) : Prop :=
  (∀ b : B, ∀ i j : Fin 3, Sum.inl (b, i) ∈ s ↔ Sum.inl (b, j) ∈ s) ∨
  ∃ b : B, ∀ p ∈ s, ∃ i : Fin 3, p = Sum.inl (b, i)

/-- Every permitted block cut has rank at most one. -/
theorem forest_cutRank_le_one {B I : Type*} [Fintype B] [Fintype I]
    [DecidableEq B] [DecidableEq I] (s : Finset (ForestPort B I)) (hs : BlockCut s) :
    cutRank forestAdj s ≤ 1 := by
  have edge {p q : ForestPort B I} (h : forestAdj p q = true) :
      ∃ b : B, ∃ i j : Fin 3, p = Sum.inl (b, i) ∧ q = Sum.inl (b, j) ∧
        (i = 1 ∨ j = 1) := by
    cases p with
    | inr p => cases q <;> simp [forestAdj] at h
    | inl p =>
      cases q with
      | inr q => simp [forestAdj] at h
      | inl q =>
        obtain ⟨b, i⟩ := p
        obtain ⟨c, j⟩ := q
        simp only [forestAdj, decide_eq_true_eq] at h
        obtain ⟨rfl, hij⟩ := h
        exact ⟨b, i, j, rfl, rfl, hij.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩
  rcases hs with hwhole | ⟨b, hb⟩
  · have hz : cutMatrix forestAdj s = 0 := by
      ext i j
      have he : forestAdj i.val j.val = false := by
        cases hh : forestAdj i.val j.val
        · rfl
        · obtain ⟨c, x, y, hx, hy, _⟩ := edge hh
          exact False.elim (j.property (hy ▸ ((hwhole c x y).mp (hx ▸ i.property))))
      simp [cutMatrix, he]
    simp [cutRank, hz]
  · apply cutRank_le_one_of_center forestAdj s (.inl (b, 1))
    intro p hp q _ he
    obtain ⟨i, rfl⟩ := hb p hp
    obtain ⟨c, x, y, hp, rfl, hx | hy⟩ := edge he
    all_goals
      have heq : (b, i) = (c, x) := Sum.inl.inj hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · exact Or.inl (by rw [hx])
    · exact Or.inr (by rw [hy])

/-- A rooted binary leaf tree, with an empty tree for the empty instance. -/
inductive CutTree (V : Type*)
  | empty
  | leaf (v : V)
  | join (left right : CutTree V)

/-- Cut tree leaf order, retaining multiplicities for checking the certificate. -/
def CutTree.leaves {V : Type*} : CutTree V → List V
  | .empty => []
  | .leaf v => [v]
  | .join l r => l.leaves ++ r.leaves

/-- Each tree edge cuts off the leaves of a subtree. Including the root adds a zero cut. -/
def CutTree.cuts {V : Type*} [DecidableEq V] : CutTree V → List (Finset V)
  | .empty => []
  | .leaf v => [{v}]
  | .join l r => (l.leaves ++ r.leaves).toFinset :: (l.cuts ++ r.cuts)

/-- Every leaf occurs as a singleton cut. -/
theorem CutTree.singleton_mem_cuts {V : Type*} [DecidableEq V] (t : CutTree V)
    {v : V} (hv : v ∈ t.leaves) : {v} ∈ t.cuts := by
  induction t with
  | empty => simp [CutTree.leaves] at hv
  | leaf w => simp_all [CutTree.leaves, CutTree.cuts]
  | join l r hl hr =>
    rcases List.mem_append.mp hv with h | h
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hl h))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hr h))

/-- The three leaves of a phase block are attached together, in order. -/
def pathBlockTree {B I : Type*} (b : B) : CutTree (ForestPort B I) :=
  .join (.leaf (.inl (b, 0))) (.join (.leaf (.inl (b, 1))) (.leaf (.inl (b, 2))))

/-- An isolated wire is a single leaf. -/
def isolatedTree {B I : Type*} : List I → CutTree (ForestPort B I)
  | [] => .empty
  | [i] => .leaf (.inr i)
  | i :: j :: rest => .join (.leaf (.inr i)) (isolatedTree (j :: rest))

/-- Attach each intact phase block to the remaining decomposition. -/
def forestTree {B I : Type*} : List B → List I → CutTree (ForestPort B I)
  | [], is => isolatedTree is
  | [b], [] => pathBlockTree b
  | b :: bs, is => .join (pathBlockTree b) (forestTree bs is)

/-- The constructed tree contains each path port exactly when its block is listed. -/
theorem forestTree_mem_path {B I : Type*} (bs : List B) (is : List I) (b : B) (i : Fin 3) :
    Sum.inl (b, i) ∈ (forestTree bs is).leaves ↔ b ∈ bs := by
  have iso (is : List I) : Sum.inl (b, i) ∉ (isolatedTree is).leaves := by
    induction is with
    | nil => simp [isolatedTree, CutTree.leaves]
    | cons j js ih => cases js <;> simp_all [isolatedTree, CutTree.leaves]
  have block (c : B) : Sum.inl (b, i) ∈ (pathBlockTree (I := I) c).leaves ↔ b = c := by
    fin_cases i <;> simp [pathBlockTree, CutTree.leaves]
  induction bs generalizing is with
  | nil => simp [forestTree, iso]
  | cons c cs ih =>
    cases cs with
    | nil =>
      cases is with
      | nil => simpa only [forestTree, List.mem_singleton] using block c
      | cons j js =>
        rw [show forestTree [c] (j :: js) =
          .join (pathBlockTree c) (forestTree [] (j :: js)) from rfl,
          CutTree.leaves, List.mem_append, List.mem_cons]
        exact or_congr (block c) (ih (j :: js))
    | cons j js =>
      rw [show forestTree (c :: j :: js) is =
        .join (pathBlockTree c) (forestTree (j :: js) is) from rfl,
        CutTree.leaves, List.mem_append, List.mem_cons]
      exact or_congr (block c) (ih is)

/-- The constructed tree contains an isolated port exactly when it is listed. -/
theorem forestTree_mem_isolated {B I : Type*} (bs : List B) (is : List I) (p : I) :
    (Sum.inr p : ForestPort B I) ∈ (forestTree bs is).leaves ↔ p ∈ is := by
  have iso (js : List I) :
      (Sum.inr p : ForestPort B I) ∈ (isolatedTree js).leaves ↔ p ∈ js := by
    induction js with
    | nil => simp [isolatedTree, CutTree.leaves]
    | cons j js ih =>
      cases js with
      | nil => simp [isolatedTree, CutTree.leaves]
      | cons k ks =>
        rw [show (isolatedTree (B := B) (j :: k :: ks)) =
          .join (.leaf (.inr j)) (isolatedTree (k :: ks)) from rfl,
          CutTree.leaves, List.mem_append, List.mem_cons]
        exact or_congr (by simp [CutTree.leaves]) ih
  induction bs generalizing is with
  | nil => exact iso is
  | cons b bs ih =>
    have hblock : (Sum.inr p : ForestPort B I) ∉ (pathBlockTree b).leaves := by
      simp [pathBlockTree, CutTree.leaves]
    cases bs with
    | nil =>
      cases is with
      | nil => simp [forestTree, hblock]
      | cons j js =>
        rw [show forestTree [b] (j :: js) =
          .join (pathBlockTree b) (forestTree [] (j :: js)) from rfl,
          CutTree.leaves, List.mem_append]
        exact (or_iff_right hblock).trans (ih (j :: js))
    | cons c cs =>
      rw [show forestTree (b :: c :: cs) is =
        .join (pathBlockTree b) (forestTree (c :: cs) is) from rfl,
        CutTree.leaves, List.mem_append]
      exact (or_iff_right hblock).trans (ih is)

/-- The disjoint block decomposition lists three leaves per block and one per isolated port. -/
theorem forestTree_leaves_length {B I : Type*} (bs : List B) (is : List I) :
    (forestTree bs is).leaves.length = 3 * bs.length + is.length := by
  have iso (js : List I) : (isolatedTree (B := B) js).leaves.length = js.length := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      cases js with
      | nil => rfl
      | cons k ks =>
        change ([(Sum.inr j : ForestPort B I)] ++ (isolatedTree (k :: ks)).leaves).length =
          (j :: k :: ks).length
        simp [ih, Nat.add_comm]
  induction bs generalizing is with
  | nil => simpa [forestTree] using iso is
  | cons b bs ih =>
    have hblock : (pathBlockTree (I := I) b).leaves.length = 3 := rfl
    cases bs with
    | nil =>
      cases is with
      | nil => rfl
      | cons j js =>
        change ((pathBlockTree b).leaves ++ (forestTree [] (j :: js)).leaves).length = _
        simp [hblock, ih (j :: js)]
    | cons c cs =>
      change ((pathBlockTree b).leaves ++ (forestTree (c :: cs) is).leaves).length = _
      rw [List.length_append, hblock, ih is]
      simp only [List.length_cons]
      omega

/-- Complete enumerations of blocks and isolated vertices give a tree with exactly one leaf per port. -/
theorem forestTree_valid {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (bs : List B) (is : List I) (hb : ∀ b, b ∈ bs) (hi : ∀ i, i ∈ is)
    (nb : bs.length = Fintype.card B) (ni : is.length = Fintype.card I) :
    (forestTree bs is).leaves.toFinset = Finset.univ ∧ (forestTree bs is).leaves.Nodup := by
  have hcover : (forestTree bs is).leaves.toFinset = Finset.univ := by
    ext p
    cases p with
    | inl p =>
      obtain ⟨b, i⟩ := p
      simp [forestTree_mem_path, hb]
    | inr p => simp [forestTree_mem_isolated, hi]
  refine ⟨hcover, List.nodup_iff_length_dedup_eq.mpr ?_⟩
  rw [← List.card_toFinset, hcover, Finset.card_univ, forestTree_leaves_length, nb, ni]
  simp [ForestPort, Nat.mul_comm]

/-- Every cut of an isolated-only tree is a union of whole path blocks. -/
theorem isolatedTree_cut {B I : Type*} [DecidableEq B] [DecidableEq I]
    (is : List I) (s : Finset (ForestPort B I)) (hs : s ∈ (isolatedTree is).cuts) :
    ∀ b : B, ∀ i : Fin 3, Sum.inl (b, i) ∉ s := by
  have hleaf (is : List I) (b : B) (i : Fin 3) :
      Sum.inl (b, i) ∉ (isolatedTree is).leaves := by
    induction is with
    | nil => simp [isolatedTree, CutTree.leaves]
    | cons j js ih => cases js <;> simp_all [isolatedTree, CutTree.leaves]
  induction is with
  | nil => simp [isolatedTree, CutTree.cuts] at hs
  | cons i rest ih =>
    cases rest with
    | nil => simp_all [isolatedTree, CutTree.cuts]
    | cons j js =>
      intro b k
      simp only [isolatedTree, CutTree.cuts, List.mem_cons, List.singleton_append] at hs
      rcases hs with rfl | rfl | hh
      · simpa [isolatedTree, CutTree.leaves] using hleaf (i :: j :: js) b k
      · simp
      · exact ih (by simpa only [isolatedTree] using hh) b k

/-- Any cut inside a path block has vertices of that block only. -/
theorem pathBlockTree_cut {B I : Type*} [DecidableEq B] [DecidableEq I] (b : B)
    (s : Finset (ForestPort B I)) (hs : s ∈ (pathBlockTree b).cuts) :
    ∀ p ∈ s, ∃ i : Fin 3, p = Sum.inl (b, i) := by
  intro p hp
  simp [pathBlockTree, CutTree.leaves, CutTree.cuts] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    simp_all <;> aesop

/-- The explicit binary decomposition has no cut splitting two different blocks. -/
theorem forestTree_cut {B I : Type*} [DecidableEq B] [DecidableEq I] (bs : List B)
    (is : List I) (s : Finset (ForestPort B I)) (hs : s ∈ (forestTree bs is).cuts) :
    BlockCut s := by
  have hroot (bs' : List B) (is' : List I) : BlockCut (forestTree bs' is').leaves.toFinset := by
    left
    intro b i j
    simp [forestTree_mem_path]
  have hjoin (b : B) (bs' : List B) (is' : List I)
      (he : forestTree (b :: bs') is' = .join (pathBlockTree b) (forestTree bs' is'))
      (ih : s ∈ (forestTree bs' is').cuts → BlockCut s)
      (hs' : s ∈ (forestTree (b :: bs') is').cuts) : BlockCut s := by
    rw [he, CutTree.cuts, List.mem_cons, List.mem_append] at hs'
    rcases hs' with h | h | h
    · rw [h, ← CutTree.leaves, ← he]
      exact hroot (b :: bs') is'
    · exact Or.inr ⟨b, pathBlockTree_cut b s h⟩
    · exact ih h
  induction bs generalizing is with
  | nil =>
    left
    exact fun b i j => ⟨fun h => False.elim (isolatedTree_cut is s hs b i h),
      fun h => False.elim (isolatedTree_cut is s hs b j h)⟩
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases is with
      | nil => exact Or.inr ⟨b, pathBlockTree_cut b s hs⟩
      | cons i is => exact hjoin b [] (i :: is) rfl (ih (i :: is)) hs
    | cons c cs => exact hjoin b (c :: cs) is rfl (ih is) hs

/-- All cuts of the constructed decomposition have binary rank at most one. -/
theorem forestTree_width_le_one {B I : Type*} [Fintype B] [Fintype I]
    [DecidableEq B] [DecidableEq I] (bs : List B) (is : List I)
    (s : Finset (ForestPort B I)) (hs : s ∈ (forestTree bs is).cuts) :
    cutRank forestAdj s ≤ 1 :=
  forest_cutRank_le_one s (forestTree_cut bs is s hs)

/-- A listed path forces a rank-one cut in the constructed tree. -/
theorem forestTree_has_rank_one {B I : Type*} [Fintype B] [Fintype I]
    [DecidableEq B] [DecidableEq I] (bs : List B) (is : List I) (b : B) (hb : b ∈ bs) :
    ∃ s : Finset (ForestPort B I), s ∈ (forestTree bs is).cuts ∧ cutRank forestAdj s = 1 := by
  let p : ForestPort B I := .inl (b, 0)
  let q : ForestPort B I := .inl (b, 1)
  have hs := (forestTree bs is).singleton_mem_cuts ((forestTree_mem_path bs is b 0).mpr hb)
  refine ⟨{p}, hs, Nat.le_antisymm (forestTree_width_le_one bs is _ hs) ?_⟩
  exact cutRank_pos_of_edge forestAdj {p} (i := p) (j := q) (by simp)
    (by simp [p, q]) (by simp [forestAdj, p, q])

end QuantumAlgorithmResearch.OutputMarginalsPathRankWidth
