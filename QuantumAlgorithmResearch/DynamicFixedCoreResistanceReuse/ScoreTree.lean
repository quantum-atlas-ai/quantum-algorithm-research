module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.TicketCoupling

/-!

# Balanced prefix-sum tickets with measured reads
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

/-- Ticket leaves preserve occurrence identities, including parallel
edges. A node stores a subtotal for selecting one child at runtime. -/
inductive ScoreTree (I : Type)
  | empty
  | leaf (label : I) (tickets : ℕ)
  | node (tickets : ℕ) (left right : ScoreTree I)

namespace ScoreTree

variable {I : Type}

def total : ScoreTree I → ℕ
  | .empty => 0
  | .leaf _ w | .node w _ _ => w

def recordCount : ScoreTree I → ℕ
  | .empty | .leaf _ _ => 1
  | .node _ l r => l.recordCount + r.recordCount + 1

def consistent : ScoreTree I → Prop
  | .empty | .leaf _ _ => True
  | .node w l r => w = l.total + r.total ∧ l.consistent ∧ r.consistent

def height : ScoreTree I → ℕ
  | .empty | .leaf _ _ => 0
  | .node _ l r => max l.height r.height + 1

/-- Materialize a balanced tree while counting the allocated records and
the operations at each node. The source is addressed one row at a time. -/
def build (row : ℕ → Option (I × ℕ)) : ℕ → ℕ → ScoreTree I × ℕ
  | 0, i => ((row i).elim .empty (fun p => .leaf p.1 p.2), 2)
  | h + 1, i =>
    let (l, lSteps) := build row h i
    let (r, rSteps) := build row h (i + (1 <<< h))
    (.node (l.total + r.total) l r, lSteps + rSteps + 4)

private theorem offset_eq (h : ℕ) : 1 <<< h = 2 ^ h := by
  rw [Nat.shiftLeft_eq, one_mul]

/-- Every subtree sum is consistent. The tree has the declared depth
and at most two records per padded leaf. -/
theorem build_spec (row : ℕ → Option (I × ℕ)) (h i : ℕ) :
    let tree := build row h i
    tree.1.consistent ∧ tree.1.height = h ∧ tree.1.recordCount + 1 = 2 ^ (h + 1) ∧
      tree.2 + 4 = 6 * 2 ^ h := by
  induction h generalizing i with
  | zero => cases hi : row i <;> simp [build, hi, consistent, height, recordCount]
  | succ h ih =>
    obtain ⟨hl, hhl, hql, hcl⟩ := ih i
    obtain ⟨hr, hhr, hqr, hcr⟩ := ih (i + 2 ^ h)
    simp only [build, offset_eq, consistent]
    refine ⟨⟨True.intro, hl, hr⟩, ?_, ?_, ?_⟩
    · change max (build row h i).1.height (build row h (i + 2 ^ h)).1.height + 1 = _
      rw [hhl, hhr, max_self]
    · change (build row h i).1.recordCount + (build row h (i + 2 ^ h)).1.recordCount + 1 + 1 = _
      rw [pow_succ (2 : ℕ) (h + 1)]
      omega
    · rw [pow_succ]
      omega

/-- Traverse exactly one child per visited branch. The charge includes
the read of the left subtotal that decides the branch. -/
def select : ScoreTree I → ℕ → Option I × ℕ
  | .empty, _ => (none, 1)
  | .leaf label w, t => (if t < w then some label else none, 1)
  | .node _ l r, t =>
    let leftWeight := l.total
    let (out, visits) := if t < leftWeight then l.select t else r.select (t - leftWeight)
    (out, visits + 2)

theorem select_bound (tree : ScoreTree I) (ticket : ℕ) :
    (tree.select ticket).2 ≤ 2 * tree.height + 1 := by
  induction tree generalizing ticket with
  | empty => rfl
  | leaf => rfl
  | node w l r ihl ihr =>
    by_cases h : ticket < l.total
    · simp only [select, h, ↓reduceIte, height]
      have hStep := ihl ticket
      have hHeight := le_max_left l.height r.height
      omega
    · simp only [select, h, ↓reduceIte, height]
      have hStep := ihr (ticket - l.total)
      have hHeight := le_max_right l.height r.height
      omega

theorem select_some (tree : ScoreTree I) (hTree : tree.consistent)
    (ticket : ℕ) (hTicket : ticket < tree.total) : ∃ i, (tree.select ticket).1 = some i := by
  induction tree generalizing ticket with
  | empty => exact (Nat.not_lt_zero _ hTicket).elim
  | leaf i w => exact ⟨i, by simp [select, show ticket < w from hTicket]⟩
  | node w l r ihl ihr =>
    rcases hTree with ⟨hw, hl, hr⟩
    have hBound : ticket < l.total + r.total := hw ▸ hTicket
    by_cases ht : ticket < l.total
    · simpa only [select, ht, ↓reduceIte] using ihl hl ticket ht
    · simpa only [select, ht, ↓reduceIte] using ihr hr (ticket - l.total) (by omega)

/-- Weighted leaf payoff, evaluated only in the probability proof. -/
noncomputable def weighted (f : Option I → ℝ) : ScoreTree I → ℝ
  | .empty => 0
  | .leaf i w => (w : ℝ) * f (some i)
  | .node _ l r => l.weighted f + r.weighted f

/-- Every occurrence gets its integer multiplicity, even when different
leaf labels describe the same edge. -/
theorem select_sum (tree : ScoreTree I) (hTree : tree.consistent) (f : Option I → ℝ) :
    (∑ i : Fin tree.total, f (tree.select i.val).1) = tree.weighted f := by
  induction tree with
  | empty =>
    change (∑ i : Fin 0, f ((ScoreTree.empty : ScoreTree I).select i.val).1) = (0 : ℝ)
    exact Fin.sum_univ_zero _
  | leaf i w =>
    change (∑ j : Fin w, f (if j.val < w then some i else none)) = _
    simp [weighted]
  | node w l r ihl ihr =>
    rcases hTree with ⟨hw, hl, hr⟩
    change (∑ i : Fin w, f ((ScoreTree.node w l r).select i.val).1) = _
    subst w
    rw [splitTicket_sum l.total r.total (fun t => f ((ScoreTree.node (l.total + r.total) l r).select t).1)]
    have hL (i : Fin l.total) :
        ((ScoreTree.node (l.total + r.total) l r).select i.val).1 = (l.select i.val).1 := by
      simp [select, i.isLt]
    have hR (i : Fin r.total) :
        ((ScoreTree.node (l.total + r.total) l r).select (l.total + i.val)).1 = (r.select i.val).1 := by
      have h : ¬l.total + i.val < l.total := by omega
      simp [select, h]
    simp only [hL, hR, ihl hl, ihr hr, weighted]

/-- The physical tree is built from an addressed table; padding outside
the source is empty. -/
def install {n : ℕ} (scores : Vector ℕ n) (h : ℕ) : ScoreTree (Fin n) × ℕ :=
  build (fun i => if hi : i < n then some (⟨i, hi⟩, scores[i]) else none) h 0

theorem install_shape {n : ℕ} (scores : Vector ℕ n) (h : ℕ) :
    (install scores h).1.consistent ∧ (install scores h).1.height = h ∧
      (install scores h).1.recordCount + 1 = 2 ^ (h + 1) ∧ (install scores h).2 + 4 = 6 * 2 ^ h :=
  build_spec _ _ _

theorem build_weighted (row : ℕ → Option (I × ℕ)) (h i : ℕ) (f : Option I → ℝ) :
    (build row h i).1.weighted f =
      ∑ t : Fin (2 ^ h), (row (i + t.val)).elim 0 (fun p => (p.2 : ℝ) * f (some p.1)) := by
  induction h generalizing i with
  | zero => cases hi : row i <;> simp [build, weighted, hi]
  | succ h ih =>
    let payoff j := (row (i + j)).elim 0 (fun p => (p.2 : ℝ) * f (some p.1))
    simp only [build, offset_eq, weighted]
    change (build row h i).1.weighted f + (build row h (i + 2 ^ h)).1.weighted f =
      ∑ t : Fin (2 ^ (h + 1)), payoff t.val
    rw [pow_succ, Nat.mul_two, splitTicket_sum, ih, ih]
    simp only [payoff, Nat.add_assoc]

/-- Padding adds zero probability mass. The same tree built by the
program supplies both its root total and the distribution of draws. -/
theorem install_weighted {n : ℕ} (scores : Vector ℕ n) (h : ℕ) (hCap : n ≤ 2 ^ h)
    (f : Option (Fin n) → ℝ) :
    (install scores h).1.weighted f = ∑ i : Fin n, (scores[i] : ℝ) * f (some i) := by
  rw [install, build_weighted]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hCap
  let g (i : ℕ) : ℝ :=
    if hi : i < n then (scores[i] : ℝ) * f (some ⟨i, hi⟩) else 0
  have hg (t : Fin (2 ^ h)) :
      ((if hi : 0 + t.val < n then some (⟨0 + t.val, hi⟩, scores[0 + t.val]) else none) :
           Option (Fin n × ℕ)).elim 0 (fun p => (p.2 : ℝ) * f (some p.1)) = g t.val := by
    dsimp only [g]
    simp only [zero_add]
    split <;> rfl
  simp only [hg]
  rw [hk, splitTicket_sum n k g]
  have hL (i : Fin n) : g i.val = (scores[i] : ℝ) * f (some i) := by
    simp [g, i.isLt]
  have hR (i : Fin k) : g (n + i.val) = 0 := by
    simp [g, show ¬n + i.val < n by omega]
  simp only [hL, hR, sum_const_zero, add_zero]

theorem weighted_one (tree : ScoreTree I) (hT : tree.consistent) :
    tree.weighted (fun _ => 1) = (tree.total : ℝ) := by
  induction tree with
  | empty => simp [weighted, total]
  | leaf i w => simp [weighted, total]
  | node w l r ihl ihr =>
    rcases hT with ⟨rfl, hl, hr⟩
    simp [weighted, total, ihl hl, ihr hr]

theorem install_total {n : ℕ} (scores : Vector ℕ n) (h : ℕ) (hCap : n ≤ 2 ^ h) :
    (install scores h).1.total = ∑ i : Fin n, scores[i] := by
  have hWeight := install_weighted scores h hCap (fun _ => 1)
  have hCons : (install scores h).1.consistent := (build_spec _ _ _).1
  rw [weighted_one _ hCons] at hWeight
  simp only [mul_one, ← Nat.cast_sum, Nat.cast_inj] at hWeight
  exact hWeight

end ScoreTree
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
