module

public import QuantumAlgorithmResearch.QlsParallelDepth.RegisterTape

/-!

Overlay two emitted words on disjoint registers, one shared layer at
a time. The circuit semantics and the depth refer to that overlay.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.LaneOverlay

open PhysicalTape RegisterTape

private theorem outside_range {m n r : ℕ} {l : Register m n} {u : Register m r}
    (h : Disjoint (Set.range l) (Set.range u)) (i : Fin n) : l i ∉ Set.range u :=
  fun he => Set.disjoint_left.mp h ⟨i, rfl⟩ he

private theorem restrict_other {m n r : ℕ} {l : Register m n} {u : Register m r}
    (h : Disjoint (Set.range l) (Set.range u)) (x : Reg m) (y : Reg r) :
    restrict l (insert u x y) = restrict l x :=
  funext fun i => insert_outside u x y (l i) (outside_range h i)

private theorem insert_comm {m n r : ℕ} {l : Register m n} {u : Register m r}
    (h : Disjoint (Set.range l) (Set.range u)) (x : Reg m) (a : Reg n) (b : Reg r) :
    insert l (insert u x b) a = insert u (insert l x a) b := by
  funext i
  by_cases hl : i ∈ Set.range l
  · obtain ⟨j, rfl⟩ := hl
    rw [insert_inside, insert_outside _ _ _ _ (outside_range h j), insert_inside]
  · rw [insert_outside _ _ _ _ hl]
    by_cases hu : i ∈ Set.range u
    · obtain ⟨j, rfl⟩ := hu
      rw [insert_inside, insert_inside]
    · rw [insert_outside _ _ _ _ hu, insert_outside _ _ _ _ hu, insert_outside _ _ _ _ hl]

/-- Matrices acting on disjoint physical registers commute on the
entire state space, including when the operands are entangled. -/
theorem commute_lifts {m n r : ℕ} (l : Register m n) (u : Register m r)
    (h : Disjoint (Set.range l) (Set.range u))
    (U : Matrix (Reg n) (Reg n) ℂ) (V : Matrix (Reg r) (Reg r) ℂ) :
    liftMatrix l U * liftMatrix u V = liftMatrix u V * liftMatrix l U := by
  ext x y
  have hs (ψ : QState (Reg m)) :
      ApplyGate (liftMatrix l U) (ApplyGate (liftMatrix u V) ψ) x =
        ApplyGate (liftMatrix u V) (ApplyGate (liftMatrix l U) ψ) x := by
    simp only [apply_lift, restrict_other h, restrict_other h.symm, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [insert_comm h]
    ring
  calc
    _ = ApplyGate (liftMatrix l U * liftMatrix u V) (Ket y) x :=
      (congrFun (apply_ket _ _) x).symm
    _ = ApplyGate (liftMatrix u V * liftMatrix l U) (Ket y) x := by
      simp only [applyGate_mul]
      exact hs _
    _ = _ := congrFun (apply_ket _ _) x

/-- Overlay the existing instruction lists directly. Each instruction
is copied into its destination layer only once. -/
def weave {n aw slots vw : ℕ} :
    Tape n aw slots vw → Tape n aw slots vw → Tape n aw slots vw
  | [], q => q
  | p, [] => p
  | l :: p, r :: q => (l ++ r) :: weave p q

private theorem matrix_layer {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (layer : List (Op n aw slots vw)) (tail : Tape n aw slots vw) :
    matrix D (layer :: tail) = matrix D tail * wordMatrix D layer := by
  change wordMatrix D (layer ++ tail.flatten) = _
  exact wordMatrix_append D _ _

/-- Executing the overlaid rounds is exactly the product of the two
locally lifted executions. -/
theorem matrix_weave {m n r aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (l : Register m n) (u : Register m r) (h : Disjoint (Set.range l) (Set.range u))
    (p : Tape n aw slots vw) (q : Tape r aw slots vw) :
    matrix D (weave (lift l p) (lift u q)) =
      matrix D (lift u q) * matrix D (lift l p) := by
  induction p generalizing q with
  | nil => simp [lift, weave, matrix, wordMatrix]
  | cons a p ih =>
    cases q with
    | nil => simp [lift, weave, matrix, wordMatrix]
    | cons b q =>
      simp only [lift, weave, matrix_layer, wordMatrix_append]
      rw [ih q]
      have hb : wordMatrix D (liftLayer u b) = liftMatrix u (wordMatrix D b) := by
        simpa [lift, matrix, wordMatrix_append] using matrix_lift D u [b]
      rw [hb, matrix_lift D l p]
      calc
        _ = matrix D (lift u q) *
          (liftMatrix l (wordMatrix D p.flatten) * liftMatrix u (wordMatrix D b)) *
          wordMatrix D (liftLayer l a) := by simp [mul_assoc, matrix]
        _ = _ := by
          rw [commute_lifts l u h]
          simp [mul_assoc, matrix]

/-- Simultaneous compilation pays all gates and both sets of point
calls. Its depth is the maximum number of layers of either input. -/
theorem weave_resources {n aw slots vw : ℕ} (p q : Tape n aw slots vw) :
    resources (weave p q) =
      ((resources p).1 + (resources q).1, (resources p).2.1 + (resources q).2.1,
        max (resources p).2.2 (resources q).2.2) := by
  induction p generalizing q with
  | nil => simp [weave, resources, countTape]
  | cons a p ih =>
    cases q with
    | nil => simp [weave, resources, countTape]
    | cons b q =>
      change resources ([a ++ b] ++ weave p q) = _
      rw [resources_append, ih]
      simp only [resources_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, List.length_cons, List.length_nil, List.map_append, List.sum_append, Prod.mk.injEq]
      exact ⟨by omega, by omega, by omega⟩

private theorem weave_legal_aux {n aw slots vw : ℕ} (p q : Tape n aw slots vw)
    (hp : p.Legal) (hq : q.Legal)
    (hd : ∀ a ∈ p, ∀ b ∈ q, ∀ i ∈ a, ∀ j ∈ b, Disjoint (Op.support i) (Op.support j)) :
    (weave p q).Legal := by
  induction p generalizing q with
  | nil => exact hq
  | cons a p ih =>
    cases q with
    | nil => exact hp
    | cons b q =>
      intro layer hl
      have hm : layer ∈ (a ++ b) :: weave p q := hl
      rcases List.mem_cons.mp hm with rfl | ht
      · have ha := hp a List.mem_cons_self
        have hb := hq b List.mem_cons_self
        refine ⟨?_, List.pairwise_append.mpr ⟨ha.2, hb.2, ?_⟩⟩
        · intro op hop
          exact (List.mem_append.mp hop).elim (ha.1 op) (hb.1 op)
        · exact hd a List.mem_cons_self b List.mem_cons_self
      · exact ih q
          (fun a ha => hp a (List.mem_cons_of_mem _ ha))
          (fun b hb => hq b (List.mem_cons_of_mem _ hb))
          (fun a ha b hb => hd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
          layer ht

private theorem lift_legal {m n aw slots vw : ℕ} (u : Register m n)
    (t : Tape n aw slots vw) (ht : t.Legal) : (lift u t).Legal := by
  rw [RegisterTape.lift_map]
  intro layer hl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
  obtain ⟨hl, hp⟩ := ht a ha
  refine ⟨?_, List.pairwise_map.mpr (hp.imp ?_)⟩
  · intro op ho
    obtain ⟨o, homem, rfl⟩ := List.mem_map.mp ho
    exact o.lift_legal u (hl o homem)
  · intro i j hd
    rw [Op.lift_support, Op.lift_support]
    exact (Finset.disjoint_map u).mpr hd

/-- Unlike an unconstrained word interleaving, this schedule's
coincident gates and queries have disjoint physical wire supports. -/
theorem weave_legal {m n r aw slots vw : ℕ}
    (l : Register m n) (u : Register m r) (hd : Disjoint (Set.range l) (Set.range u))
    (p : Tape n aw slots vw) (q : Tape r aw slots vw) (hp : p.Legal) (hq : q.Legal) :
    (weave (lift l p) (lift u q)).Legal := by
  apply weave_legal_aux _ _ (lift_legal l p hp) (lift_legal u q hq)
  intro a ha b hb i hi j hj
  rw [RegisterTape.lift_map] at ha hb
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
  rw [Op.lift_support, Op.lift_support]
  refine Finset.disjoint_left.mpr ?_
  intro k hk hk'
  obtain ⟨i, _, he⟩ := Finset.mem_map.mp hk
  obtain ⟨j, _, he'⟩ := Finset.mem_map.mp hk'
  exact Set.disjoint_left.mp hd ⟨i, he⟩ ⟨j, he'⟩

end QuantumAlgorithmResearch.QlsParallelDepth.LaneOverlay
