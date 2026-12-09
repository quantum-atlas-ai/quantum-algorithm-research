module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.SparseHardFamily
public import Mathlib.Data.Fintype.Powerset

/-!

The lower-bound graph lives on the complete product of the two weight slices.
Changing exactly one row induces the actual coordinate mask of the binary
point query, regardless of the spectral status of either endpoint.
-/

@[expose] public section

open Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.CartesianHardGraph

open SparseHardFamily

/-- One row of the fixed-weight product. -/
abbrev Slice (m low high : ℕ) := {s : Finset (Fin m) // s.card = low ∨ s.card = high}

/-- The undirected row edge is inclusion from the low to the high slice. -/
def RowEdge {m low high : ℕ} (x y : Slice m low high) : Prop :=
  (x.val.card = low ∧ y.val.card = high ∧ x.val ⊆ y.val) ∨
  (y.val.card = low ∧ x.val.card = high ∧ y.val ⊆ x.val)

/-- The underlying symmetric Cartesian relation changes the recorded row only. -/
def ChangesAt {blocks m low high : ℕ} (x y : Input blocks m low high) (r : Index blocks m) : Prop :=
  RowEdge (x r) (y r) ∧ ∀ i, i ≠ r → x i = y i


private theorem changesAt_swap {blocks m low high : ℕ}
    {x y : Input blocks m low high} {r : Index blocks m} (he : ChangesAt x y r) :
    ChangesAt y x r := by
  refine ⟨?_, fun i hi => (he.2 i hi).symm⟩
  rcases he.1 with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- The Boolean edge predicate supplied to the actual phase-query circuit. -/
noncomputable def edge {blocks m low high : ℕ} (x y : Input blocks m low high) : Bool :=
  decide (∃ r, ChangesAt x y r)

/-- The Cartesian graph is symmetric. -/
theorem edge_symm {blocks m low high : ℕ} (x y : Input blocks m low high) :
    edge x y = edge y x := by
  apply Bool.eq_iff_iff.mpr
  simp only [edge, decide_eq_true_eq]
  constructor <;> rintro ⟨r, h⟩ <;> exact ⟨r, changesAt_swap h⟩

private theorem rowEdge_ne {m low high : ℕ} (hl : low < high)
    {x y : Slice m low high} (h : RowEdge x y) : x ≠ y := by
  rintro rfl
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega

private noncomputable def rowNeighbors {m low high : ℕ} (x : Slice m low high) :
    Finset (Slice m low high) :=
  univ.filter (RowEdge x)

private theorem up_mem {m low high : ℕ} (hl : low < high) {x y : Slice m low high}
    (hx : x.val.card = low) :
    y ∈ rowNeighbors x ↔ y.val ∈ upperNeighbors x.val (high - low) := by
  have hn : low ≠ high := hl.ne
  have ha : low + (high - low) = high := by omega
  simp [rowNeighbors, RowEdge, upperNeighbors, hx, hn, ha]

private theorem down_mem {m low high : ℕ} (hl : low < high) {x y : Slice m low high}
    (hx : x.val.card = high) :
    y ∈ rowNeighbors x ↔ y.val ∈ lowerNeighbors x.val (high - low) := by
  have hn : high ≠ low := hl.ne'
  have ha : high - (high - low) = low := by omega
  simp [rowNeighbors, RowEdge, lowerNeighbors, hx, hn, ha, and_comm]

private theorem row_degree {m low high : ℕ} (hl : low < high) (hs : high + low = m)
    (x : Slice m low high) : (rowNeighbors x).card = Nat.choose high (high - low) := by
  rcases x.property with hx | hx
  · have hbij : (rowNeighbors x).card = (upperNeighbors x.val (high - low)).card := by
      apply Finset.card_nbij Subtype.val
      · intro y hy
        exact (up_mem hl hx).1 hy
      · intro y _ z _ he
        exact Subtype.ext he
      · intro y hy
        have hy' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hy).1).2
        rw [countElements_eq_card] at hy'
        have hyh : y.card = high := by omega
        exact ⟨⟨y, Or.inr hyh⟩, (up_mem hl hx).2 hy, rfl⟩
    rw [hbij, upper_degree, Fintype.card_fin, hx, show m - low = high by omega]
  · have hbij : (rowNeighbors x).card = (lowerNeighbors x.val (high - low)).card := by
      apply Finset.card_nbij Subtype.val
      · intro y hy
        exact (down_mem hl hx).1 hy
      · intro y _ z _ he
        exact Subtype.ext he
      · intro y hy
        have hy' := (Finset.mem_powersetCard.mp hy).2
        rw [countElements_eq_card] at hy'
        have hyl : y.card = low := by omega
        exact ⟨⟨y, Or.inl hyl⟩, (down_mem hl hx).2 hy, rfl⟩
    rw [hbij, lower_degree x.val _ (by omega), hx]

private theorem row_mask_bound {m low high : ℕ} (hl : low < high) (hs : high + low = m)
    (x : Slice m low high) (j : Fin m) :
    ((rowNeighbors x).filter (fun y => decide (j ∈ x.val) ≠ decide (j ∈ y.val))).card ≤
      Nat.choose (high - 1) (high - low - 1) := by
  let s := (rowNeighbors x).filter (fun y => decide (j ∈ x.val) ≠ decide (j ∈ y.val))
  rcases x.property with hx | hx
  · have hsub : s.card ≤ (upperMask x.val (high - low) j).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro y hy
        obtain ⟨hy, hq⟩ := Finset.mem_filter.mp hy
        have hu := (up_mem hl hx).1 hy
        have hle := (Finset.mem_filter.mp hu).2
        have hnot : j ∉ x.val := by
          intro hj
          exact hq (by simp [hj, hle hj])
        have hin : j ∈ y.val := by
          by_contra hh
          exact hq (by simp [hnot, hh])
        exact Finset.mem_filter.mpr ⟨hu, hnot, hin⟩
      · intro y _ z _ he
        exact Subtype.ext he
    apply hsub.trans
    by_cases hj : j ∈ x.val
    · simp [upper_mask_empty x.val (high - low) j hj]
    · rw [upper_mask_degree x.val (high - low) j hj (by omega), Fintype.card_fin, hx,
        show m - low = high by omega]
  · have hsub : s.card ≤ (lowerMask x.val (high - low) j).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro y hy
        obtain ⟨hy, hq⟩ := Finset.mem_filter.mp hy
        have hd := (down_mem hl hx).1 hy
        have hle := (Finset.mem_powersetCard.mp hd).1
        have hnot : j ∉ y.val := by
          intro hj
          exact hq (by simp [hj, hle hj])
        have hin : j ∈ x.val := by
          by_contra hh
          exact hq (by simp [hnot, hh])
        exact Finset.mem_filter.mpr ⟨hd, hin, hnot⟩
      · intro y _ z _ he
        exact Subtype.ext he
    apply hsub.trans
    by_cases hj : j ∈ x.val
    · rw [lower_mask_degree x.val (high - low) j hj (by omega) (by omega), hx]
    · simp [lower_mask_empty x.val (high - low) j hj]

private def replaceRow {blocks m low high : ℕ} (x : Input blocks m low high)
    (r : Index blocks m) (z : Slice m low high) : Input blocks m low high :=
  Function.update x r z

private theorem replaceRow_injective {blocks m low high : ℕ}
    (x : Input blocks m low high) (r : Index blocks m) : Function.Injective (replaceRow x r) := by
  intro a b he
  simpa [replaceRow] using congrFun he r

private theorem changesAt_iff {blocks m low high : ℕ}
    (x y : Input blocks m low high) (r : Index blocks m) :
    ChangesAt x y r ↔ ∃ z ∈ rowNeighbors (x r), replaceRow x r z = y := by
  constructor
  · rintro ⟨h, hsame⟩
    refine ⟨y r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
    funext i
    by_cases hi : i = r
    · subst i
      simp [replaceRow]
    · simpa [replaceRow, Function.update_of_ne hi] using hsame i hi
  · rintro ⟨z, hz, rfl⟩
    exact ⟨by simpa [replaceRow] using (Finset.mem_filter.mp hz).2,
      fun i hi => by simp [replaceRow, Function.update_of_ne hi]⟩

private noncomputable def neighborsAt {blocks m low high : ℕ}
    (x : Input blocks m low high) (r : Index blocks m) : Finset (Input blocks m low high) :=
  (rowNeighbors (x r)).image (replaceRow x r)

private theorem neighbors_eq_union {blocks m low high : ℕ} (x : Input blocks m low high) :
    (univ.filter (fun y => edge x y)) = (univ : Finset (Index blocks m)).biUnion (neighborsAt x) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, edge, decide_eq_true_eq, mem_biUnion, neighborsAt, mem_image]
  exact exists_congr (changesAt_iff x y)

private theorem neighborsAt_disjoint {blocks m low high : ℕ} (hl : low < high)
    (x : Input blocks m low high) :
    ((univ : Finset (Index blocks m)) : Set (Index blocks m)).PairwiseDisjoint (neighborsAt x) := by
  intro r _ s _ hrs
  apply Finset.disjoint_left.mpr
  intro y hyr hys
  have hr := (changesAt_iff x y r).2 (Finset.mem_image.mp hyr)
  have hsame := ((changesAt_iff x y s).2 (Finset.mem_image.mp hys)).2 r hrs
  exact rowEdge_ne hl hr.1 hsame

private theorem neighborsAt_card {blocks m low high : ℕ} (hl : low < high) (hs : high + low = m)
    (x : Input blocks m low high) (r : Index blocks m) :
    (neighborsAt x r).card = Nat.choose high (high - low) := by
  rw [neighborsAt, Finset.card_image_of_injective _ (replaceRow_injective x r), row_degree hl hs]

/-- Each input has exactly one full row-neighbor fiber for each row. -/
theorem full_degree {blocks m low high : ℕ} (hl : low < high) (hs : high + low = m)
    (x : Input blocks m low high) :
    (univ.filter (fun y => edge x y)).card = (blocks * m) * Nat.choose high (high - low) := by
  rw [neighbors_eq_union, Finset.card_biUnion (neighborsAt_disjoint hl x)]
  simp [neighborsAt_card hl hs, Fintype.card_prod]

/-- The masked degree on an active queried row is exactly bounded by the
corresponding fixed-weight single-coordinate mask. -/
theorem masked_degree {blocks m low high : ℕ} (hl : low < high) (hs : high + low = m)
    (x : Input blocks m low high) (r : Index blocks m) (j : Fin m) :
    (univ.filter (QueryProgress.mask edge (fun y q => signBit y q) (r, j) x)).card ≤
      Nat.choose (high - 1) (high - low - 1) := by
  let s := univ.filter (QueryProgress.mask edge (fun y q => signBit y q) (r, j) x)
  have hsame (y : Input blocks m low high) (hy : y ∈ s) : ChangesAt x y r := by
    obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨i, hi⟩ := of_decide_eq_true ha
    have h : r = i := by
      by_contra hri
      exact hb (by simp [signBit, hi.2 r hri])
    rwa [h]
  have hsub : s.card ≤ ((rowNeighbors (x r)).filter
      (fun y => decide (j ∈ (x r).val) ≠ decide (j ∈ y.val))).card := by
    apply Finset.card_le_card_of_injOn (fun y : Input blocks m low high => y r)
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsame y hy).1⟩,
        (Finset.mem_filter.mp hy).2.2⟩
    · intro y hy z hz he
      funext i
      by_cases hi : i = r
      · simpa only [hi] using he
      · exact ((hsame y hy).2 i hi).symm.trans ((hsame z hz).2 i hi)
  exact hsub.trans (row_mask_bound hl hs (x r) j)


/-- The binary phase oracle on an arbitrary workspace basis. A basis component
can address an active sign bit or the input-independent answer component. -/
def phaseInput {blocks m low high : ℕ} {H : Type}
    (address : H → Option (Index blocks m × Fin m)) (x : Input blocks m low high) (q : H) : Bool :=
  (address q).elim false (signBit x)

/-- Opposite endpoints have opposite slice labels at the changed row. -/
theorem edge_flips_label {blocks m low high : ℕ} (hl : low < high)
    {x y : Input blocks m low high} {r : Index blocks m} (he : ChangesAt x y r) :
    highLabel x r ≠ highLabel y r := by
  rcases he.1 with ⟨hx, hy, _⟩ | ⟨hy, hx, _⟩ <;> simp [highLabel, hx, hy, hl.ne]

/-- An explicit (uniquely determined on the edge set) row used by the measured decoder. -/
noncomputable def edgeRow {blocks m low high : ℕ}
    (x y : Input blocks m low high) : Option (Index blocks m) :=
  if he : ∃ r, ChangesAt x y r then some (Classical.choose he) else none

/-- The first endpoint's readout error tests the decoded top-row sign at the
changed coordinate. For an actual edge the second endpoint uses its complement. -/
def wrongAt {blocks m low high : ℕ} {H : Type}
    (estimate : H → Index blocks m → ℝ) (q : Input blocks m low high × Input blocks m low high)
    (i : H) : Prop :=
  ∃ r, edgeRow q.1 q.2 = some r ∧ decide (estimate i r < 0) ≠ highLabel q.1 r


private theorem unique_change {blocks m low high : ℕ} (hl : low < high)
    {x y : Input blocks m low high} {r s : Index blocks m}
    (hr : ChangesAt x y r) (hs : ChangesAt x y s) : r = s := by
  by_contra hn
  exact rowEdge_ne hl hr.1 (hs.2 r hn)

private theorem edgeRow_eq {blocks m low high : ℕ} (hl : low < high)
    {x y : Input blocks m low high} {r : Index blocks m} (hr : ChangesAt x y r) :
    edgeRow x y = some r := by
  let he : ∃ j, ChangesAt x y j := ⟨r, hr⟩
  unfold edgeRow
  rw [dite_eq_left he, unique_change hl (Classical.choose_spec he) hr]

/-- Reversing an edge complements the error test at each measured outcome. -/
theorem wrongAt_swap {blocks m low high : ℕ} {H : Type} (hl : low < high)
    (estimate : H → Index blocks m → ℝ) (x y : Input blocks m low high)
    (he : edge x y = true) (i : H) :
    wrongAt estimate (y, x) i ↔ ¬wrongAt estimate (x, y) i := by
  obtain ⟨r, hr⟩ := of_decide_eq_true he
  have hlabel := edge_flips_label hl hr
  unfold wrongAt
  simp only [edgeRow_eq hl hr, edgeRow_eq hl (changesAt_swap hr), Option.some.injEq]
  cases hx : highLabel x r <;> cases hy : highLabel y r <;> cases hp : decide (estimate i r < 0) <;>
    simp_all

/-- A directed edge from a fixed input samples each row with the same
multiplicity. This identity keeps the full product law before any spectral filtering. -/
theorem edge_error_sum {blocks m low high : ℕ} (hl : low < high) (hs : high + low = m)
    {H : Type} [Fintype H]
    (state : Input blocks m low high → QState H)
    (estimate : H → Index blocks m → ℝ) :
    (∑ q ∈ QueryProgress.directedEdges (@edge blocks m low high),
      QueryProgress.outcomeMass (state q.1) (wrongAt estimate q)) =
      (Nat.choose high (high - low) : ℝ) * ∑ x, ∑ r : Index blocks m,
        QueryProgress.outcomeMass (state x) (fun i => decide (estimate i r < 0) ≠ highLabel x r) := by
  classical
  have hrow (x : Input blocks m low high) :
      (∑ y ∈ univ.filter (fun y => edge x y),
        QueryProgress.outcomeMass (state x) (wrongAt estimate (x, y))) =
        ∑ r : Index blocks m, (Nat.choose high (high - low) : ℝ) *
          QueryProgress.outcomeMass (state x) (fun i => decide (estimate i r < 0) ≠ highLabel x r) := by
    rw [neighbors_eq_union, Finset.sum_biUnion (neighborsAt_disjoint hl x)]
    apply Finset.sum_congr rfl
    intro r _
    rw [← neighborsAt_card hl hs x r, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro y hy
    have hr := (changesAt_iff x y r).2 (Finset.mem_image.mp hy)
    have hp : wrongAt estimate (x, y) = (fun i => decide (estimate i r < 0) ≠ highLabel x r) := by
      funext i
      simp [wrongAt, edgeRow_eq hl hr]
    rw [hp]
  calc
    _ = ∑ x, ∑ y ∈ univ.filter (fun y => edge x y),
        QueryProgress.outcomeMass (state x) (wrongAt estimate (x, y)) := by
      simp [QueryProgress.directedEdges, Finset.sum_filter, Fintype.sum_prod_type]
    _ = _ := by simp_rw [hrow, Finset.mul_sum]

/-- At a fixed input, summing the Born errors of all row decoders equals
the expected wrong-row count of the same measured output. -/
theorem row_error_sum_eq_expected_count {blocks m low high : ℕ} {H : Type} [Fintype H]
    (x : Input blocks m low high) (state : QState H) (estimate : H → Index blocks m → ℝ) :
    (∑ r : Index blocks m,
      QueryProgress.outcomeMass state (fun i => decide (estimate i r < 0) ≠ highLabel x r)) =
      ∑ i, ‖state i‖ ^ 2 *
        ((univ.filter fun r => decide (estimate i r < 0) ≠ highLabel x r).card : ℝ) := by
  classical
  unfold QueryProgress.outcomeMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ r ∈ (univ.filter fun r => decide (estimate i r < 0) ≠ highLabel x r),
        ‖state i‖ ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : decide (estimate i r < 0) ≠ highLabel x r <;> simp [h]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Counting directed edges gives the product of the number of inputs,
the number of rows and the common row-neighbor count. -/
theorem edge_card {blocks m low high : ℕ} (hl : low < high) (hs : high + low = m) :
    (QueryProgress.directedEdges (@edge blocks m low high)).card =
      Fintype.card (Input blocks m low high) * (blocks * m) * Nat.choose high (high - low) := by
  calc
    _ = ∑ x : Input blocks m low high, (univ.filter (fun y => edge x y)).card := by
      simp only [QueryProgress.directedEdges, Finset.card_eq_sum_ones, Finset.sum_filter,
        Fintype.sum_prod_type]
    _ = _ := by
      simp [full_degree hl hs, Finset.sum_const, Nat.mul_assoc]

/-- The explicit Cartesian graph and addressed phase oracle instantiate the
finite query lower bound. Its remaining statistical input is the mean error
of the same circuit's decoded signs on the full edge law. -/
theorem hard_query_budget {blocks m low high : ℕ} (hblocks : 0 < blocks)
    (hl : low < high) (hs : high + low = m) [Nonempty (Input blocks m low high)]
    {H : Type} [Fintype H] [DecidableEq H]
    (address : H → Option (Index blocks m × Fin m)) (C : Circuit H)
    (hC : IsUnitaryCircuit C) (start : QState H) (hstart : Normalized start)
    (estimate : H → Index blocks m → ℝ)
    (error : ℝ) (herror : error ≤ 3 / 8)
    (h₁ : (∑ q ∈ QueryProgress.directedEdges (@edge blocks m low high),
      QueryProgress.outcomeMass (Run (QueryProgress.oracle (phaseInput address) q.1) C start)
        (wrongAt estimate q)) / (QueryProgress.directedEdges (@edge blocks m low high)).card = error) :
    blocks * m * high ≤ 64 * QueryCount C * (high - low) := by
  let X := Input blocks m low high
  let es := QueryProgress.directedEdges (@edge blocks m low high)
  have hD (i : H) (x : X) :
      (univ.filter (QueryProgress.mask edge (phaseInput address) i x)).card ≤
        Nat.choose (high - 1) (high - low - 1) := by
    cases hh : address i with
    | none =>
      have he : QueryProgress.mask edge (phaseInput address) i x = (fun _ => False) := by
        funext y
        simp [QueryProgress.mask, phaseInput, hh]
      rw [he]
      simp
    | some q =>
      rcases q with ⟨r, j⟩
      have he : QueryProgress.mask edge (phaseInput address) i x =
          QueryProgress.mask edge (fun y q => signBit y q) (r, j) x := by
        funext y
        simp [QueryProgress.mask, phaseInput, hh]
      rw [he]
      exact masked_degree hl hs x r j
  have hp : 0 < es.card := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hrows : 0 < blocks * m := Nat.mul_pos hblocks (by omega)
    have hdeg : 0 < (univ.filter (fun y => edge x y)).card := by
      rw [full_degree hl hs]
      exact Nat.mul_pos hrows (Nat.choose_pos (by omega))
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hdeg
    exact Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩⟩
  have hW : QueryProgress.progress (@edge blocks m low high) (fun _ => start) = es.card := by
    rw [QueryProgress.progress_eq_edgeSum]
    simp [es, (normalized_iff_inner_self start).mp hstart]
  have hnorm (x : X) : Normalized (Run (QueryProgress.oracle (phaseInput address) x) C start) :=
    hC.normalized_run (QueryProgress.oracle_unitary (phaseInput address) x) hstart

  have hswap (q : X × X) : q.swap ∈ es ↔ q ∈ es := by
    simp [es, QueryProgress.directedEdges, edge_symm q.2 q.1]
  have hsym :
      (∑ q ∈ es, QueryProgress.outcomeMass (Run (QueryProgress.oracle (phaseInput address) q.2) C start)
        (fun i => ¬wrongAt estimate q i)) =
        ∑ q ∈ es, QueryProgress.outcomeMass (Run (QueryProgress.oracle (phaseInput address) q.1) C start)
          (wrongAt estimate q) := by
    apply Finset.sum_bij (fun q _ => q.swap)
    · intro q hq
      exact (hswap q).2 hq
    · intro q _ r _ he
      exact congrArg Prod.swap he
    · intro q hq
      exact ⟨q.swap, (hswap q).2 hq, rfl⟩
    · intro q hq
      have he : edge q.1 q.2 = true := (Finset.mem_filter.mp hq).2
      have hpred : (fun i => ¬wrongAt estimate q i) = wrongAt estimate q.swap := by
        funext i
        exact (propext (wrongAt_swap hl estimate q.1 q.2 he i)).symm
      rw [hpred]
      rfl
  have h₂ : (∑ q ∈ es,
      QueryProgress.outcomeMass (Run (QueryProgress.oracle (phaseInput address) q.2) C start)
        (fun i => ¬wrongAt estimate q i)) / es.card = error := by rw [hsym]; exact h₁
  apply QueryProgress.fixedWeight_circuit_budget edge (phaseInput address) edge_symm (blocks * m)
    high (high - low) (by omega) (by omega) (full_degree hl hs) hD C hC start hstart
  rw [hW]
  exact QueryProgress.final_progress_of_measured_errors edge (wrongAt estimate) _ hnorm hp error herror h₁ h₂

end ExplicitQLS.CartesianHardGraph
