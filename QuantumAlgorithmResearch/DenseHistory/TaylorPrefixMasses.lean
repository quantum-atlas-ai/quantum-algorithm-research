import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
/-!
Classical prefix-mass producer for a supplied finite Nat list.
MSB prefixes select contiguous intervals in the zero-padded leaf list. The emitted
descriptors contain computed numbers, not supplied mass or preparation certificates.

No quantum root/prefix construction or address-frame proof is asserted here.
List.getD is intentionally retained: each access can scan the whole input list.
Parameterized q has 2^q leaves; automatic width uses ceil(log2(length)), with
2^q <= 2*length only for nonempty input. There is no clock-grid-sized table.
-/

set_option autoImplicit false
open scoped BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.TaylorPrefixMasses

def width (weights : List ℕ) : ℕ := Nat.clog 2 weights.length

/-- Actual MSB-prefix subtree sum, with zero-padding supplied by getD. -/
def mass (weights : List ℕ) (q depth label : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 ^ (q - depth)),
    weights.getD (label * 2 ^ (q - depth) + i) 0

theorem width_covers (weights : List ℕ) : weights.length ≤ 2 ^ width weights :=
  Nat.le_pow_clog (by decide) _

theorem padded_width_le_twice_length (weights : List ℕ) (hne : 0 < weights.length) :
    2 ^ width weights ≤ 2 * weights.length := by
  by_cases hsmall : weights.length ≤ 1
  · have he : weights.length = 1 := by omega
    simp [width, he]
  · have hlarge : 1 < weights.length := by omega
    have hq : 0 < width weights := Nat.clog_pos (by decide) hlarge
    have hprev : 2 ^ (width weights - 1) < weights.length := by
      simpa only [width, Nat.pred_eq_sub_one] using
        (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hlarge)
    have hsplit : width weights = (width weights - 1) + 1 := by omega
    calc
      2 ^ width weights = 2 ^ (width weights - 1) * 2 := by
        conv_lhs => rw [hsplit, pow_succ]
      _ ≤ 2 * weights.length := by omega

theorem sum_getD_padded (weights : List ℕ) (N : ℕ) (hN : weights.length ≤ N) :
    (∑ i ∈ Finset.range N, weights.getD i 0) = weights.sum := by
  induction weights generalizing N with
  | nil => simp
  | cons a ws ih =>
    cases N with
    | zero => simp at hN
    | succ N =>
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
      rw [ih N (by simpa using hN)]
      omega

theorem mass_root (weights : List ℕ) (q : ℕ) (hcover : weights.length ≤ 2 ^ q) :
    mass weights q 0 0 = weights.sum := by
  simpa only [mass, Nat.sub_zero, zero_mul, zero_add] using
    sum_getD_padded weights (2 ^ q) hcover

theorem mass_root_auto (weights : List ℕ) :
    mass weights (width weights) 0 0 = weights.sum :=
  mass_root weights _ (width_covers weights)

theorem mass_leaf (weights : List ℕ) (q label : ℕ) :
    mass weights q q label = weights.getD label 0 := by
  simp [mass]

/-- Appending a zero or one bit selects the lower or upper half interval. -/
theorem mass_children (weights : List ℕ) (q depth label : ℕ) (hd : depth < q) :
    mass weights q depth label =
      mass weights q (depth + 1) (2 * label) +
        mass weights q (depth + 1) (2 * label + 1) := by
  have he : q - depth = (q - (depth + 1)) + 1 := by omega
  have hs : 2 ^ (q - depth) =
      2 ^ (q - (depth + 1)) + 2 ^ (q - (depth + 1)) := by
    rw [he, pow_succ]
    omega
  unfold mass
  simp only [hs]
  rw [Finset.sum_range_add]
  apply congrArg₂ (fun a b : ℕ => a + b)
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring

theorem mass_left_le (weights : List ℕ) (q depth label : ℕ) (hd : depth < q) :
    mass weights q (depth + 1) (2 * label) ≤ mass weights q depth label := by
  rw [mass_children weights q depth label hd]
  exact Nat.le_add_right _ _

structure PrefixDescriptor where
  depth : ℕ
  label : ℕ
  leftMass : ℕ
  totalMass : ℕ
  deriving DecidableEq, Repr

def describe (weights : List ℕ) (q depth label : ℕ) : PrefixDescriptor :=
  ⟨depth, label, mass weights q (depth + 1) (2 * label), mass weights q depth label⟩

/-- Exactly the internal prefix addresses, before the actual total-mass filter. -/
def candidates (weights : List ℕ) (q : ℕ) : List PrefixDescriptor :=
  (List.range q).flatMap (fun depth =>
    (List.range (2 ^ depth)).map (fun label => describe weights q depth label))

def positiveDescriptors (weights : List ℕ) (q : ℕ) : List PrefixDescriptor :=
  (candidates weights q).filter (fun v => decide (0 < v.totalMass))

/-- Public automatic-width classical producer; it does not accept precomputed masses. -/
def produce (weights : List ℕ) : List PrefixDescriptor :=
  positiveDescriptors weights (width weights)

theorem mem_candidates_iff (weights : List ℕ) (q : ℕ) (v : PrefixDescriptor) :
    v ∈ candidates weights q ↔ ∃ depth label,
      depth < q ∧ label < 2 ^ depth ∧ v = describe weights q depth label := by
  constructor
  · intro hv
    obtain ⟨depth, hd, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨label, hl, he⟩ := List.mem_map.mp hv
    exact ⟨depth, label, List.mem_range.mp hd, List.mem_range.mp hl, he.symm⟩
  · rintro ⟨depth, label, hd, hl, rfl⟩
    exact List.mem_flatMap.mpr ⟨depth, List.mem_range.mpr hd,
      List.mem_map.mpr ⟨label, List.mem_range.mpr hl, rfl⟩⟩

/-- The domain facts and mass identities are derived from the emitted list. -/
theorem positiveDescriptors_spec (weights : List ℕ) (q : ℕ) (v : PrefixDescriptor)
    (hv : v ∈ positiveDescriptors weights q) :
    v.depth < q ∧ v.label < 2 ^ v.depth ∧ 0 < v.totalMass ∧
      v.leftMass ≤ v.totalMass ∧
      v.leftMass = mass weights q (v.depth + 1) (2 * v.label) ∧
      v.totalMass = mass weights q v.depth v.label := by
  have hfilter := List.mem_filter.mp hv
  have hpos : 0 < v.totalMass := of_decide_eq_true hfilter.2
  obtain ⟨depth, label, hd, hl, rfl⟩ := (mem_candidates_iff weights q v).mp hfilter.1
  exact ⟨hd, hl, hpos, mass_left_le weights q depth label hd, rfl, rfl⟩

/-- Every internal positive-mass prefix is actually retained by the filter. -/
theorem describe_mem_positive (weights : List ℕ) (q depth label : ℕ)
    (hd : depth < q) (hl : label < 2 ^ depth) (hp : 0 < mass weights q depth label) :
    describe weights q depth label ∈ positiveDescriptors weights q := by
  apply List.mem_filter.mpr
  constructor
  · exact (mem_candidates_iff weights q _).mpr ⟨depth, label, hd, hl, rfl⟩
  · have hpos : 0 < (describe weights q depth label).totalMass := by
      simpa [describe] using hp
    simp [hpos]

theorem describe_not_mem_of_zero (weights : List ℕ) (q depth label : ℕ)
    (hz : mass weights q depth label = 0) :
    describe weights q depth label ∉ positiveDescriptors weights q := by
  intro hv
  have hp := (positiveDescriptors_spec weights q _ hv).2.2.1
  change 0 < mass weights q depth label at hp
  rw [hz] at hp
  omega

theorem produce_spec (weights : List ℕ) (v : PrefixDescriptor) (hv : v ∈ produce weights) :
    v.depth < width weights ∧ v.label < 2 ^ v.depth ∧ 0 < v.totalMass ∧
      v.leftMass ≤ v.totalMass ∧
      v.leftMass = mass weights (width weights) (v.depth + 1) (2 * v.label) ∧
      v.totalMass = mass weights (width weights) v.depth v.label :=
  positiveDescriptors_spec weights _ v hv

theorem pow_two_range_length (q : ℕ) :
    ((List.range q).map (fun depth => 2 ^ depth)).sum + 1 = 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [pow_succ]
    omega

theorem candidates_length (weights : List ℕ) (q : ℕ) :
    (candidates weights q).length + 1 = 2 ^ q := by
  simpa only [candidates, List.length_flatMap, List.length_map, List.length_range] using
    pow_two_range_length q

theorem positiveDescriptors_length (weights : List ℕ) (q : ℕ) :
    (positiveDescriptors weights q).length + 1 ≤ 2 ^ q := by
  have h := List.length_filter_le (fun v : PrefixDescriptor => decide (0 < v.totalMass))
    (candidates weights q)
  have hc := candidates_length weights q
  dsimp only [positiveDescriptors]
  omega

theorem produce_length_le_twice (weights : List ℕ) (hne : 0 < weights.length) :
    (produce weights).length + 1 ≤ 2 * weights.length :=
  (positiveDescriptors_length weights (width weights)).trans (padded_width_le_twice_length weights hne)

@[simp] theorem width_empty : width [] = 0 := by simp [width]

@[simp] theorem width_singleton (w : ℕ) : width [w] = 0 := by simp [width]

@[simp] theorem produce_empty : produce [] = [] := by
  simp [produce, positiveDescriptors, candidates]

@[simp] theorem produce_singleton (w : ℕ) : produce [w] = [] := by
  simp [produce, positiveDescriptors, candidates]

theorem mass_empty (q depth label : ℕ) : mass [] q depth label = 0 := by
  simp [mass]

end QuantumAlgorithmResearch.DenseHistory.TaylorPrefixMasses
