import QuantumAlgorithmResearch.DenseHistory.IntegerReadout
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fin.Basic
import Init.Data.Fin.Fold
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ShadowModels.SampleBudget
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Clear the actually computed dyadic table once, then process each record
with signed integer additions. `Fin.foldl` retains an accumulator and reads
successive indices, without constructing a list of records. The outer fold
stores only group sums. This describes additional postprocessing working data;
it does not provide a streaming physical controller or exclude storage owned by
the input reader. Payload counters do not price primitive bit time, control,
addressing, bookkeeping, or selection heap allocation. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

def clearDyadicScalar (F : ℕ) (x : ℚ) : ℤ :=
  x.num * (((F / x.den : ℕ) : ℤ))

structure ClearedLocalTable where
  denominator : ℕ
  ff : ℤ × ℤ
  ft : ℤ × ℤ
  tf : ℤ × ℤ
  tt : ℤ × ℤ
  deriving Repr

def clearIntegerLocalTable (F : ℕ) (t : IntegerLocalTable) : ClearedLocalTable :=
  ⟨F, (clearDyadicScalar F t.ff.1, clearDyadicScalar F t.ff.2),
    (clearDyadicScalar F t.ft.1, clearDyadicScalar F t.ft.2),
    (clearDyadicScalar F t.tf.1, clearDyadicScalar F t.tf.2),
    (clearDyadicScalar F t.tt.1, clearDyadicScalar F t.tt.2)⟩

def buildClearedLocalTable (h l r T Δ τ : ℚ) : ClearedLocalTable :=
  let F := 2 ^ (coefficientOutputBits τ)
  let t := buildIntegerLocalTable h l r T Δ τ
  clearIntegerLocalTable F t

def readClearedLocalTable (t : ClearedLocalTable) : Bool × Bool → ℤ × ℤ
  | (false, false) => t.ff
  | (false, true) => t.ft
  | (true, false) => t.tf
  | (true, true) => t.tt

def clearedMagnitude (t : ClearedLocalTable) : ℕ :=
  max (max t.ff.1.natAbs t.ff.2.natAbs)
    (max (max t.ft.1.natAbs t.ft.2.natAbs)
      (max (max t.tf.1.natAbs t.tf.2.natAbs) (max t.tt.1.natAbs t.tt.2.natAbs)))

abbrev CachedRecord := Bool × (Bool × (Bool × Bool))

def integerCachedScore (t : ClearedLocalTable) (o : CachedRecord) : ℤ :=
  let a := readClearedLocalTable t o.2.2
  let v := if o.1 then -a.2 else a.1
  let twice := v + v
  if o.2.1 then -twice else twice

structure IntegerAccumulator where
  value : ℤ
  reads : ℕ
  scoreAdds : ℕ
  accumulatorAdds : ℕ
  negations : ℕ
  deriving Repr

def integerAccumulatorInitial : IntegerAccumulator := ⟨0, 0, 0, 0, 0⟩

/-- One new record updates the current sum and is not retained in the state. -/
def integerAccumulatorStep (t : ClearedLocalTable) (z : IntegerAccumulator)
    (o : CachedRecord) : IntegerAccumulator :=
  let v := integerCachedScore t o
  ⟨z.value + v, z.reads + 1, z.scoreAdds + 1, z.accumulatorAdds + 1,
    z.negations + o.1.toNat + o.2.1.toNat⟩

def integerGroupSum (t : ClearedLocalTable) {L : ℕ}
    (ω : Fin L → CachedRecord) : IntegerAccumulator :=
  Fin.foldl L (fun z i => integerAccumulatorStep t z (ω i)) integerAccumulatorInitial

def integerGroupPrefix (t : ClearedLocalTable) {L : ℕ}
    (ω : Fin L → CachedRecord) (k : ℕ) (hk : k ≤ L) : IntegerAccumulator :=
  integerGroupSum t (fun i : Fin k => ω (i.castLE hk))

structure IntegerGroups where
  sumsRev : List ℤ
  groups : ℕ
  reads : ℕ
  scoreAdds : ℕ
  accumulatorAdds : ℕ
  negations : ℕ
  deriving Repr

def integerGroupsInitial : IntegerGroups := ⟨[], 0, 0, 0, 0, 0⟩

def integerGroups (t : ClearedLocalTable) (L M : ℕ)
    (ω : Fin M → Fin L → CachedRecord) : IntegerGroups :=
  Fin.foldl M (fun z j =>
    let g := integerGroupSum t (ω j)
    ⟨g.value :: z.sumsRev, z.groups + 1, z.reads + g.reads,
      z.scoreAdds + g.scoreAdds, z.accumulatorAdds + g.accumulatorAdds,
      z.negations + g.negations⟩) integerGroupsInitial

def integerGroupSelection (t : ClearedLocalTable) (L radius : ℕ)
    (ω : Fin (2 * radius + 1) → Fin L → CachedRecord) : ℤ × ℕ :=
  let z := integerGroups t L (2 * radius + 1) ω
  let a := qSelect (z.sumsRev.map (fun v : ℤ => (v : ℚ))) radius
  (a.1.num, a.2)

def clearedLocalEstimate (h l r T Δ τ : ℚ) (L radius : ℕ)
    (ω : Fin (2 * radius + 1) → Fin L → CachedRecord) : ℚ :=
  let t := buildClearedLocalTable h l r T Δ τ
  let a := integerGroupSelection t L radius ω
  (a.1 : ℚ) / ((L * t.denominator : ℕ) : ℚ)

theorem dyadic_floor_den_dvd (q : ℕ) (x : ℚ) : (dyadicFloor q x).den ∣ 2 ^ q := by
  apply Int.natCast_dvd_natCast.mp
  simpa only [dyadicFloor, Rat.divInt_eq_div, Int.cast_natCast, Int.cast_pow,
    Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] using
    Rat.den_dvd ⌊x * (2 : ℚ) ^ q⌋ ((2 ^ q : ℕ) : ℤ)

private theorem clear_scalar_eq (F : ℕ) (x : ℚ) (hF : 0 < F) (hx : x.den ∣ F) :
    (clearDyadicScalar F x : ℚ) / (F : ℚ) = x := by
  have hFq : (F : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hF
  have hdq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hquot : ((F / x.den : ℕ) : ℚ) = (F : ℚ) / (x.den : ℚ) := by
    apply (eq_div_iff hdq).mpr
    exact_mod_cast Nat.div_mul_cancel hx
  simp only [clearDyadicScalar, Int.cast_mul, Int.cast_natCast]
  rw [hquot]
  calc
    _ = (x.num : ℚ) / (x.den : ℚ) := by field_simp [hFq, hdq] <;> ring
    _ = x := Rat.num_div_den x

private theorem integer_coeff_den_dvd (b T Δ τ : ℚ) :
    (integerAutomaticIsingCoeff b T Δ τ).1.den ∣ 2 ^ (coefficientOutputBits τ) ∧
      (integerAutomaticIsingCoeff b T Δ τ).2.den ∣ 2 ^ (coefficientOutputBits τ) := by
  unfold integerAutomaticIsingCoeff
  split_ifs with hb
  · exact ⟨dyadic_floor_den_dvd _ _, by simp⟩
  · exact ⟨dyadic_floor_den_dvd _ _, dyadic_floor_den_dvd _ _⟩

theorem cleared_local_table_eq (h l r T Δ τ : ℚ) (s : Bool × Bool) :
    ((readClearedLocalTable (buildClearedLocalTable h l r T Δ τ) s).1 : ℚ) /
        (2 : ℚ) ^ (coefficientOutputBits τ) =
      (readIntegerLocalTable (buildIntegerLocalTable h l r T Δ τ) s).1 ∧
    ((readClearedLocalTable (buildClearedLocalTable h l r T Δ τ) s).2 : ℚ) /
        (2 : ℚ) ^ (coefficientOutputBits τ) =
      (readIntegerLocalTable (buildIntegerLocalTable h l r T Δ τ) s).2 := by
  have he (b : ℚ) :
      ((clearDyadicScalar (2 ^ coefficientOutputBits τ)
          (integerAutomaticIsingCoeff b T Δ τ).1 : ℤ) : ℚ) /
          (2 : ℚ) ^ coefficientOutputBits τ = (integerAutomaticIsingCoeff b T Δ τ).1 ∧
      ((clearDyadicScalar (2 ^ coefficientOutputBits τ)
          (integerAutomaticIsingCoeff b T Δ τ).2 : ℤ) : ℚ) /
          (2 : ℚ) ^ coefficientOutputBits τ = (integerAutomaticIsingCoeff b T Δ τ).2 := by
    obtain ⟨hr, hi⟩ := integer_coeff_den_dvd b T Δ τ
    constructor
    · simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        clear_scalar_eq (2 ^ coefficientOutputBits τ) _ (by positivity) hr
    · simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        clear_scalar_eq (2 ^ coefficientOutputBits τ) _ (by positivity) hi
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;>
    simpa only [readClearedLocalTable, buildClearedLocalTable, clearIntegerLocalTable,
      readIntegerLocalTable, buildIntegerLocalTable] using he _

private theorem cleared_lookup_bound (t : ClearedLocalTable) (s : Bool × Bool) :
    (readClearedLocalTable t s).1.natAbs ≤ clearedMagnitude t ∧
      (readClearedLocalTable t s).2.natAbs ≤ clearedMagnitude t := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> simp [readClearedLocalTable, clearedMagnitude, le_max_iff]

theorem integer_cached_score_bound (t : ClearedLocalTable) (o : CachedRecord) :
    (integerCachedScore t o).natAbs ≤ 2 * clearedMagnitude t := by
  let a := readClearedLocalTable t o.2.2
  let v := if o.1 then -a.2 else a.1
  have hv : v.natAbs ≤ clearedMagnitude t := by
    have h := cleared_lookup_bound t o.2.2
    by_cases ha : o.1
    · simpa only [v, if_pos ha, Int.natAbs_neg] using h.2
    · simpa only [v, if_neg ha] using h.1
  have htwice : (v + v).natAbs ≤ 2 * clearedMagnitude t := by
    exact (Int.natAbs_add_le v v).trans (by omega)
  change (if o.2.1 then -(v + v) else v + v).natAbs ≤ _
  cases o.2.1 <;> simpa only [Bool.false_eq_true, if_false, if_true,
    Int.natAbs_neg] using htwice

private theorem nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  calc
    a * b ≤ a * 2 ^ b.size := Nat.mul_le_mul_left _ (Nat.lt_size_self b).le
    _ < 2 ^ a.size * 2 ^ b.size :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity)
    _ = 2 ^ (a.size + b.size) := (pow_add _ _ _).symm

theorem integer_cached_score_size (t : ClearedLocalTable) (o : CachedRecord) :
    (integerCachedScore t o).natAbs.size ≤ (clearedMagnitude t).size + 2 := by
  have h := (Nat.size_le_size (integer_cached_score_bound t o)).trans
    (nat_size_mul_le 2 (clearedMagnitude t))
  simpa only [show (2 : ℕ).size = 2 from rfl, Nat.add_comm] using h

private theorem integer_fold_spec (t : ClearedLocalTable) (L : ℕ)
    (ω : Fin L → CachedRecord) (z₀ : IntegerAccumulator) :
    let z := Fin.foldl L (fun z i => integerAccumulatorStep t z (ω i)) z₀
    z.value = z₀.value + ∑ i, integerCachedScore t (ω i) ∧
    z.reads = z₀.reads + L ∧ z.scoreAdds = z₀.scoreAdds + L ∧
    z.accumulatorAdds = z₀.accumulatorAdds + L ∧
    z.negations = z₀.negations + ∑ i, ((ω i).1.toNat + (ω i).2.1.toNat) := by
  induction L generalizing z₀ with
  | zero => simp
  | succ L ih =>
    rw [Fin.foldl_succ]
    have h := ih (fun i => ω i.succ) (integerAccumulatorStep t z₀ (ω 0))
    simpa only [integerAccumulatorStep, Fin.sum_univ_succ, add_assoc, Nat.add_assoc,
      Nat.add_comm 1 L] using h

theorem integer_group_spec (t : ClearedLocalTable) (L : ℕ) (ω : Fin L → CachedRecord) :
    let z := integerGroupSum t ω
    z.value = ∑ i, integerCachedScore t (ω i) ∧ z.reads = L ∧ z.scoreAdds = L ∧
      z.accumulatorAdds = L ∧ z.negations = ∑ i, ((ω i).1.toNat + (ω i).2.1.toNat) := by
  simpa only [integerGroupSum, integerAccumulatorInitial, zero_add] using
    integer_fold_spec t L ω integerAccumulatorInitial

private theorem integer_group_abs_bound (t : ClearedLocalTable) (L : ℕ)
    (ω : Fin L → CachedRecord) :
    (integerGroupSum t ω).value.natAbs ≤ 2 * L * clearedMagnitude t := by
  rw [(integer_group_spec t L ω).1]
  calc
    (∑ i, integerCachedScore t (ω i)).natAbs ≤
        ∑ i : Fin L, (integerCachedScore t (ω i)).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _i : Fin L, 2 * clearedMagnitude t :=
      Finset.sum_le_sum (fun i _ => integer_cached_score_bound t (ω i))
    _ = 2 * L * clearedMagnitude t := by simp; ring

theorem integer_group_prefix_size (t : ClearedLocalTable) (L k : ℕ)
    (ω : Fin L → CachedRecord) (hk : k ≤ L) :
    (integerGroupPrefix t ω k hk).value.natAbs.size ≤
      (clearedMagnitude t).size + L.size + 2 := by
  have h := integer_group_abs_bound t k (fun i : Fin k => ω (i.castLE hk))
  have hb : 2 * k * clearedMagnitude t ≤ 2 * L * clearedMagnitude t :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
  have hsize := (Nat.size_le_size (h.trans hb)).trans (nat_size_mul_le (2 * L) (clearedMagnitude t))
  have hprod := nat_size_mul_le 2 L
  change (integerGroupSum t (fun i : Fin k => ω (i.castLE hk))).value.natAbs.size ≤
    (clearedMagnitude t).size + L.size + 2
  have htwo : (2 : ℕ).size = 2 := rfl
  rw [htwo] at hprod
  omega

private theorem integer_group_value_size (t : ClearedLocalTable) (L : ℕ)
    (ω : Fin L → CachedRecord) :
    (integerGroupSum t ω).value.natAbs.size ≤ (clearedMagnitude t).size + L.size + 2 := by
  have h := (Nat.size_le_size (integer_group_abs_bound t L ω)).trans
    (nat_size_mul_le (2 * L) (clearedMagnitude t))
  have hprod := nat_size_mul_le 2 L
  have htwo : (2 : ℕ).size = 2 := rfl
  rw [htwo] at hprod
  omega

private theorem integer_group_negations (t : ClearedLocalTable) (L : ℕ)
    (ω : Fin L → CachedRecord) : (integerGroupSum t ω).negations ≤ 2 * L := by
  rw [(integer_group_spec t L ω).2.2.2.2]
  calc
    ∑ i : Fin L, ((ω i).1.toNat + (ω i).2.1.toNat) ≤ ∑ _i : Fin L, 2 := by
      apply Finset.sum_le_sum
      intro i _
      cases (ω i).1 <;> cases (ω i).2.1 <;> decide
    _ = 2 * L := by simp; omega

private theorem integer_groups_fold_spec (t : ClearedLocalTable) (L M : ℕ)
    (ω : Fin M → Fin L → CachedRecord) (z₀ : IntegerGroups) :
    let z := Fin.foldl M (fun z j =>
      let g := integerGroupSum t (ω j)
      (⟨g.value :: z.sumsRev, z.groups + 1, z.reads + g.reads,
        z.scoreAdds + g.scoreAdds, z.accumulatorAdds + g.accumulatorAdds,
        z.negations + g.negations⟩ : IntegerGroups)) z₀
    z.sumsRev = (List.ofFn (fun j => (integerGroupSum t (ω j)).value)).reverse ++ z₀.sumsRev ∧
    z.groups = z₀.groups + M ∧ z.reads = z₀.reads + M * L ∧
    z.scoreAdds = z₀.scoreAdds + M * L ∧ z.accumulatorAdds = z₀.accumulatorAdds + M * L ∧
    z.negations = z₀.negations + ∑ j, (integerGroupSum t (ω j)).negations := by
  induction M generalizing z₀ with
  | zero => simp
  | succ M ih =>
    rw [Fin.foldl_succ]
    let g := integerGroupSum t (ω 0)
    have h := ih (fun i => ω i.succ)
      ⟨g.value :: z₀.sumsRev, z₀.groups + 1, z₀.reads + g.reads,
        z₀.scoreAdds + g.scoreAdds, z₀.accumulatorAdds + g.accumulatorAdds,
        z₀.negations + g.negations⟩
    have hr : g.reads = L := (integer_group_spec t L (ω 0)).2.1
    have hs : g.scoreAdds = L := (integer_group_spec t L (ω 0)).2.2.1
    have ha : g.accumulatorAdds = L := (integer_group_spec t L (ω 0)).2.2.2.1
    simpa only [g, hr, hs, ha, List.ofFn_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, Fin.sum_univ_succ, Nat.succ_mul, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using h

theorem integer_groups_spec (t : ClearedLocalTable) (L M : ℕ)
    (ω : Fin M → Fin L → CachedRecord) :
    let z := integerGroups t L M ω
    z.sumsRev = (List.ofFn (fun j => (integerGroupSum t (ω j)).value)).reverse ∧
    z.sumsRev.length = M ∧ z.groups = M ∧ z.reads = M * L ∧
    z.scoreAdds = M * L ∧ z.accumulatorAdds = M * L ∧ z.negations ≤ 2 * (M * L) := by
  have h := integer_groups_fold_spec t L M ω integerGroupsInitial
  simp only [integerGroupsInitial, List.append_nil, zero_add] at h
  change (integerGroups t L M ω).sumsRev = _ ∧ _
  obtain ⟨hl, hg, hr, hs, ha, hn⟩ := h
  have hl' : (integerGroups t L M ω).sumsRev =
      (List.ofFn (fun j => (integerGroupSum t (ω j)).value)).reverse := hl
  have hn' : (integerGroups t L M ω).negations =
      ∑ j, (integerGroupSum t (ω j)).negations := hn
  have hlength : (integerGroups t L M ω).sumsRev.length = M := by
    rw [hl', List.length_reverse, List.length_ofFn]
  refine ⟨hl, hlength, hg, hr, hs, ha, ?_⟩
  rw [hn']
  calc
    ∑ j : Fin M, (integerGroupSum t (ω j)).negations ≤ ∑ _j : Fin M, 2 * L :=
      Finset.sum_le_sum (fun j _ => integer_group_negations t L (ω j))
    _ = 2 * (M * L) := by simp; ring

theorem integer_groups_member_size (t : ClearedLocalTable) (L M : ℕ)
    (ω : Fin M → Fin L → CachedRecord) (a : ℤ)
    (ha : a ∈ (integerGroups t L M ω).sumsRev) :
    a.natAbs.size ≤ (clearedMagnitude t).size + L.size + 2 := by
  rw [(integer_groups_spec t L M ω).1] at ha
  simp only [List.mem_reverse, List.mem_ofFn] at ha
  obtain ⟨j, rfl⟩ := ha
  exact integer_group_value_size t L (ω j)

private theorem integer_selection_mem (t : ClearedLocalTable) (L radius : ℕ)
    (ω : Fin (2 * radius + 1) → Fin L → CachedRecord) :
    (qSelect ((integerGroups t L (2 * radius + 1) ω).sumsRev.map
      (fun v : ℤ => (v : ℚ))) radius).1 ∈
      (integerGroups t L (2 * radius + 1) ω).sumsRev.map (fun v : ℤ => (v : ℚ)) := by
  have hlen := (integer_groups_spec t L (2 * radius + 1) ω).2.1
  apply (qSelectFuel_rank _ _ _ ?_).1
  simp only [List.length_map, hlen]
  omega

/-- All selection inputs are canonical integer casts with denominator one.
The selected value comes from this actual finite list, including duplicates. -/
theorem integer_selection_domain (t : ClearedLocalTable) (L radius : ℕ)
    (ω : Fin (2 * radius + 1) → Fin L → CachedRecord) :
    let a := qSelect ((integerGroups t L (2 * radius + 1) ω).sumsRev.map
      (fun v : ℤ => (v : ℚ))) radius
    a.1.den = 1 ∧ (a.1.num : ℚ) = a.1 := by
  dsimp only
  obtain ⟨a, _, ha⟩ := List.mem_map.mp (integer_selection_mem t L radius ω)
  rw [← ha]
  simp only [Rat.den_intCast, Rat.num_intCast, and_self]

theorem integer_selection_comparisons (t : ClearedLocalTable) (L radius : ℕ)
    (ω : Fin (2 * radius + 1) → Fin L → CachedRecord) :
    (integerGroupSelection t L radius ω).2 ≤ 10000 * (2 * radius + 1) := by
  have hlen := (integer_groups_spec t L (2 * radius + 1) ω).2.1
  simpa only [integerGroupSelection, qSelect, List.length_map, hlen] using
    rational_selection_sufficient_fuel_linear_comparisons
      (((integerGroups t L (2 * radius + 1) ω).sumsRev.map (fun v : ℤ => (v : ℚ))).length)
      radius ((integerGroups t L (2 * radius + 1) ω).sumsRev.map (fun v : ℤ => (v : ℚ))) le_rfl

theorem integer_selection_size (t : ClearedLocalTable) (L radius : ℕ)
    (ω : Fin (2 * radius + 1) → Fin L → CachedRecord) :
    (integerGroupSelection t L radius ω).1.natAbs.size ≤
      (clearedMagnitude t).size + L.size + 2 := by
  obtain ⟨a, ha, he⟩ := List.mem_map.mp (integer_selection_mem t L radius ω)
  change ((qSelect ((integerGroups t L (2 * radius + 1) ω).sumsRev.map
    (fun v : ℤ => (v : ℚ))) radius).1.num).natAbs.size ≤ _
  rw [← he, Rat.num_intCast]
  exact integer_groups_member_size t L (2 * radius + 1) ω a ha

theorem cleared_integer_score_eq (h l r T Δ τ : ℚ) (o : CachedRecord) :
    (integerCachedScore (buildClearedLocalTable h l r T Δ τ) o : ℚ) /
        (2 : ℚ) ^ (coefficientOutputBits τ) =
      rationalPauliScore (readIntegerLocalTable (buildIntegerLocalTable h l r T Δ τ)) o := by
  obtain ⟨a,z,s⟩ := o
  obtain ⟨hc, hd⟩ := cleared_local_table_eq h l r T Δ τ s
  cases a <;> cases z <;>
    simp only [integerCachedScore, rationalPauliScore, Bool.false_eq_true, if_false,
      if_true, Int.cast_neg, Int.cast_add, add_div, neg_div, hc, hd] <;> ring

private theorem cleared_group_mean_eq (h l r T Δ τ : ℚ) (L : ℕ)
    (ω : Fin L → CachedRecord) :
    ((integerGroupSum (buildClearedLocalTable h l r T Δ τ) ω).value : ℚ) /
        ((L * (buildClearedLocalTable h l r T Δ τ).denominator : ℕ) : ℚ) =
      rationalPauliMean (readIntegerLocalTable (buildIntegerLocalTable h l r T Δ τ)) ω := by
  rw [(integer_group_spec (buildClearedLocalTable h l r T Δ τ) L ω).1]
  simp only [Int.cast_sum, Nat.cast_mul, rationalPauliMean]
  have hden : ((buildClearedLocalTable h l r T Δ τ).denominator : ℚ) =
      (2 : ℚ) ^ coefficientOutputBits τ := by
    simp only [buildClearedLocalTable, clearIntegerLocalTable, Nat.cast_pow, Nat.cast_ofNat]
  rw [hden, mul_comm (L : ℚ), div_mul_eq_div_div, Finset.sum_div]
  simp_rw [cleared_integer_score_eq]

private theorem qrank_div (xs : List ℚ) (k : ℕ) (p D : ℚ) (hD : 0 < D)
    (hp : QRank xs k p) : QRank (xs.map (fun x => x / D)) k (p / D) := by
  refine ⟨List.mem_map_of_mem hp.1, ?_, ?_⟩
  · simpa only [List.filter_map, Function.comp_def, div_lt_div_iff_of_pos_right hD,
      List.length_map] using hp.2.1
  · simpa only [List.filter_map, Function.comp_def, div_le_div_iff_of_pos_right hD,
      List.length_map] using hp.2.2

theorem cleared_local_estimate_eq (h l r T Δ τ : ℚ) (L radius : ℕ)
    (ω : Fin (2 * radius + 1) → Fin L → CachedRecord) (hL : 0 < L) :
    clearedLocalEstimate h l r T Δ τ L radius ω =
      (rationalPauliMedian (readIntegerLocalTable (buildIntegerLocalTable h l r T Δ τ))
        L radius ω).1 := by
  let t := buildClearedLocalTable h l r T Δ τ
  let D : ℚ := ((L * t.denominator : ℕ) : ℚ)
  let xs := (integerGroups t L (2 * radius + 1) ω).sumsRev.map (fun v : ℤ => (v : ℚ))
  let ys := List.ofFn (fun j => rationalPauliMean
    (readIntegerLocalTable (buildIntegerLocalTable h l r T Δ τ)) (ω j))
  have hD : 0 < D := by
    change (0 : ℚ) < ((L * 2 ^ coefficientOutputBits τ : ℕ) : ℚ)
    exact_mod_cast Nat.mul_pos hL (Nat.pow_pos (by decide))
  have hscaled : xs.map (fun x => x / D) = ys.reverse := by
    have hg := (integer_groups_spec t L (2 * radius + 1) ω).1
    simp only [xs, hg, List.map_reverse, List.map_map, List.map_ofFn, Function.comp_def]
    apply congrArg List.reverse
    apply congrArg List.ofFn
    funext j
    exact cleared_group_mean_eq h l r T Δ τ L (ω j)
  have hkx : radius < xs.length := by
    simp only [xs, List.length_map, (integer_groups_spec t L (2 * radius + 1) ω).2.1]
    omega
  have hky : radius < ys.length := by simp only [ys, List.length_ofFn]; omega
  have hp := qrank_div xs radius (qSelect xs radius).1 D hD
    (qSelectFuel_rank xs.length radius xs hkx)
  rw [hscaled] at hp
  have hp' : QRank ys radius ((qSelect xs radius).1 / D) :=
    qRank_perm (List.reverse_perm ys) hp
  have hq : QRank ys radius (qSelect ys radius).1 := qSelectFuel_rank ys.length radius ys hky
  have he := qRank_unique hp' hq
  change ((qSelect xs radius).1.num : ℚ) / D = (qSelect ys radius).1
  rw [(integer_selection_domain t L radius ω).2]
  exact he

/-- The rational wrappers passed to selection have denominator one. Native
comparison cross-products therefore have the same raw widths as the sums. -/
theorem integer_selection_input_domain (t : ClearedLocalTable) (L radius : ℕ)
    (ω : Fin (2 * radius + 1) → Fin L → CachedRecord) (x : ℚ)
    (hx : x ∈ (integerGroups t L (2 * radius + 1) ω).sumsRev.map
      (fun v : ℤ => (v : ℚ))) :
    x.den = 1 ∧ x.num.natAbs.size ≤ (clearedMagnitude t).size + L.size + 2 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  simp only [Rat.den_intCast, Rat.num_intCast, true_and]
  exact integer_groups_member_size t L (2 * radius + 1) ω a ha

private theorem cleared_coefficient_real_bound (h l r T τ : ℚ)
    (hcheck : checkLocalFieldGap h l r = true) (hτ : 0 < τ) (s : Bool × Bool) :
    let Δ := localFieldGap h l r
    let x := readIntegerLocalTable (buildIntegerLocalTable h l r T Δ τ) s
    |(x.1 : ℝ)| ≤ 1 / (Δ : ℝ) + 2 * (τ : ℝ) ∧
      |(x.2 : ℝ)| ≤ 1 / (Δ : ℝ) + 2 * (τ : ℝ) := by
  let Δ := localFieldGap h l r
  let f := rationalNeighborField h l r
  let c := fun s => ((readIntegerLocalTable (buildIntegerLocalTable h l r T Δ τ) s).1 : ℝ)
  let d := fun s => ((readIntegerLocalTable (buildIntegerLocalTable h l r T Δ τ) s).2 : ℝ)
  let A := min |(T : ℝ)| (1 / (Δ : ℝ))
  have hΔq : 0 < Δ := of_decide_eq_true hcheck
  have hΔr : 0 < (Δ : ℝ) := by exact_mod_cast hΔq
  have hτr : 0 ≤ (τ : ℝ) := by exact_mod_cast hτ.le
  have hgap (s : Bool × Bool) : (Δ : ℝ) ≤ |(f s : ℝ)| := by
    have hh := (Rat.cast_le (K := ℝ)).mpr (local_field_gap_bound h l r s)
    simpa only [Rat.cast_abs] using hh
  have hp : 1 / (2 : ℝ) ^ coefficientOutputBits τ +
      (1 / (2 : ℝ) ^ coefficientPhaseBits Δ τ) / (2 * (Δ : ℝ)) ≤ (τ : ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr (coefficient_precision_valid Δ τ hΔq hτ)
    push_cast at hh
    exact hh
  have hc (s : Bool × Bool) :
      |c s - isingCosCoeff (fun s => (f s : ℝ)) (T : ℝ) s| ≤ (τ : ℝ) := by
    have hh := (digital_ising_field_error f T (coefficientPhaseBits Δ τ)
      (coefficientOutputBits τ) (Δ : ℝ) (τ : ℝ) hΔr hgap hp s).1
    dsimp only [c]
    rw [integer_local_table_eq]
    exact hh
  have hd (s : Bool × Bool) :
      |d s - isingSinCoeff (fun s => (f s : ℝ)) (T : ℝ) s| ≤ (τ : ℝ) := by
    have hh := (digital_ising_field_error f T (coefficientPhaseBits Δ τ)
      (coefficientOutputBits τ) (Δ : ℝ) (τ : ℝ) hΔr hgap hp s).2
    dsimp only [d]
    rw [integer_local_table_eq]
    exact hh
  have hA : 0 ≤ A := le_min (abs_nonneg _) (by positivity)
  have hcoeff : c s ^ 2 + d s ^ 2 ≤ (A + 2 * (τ : ℝ)) ^ 2 :=
    pauli_coefficient_radius (isingCosCoeff (fun s => (f s : ℝ)) (T : ℝ))
      (isingSinCoeff (fun s => (f s : ℝ)) (T : ℝ)) c d A (τ : ℝ) hA hτr
      (ising_coeff_radius_bound (fun s => (f s : ℝ)) (T : ℝ) (Δ : ℝ) hΔr hgap) hc hd s
  have hcs : |c s| ≤ A + 2 * (τ : ℝ) := by
    nlinarith [sq_nonneg (d s), sq_abs (c s), abs_nonneg (c s)]
  have hds : |d s| ≤ A + 2 * (τ : ℝ) := by
    nlinarith [sq_nonneg (c s), sq_abs (d s), abs_nonneg (d s)]
  have hrad : A + 2 * (τ : ℝ) ≤ 1 / (Δ : ℝ) + 2 * (τ : ℝ) := by
    have hh : A ≤ 1 / (Δ : ℝ) := min_le_right _ _
    linarith
  exact ⟨hcs.trans hrad, hds.trans hrad⟩

theorem cleared_gap_magnitude_size (h l r T τ : ℚ)
    (hcheck : checkLocalFieldGap h l r = true) (hτ : 0 < τ) :
    let Δ := localFieldGap h l r
    let q := coefficientOutputBits τ
    let t := buildClearedLocalTable h l r T Δ τ
    (clearedMagnitude t).size ≤ q + phaseScale (1 / Δ + 2 * τ) + 1 := by
  let Δ := localFieldGap h l r
  let q := coefficientOutputBits τ
  let R : ℚ := 1 / Δ + 2 * τ
  let k := phaseScale R
  let t := buildClearedLocalTable h l r T Δ τ
  have hΔq : 0 < Δ := of_decide_eq_true hcheck
  have hR : 0 < R := by dsimp only [R]; positivity
  have hscale : 1 / (Δ : ℝ) + 2 * (τ : ℝ) ≤ (2 : ℝ) ^ k := by
    have hh := phase_scale_valid R
    rw [abs_of_pos hR] at hh
    have hr := (Rat.cast_le (K := ℝ)).mpr hh
    have hh' : 1 / (Δ : ℝ) + 2 * (τ : ℝ) ≤ (2 : ℝ) ^ k / 2 := by
      simpa only [R, k, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_one,
        Rat.cast_ofNat, Rat.cast_pow] using hr
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
  have hpair (s : Bool × Bool) :
      (readClearedLocalTable t s).1.natAbs ≤ 2 ^ (q + k) ∧
        (readClearedLocalTable t s).2.natAbs ≤ 2 ^ (q + k) := by
    have hcoeff := cleared_coefficient_real_bound h l r T τ hcheck hτ s
    have he := cleared_local_table_eq h l r T Δ τ s
    have hre := congrArg (fun x : ℚ => (x : ℝ)) he.1
    have him := congrArg (fun x : ℚ => (x : ℝ)) he.2
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] at hre him
    have hF : (0 : ℝ) < 2 ^ q := by positivity
    have bound (a : ℤ) (x : ℝ) (hx : |x| ≤ 1 / (Δ : ℝ) + 2 * (τ : ℝ))
        (heq : (a : ℝ) / (2 : ℝ) ^ q = x) : a.natAbs ≤ 2 ^ (q + k) := by
      have ha : |(a : ℝ)| ≤ (1 / (Δ : ℝ) + 2 * (τ : ℝ)) * (2 : ℝ) ^ q := by
        rw [← heq, abs_div, abs_of_pos hF] at hx
        exact (div_le_iff₀ hF).mp hx
      have hreal : |(a : ℝ)| ≤ (2 : ℝ) ^ (q + k) := by
        calc
          _ ≤ (1 / (Δ : ℝ) + 2 * (τ : ℝ)) * (2 : ℝ) ^ q := ha
          _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ q := mul_le_mul_of_nonneg_right hscale hF.le
          _ = (2 : ℝ) ^ (q + k) := by rw [← pow_add, Nat.add_comm]
      have hi : |a| ≤ ((2 ^ (q + k) : ℕ) : ℤ) := by exact_mod_cast hreal
      apply Int.ofNat_le.mp
      simpa only [Int.natCast_natAbs] using hi
    exact ⟨bound _ _ hcoeff.1 hre, bound _ _ hcoeff.2 him⟩
  have hff := hpair (false,false)
  have hft := hpair (false,true)
  have htf := hpair (true,false)
  have htt := hpair (true,true)
  simp only [readClearedLocalTable] at hff hft htf htt
  have hK : clearedMagnitude t ≤ 2 ^ (q + k) :=
    max_le (max_le hff.1 hff.2)
      (max_le (max_le hft.1 hft.2) (max_le (max_le htf.1 htf.2) (max_le htt.1 htt.2)))
  exact (Nat.size_le_size hK).trans_eq (Nat.size_pow (n := q + k))

private theorem ratio_den_dvd (a : ℤ) (D : ℕ) :
    ((a : ℚ) / (D : ℚ)).den ∣ D := by
  apply Int.natCast_dvd_natCast.mp
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd a (D : ℤ)

private theorem ratio_num_abs_le (a : ℤ) (D : ℕ) (hD : 0 < D) :
    ((a : ℚ) / (D : ℚ)).num.natAbs ≤ a.natAbs := by
  have he : (a : ℚ) / (D : ℚ) = Rat.divInt a (D : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
  have hDi : (0 : ℤ) < D := by exact_mod_cast hD
  rw [he, Rat.num_divInt, Int.sign_eq_one_of_pos hDi, one_mul]
  exact Int.natAbs_ediv_le_natAbs _ _

theorem cleared_estimate_den_dvd (h l r T Δ τ : ℚ) (L radius : ℕ)
    (ω : Fin (2 * radius + 1) → Fin L → CachedRecord) :
    (clearedLocalEstimate h l r T Δ τ L radius ω).den ∣ L * 2 ^ coefficientOutputBits τ := by
  exact ratio_den_dvd _ _

theorem cleared_estimate_den_size (h l r T Δ τ : ℚ) (L radius : ℕ)
    (ω : Fin (2 * radius + 1) → Fin L → CachedRecord) (hL : 0 < L) :
    (clearedLocalEstimate h l r T Δ τ L radius ω).den.size ≤
      L.size + coefficientOutputBits τ + 1 := by
  have hD : 0 < L * 2 ^ coefficientOutputBits τ := Nat.mul_pos hL (Nat.pow_pos (by decide))
  have hd := Nat.le_of_dvd hD (cleared_estimate_den_dvd h l r T Δ τ L radius ω)
  have hh := (Nat.size_le_size hd).trans (nat_size_mul_le L (2 ^ coefficientOutputBits τ))
  simpa only [Nat.size_pow, Nat.add_assoc] using hh

theorem cleared_estimate_num_size (h l r T Δ τ : ℚ) (L radius : ℕ)
    (ω : Fin (2 * radius + 1) → Fin L → CachedRecord) (hL : 0 < L) :
    (clearedLocalEstimate h l r T Δ τ L radius ω).num.natAbs.size ≤
      (clearedMagnitude (buildClearedLocalTable h l r T Δ τ)).size + L.size + 2 := by
  let t := buildClearedLocalTable h l r T Δ τ
  have hD : 0 < L * t.denominator := by
    exact Nat.mul_pos hL (Nat.pow_pos (by decide))
  exact (Nat.size_le_size (ratio_num_abs_le (integerGroupSelection t L radius ω).1
    (L * t.denominator) hD)).trans (integer_selection_size t L radius ω)

def clearedIntegerChainEstimate {m : ℕ} (q : Fin (m + 1)) (h : Fin (m + 3) → ℚ)
    (J : Fin (m + 2) → ℚ) (T τ ε η : ℚ)
    (ω : Fin (readoutGroupCount η) →
      Fin (readoutGroupSize (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)) τ ε) →
        CachedRecord) : ℚ :=
  let h0 := h (centerSite q)
  let l := J q.castSucc
  let r := J q.succ
  let Δ := localFieldGap h0 l r
  clearedLocalEstimate h0 l r T Δ τ (readoutGroupSize Δ τ ε) (readoutMedianRadius η) ω

theorem cleared_chain_estimate_eq {m : ℕ} (q : Fin (m + 1)) (h : Fin (m + 3) → ℚ)
    (J : Fin (m + 2) → ℚ) (T τ ε η : ℚ)
    (ω : Fin (readoutGroupCount η) →
      Fin (readoutGroupSize (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)) τ ε) →
        CachedRecord) :
    clearedIntegerChainEstimate q h J T τ ε η ω = integerChainEstimate q h J T τ ε η ω := by
  exact cleared_local_estimate_eq _ _ _ _ _ _ _ _ ω
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))

/-- The output is generated by integer accumulation and integer-valued
selection; the failure weights remain the actual reset/prepare/observe maps. -/
theorem cleared_sequential_chain_epsilon {m : ℕ} (q : Fin (m + 1))
    (h : Fin (m + 3) → ℚ) (J : Fin (m + 2) → ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg (m + 3))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (zero : Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (B : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (hB : B ∈ Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) ℂ)
    (hprepare : ApplyGate B (Qatlib.Foundations.PureStateMath.Ket zero) = trialInput (relabelState (chainRegroup q) φ))
    (A : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) (hA : IsDensityOperator A)
    (T ε η : ℚ) (hcheck : checkLocalFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ) = true)
    (hε : 0 < ε) (hη : 0 < η)
    (hfidelity : Real.sqrt (1 - ‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖ ^ 2) ≤
      (ε : ℝ) / (16 * (min |(T : ℝ)|
        (1 / (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ) : ℝ)) + (ε : ℝ) / 4))) :
    let Δ := localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (readoutGroupCount η) → Fin (readoutGroupSize Δ (ε / 8) ε) → CachedRecord =>
        (ε : ℝ) < |(clearedIntegerChainEstimate q h J T (ε / 8) ε η ω : ℝ) -
          chainIntegral q (fun i => (h i : ℝ)) (fun e => (J e : ℝ)) ψ (T : ℝ)|),
      sequentialPauliMass zero B (readoutGroupSize Δ (ε / 8) ε) (readoutGroupCount η) ω A) ≤
        (η : ℝ) := by
  simpa only [cleared_chain_estimate_eq] using
    integer_sequential_chain_epsilon q h J ψ φ hψ hφ zero B hB hprepare A hA
      T ε η hcheck hε hη hfidelity

end QuantumAlgorithmResearch.DenseHistory
