module

public import QuantumAlgorithmResearch.QlsParallelDepth.BellRegister
public import QuantumAlgorithmResearch.QlsParallelDepth.LaneOverlay

/-!

Implement a coherent Bell join on one physical register with two
independent data words, one bridge register and one enable wire.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.BellJoinTape

open PhysicalTape

abbrev Wires (w : ℕ) := 3 * w + 1

def lane (w : ℕ) (k : Fin 3) : Register (Wires w) w where
  toFun i := ⟨k.val * w + i.val, by
    unfold Wires
    have hk := k.isLt
    have hi := i.isLt
    have hm := Nat.mul_le_mul_right w (show k.val ≤ 2 by omega)
    omega⟩
  inj' := fun x y h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def flag (w : ℕ) : Fin (Wires w) := ⟨3 * w, by unfold Wires; omega⟩

private theorem range_lane (w : ℕ) (k : Fin 3) (i : Fin (Wires w)) :
    i ∈ Set.range (lane w k) ↔ k.val * w ≤ i.val ∧ i.val < k.val * w + w := by
  constructor
  · rintro ⟨j, rfl⟩
    change k.val * w ≤ k.val * w + j.val ∧ k.val * w + j.val < k.val * w + w
    omega
  · rintro ⟨hl, hr⟩
    refine ⟨⟨i.val - k.val * w, by omega⟩, Fin.ext ?_⟩
    change k.val * w + (i.val - k.val * w) = i.val
    omega

private theorem lanes_disjoint (w : ℕ) (k j : Fin 3) (h : k ≠ j) :
    Disjoint (Set.range (lane w k)) (Set.range (lane w j)) := by
  refine Set.disjoint_left.mpr ?_
  intro i hl hr
  rw [range_lane] at hl hr
  rcases lt_or_gt_of_ne (show k.val ≠ j.val from fun h' => h (Fin.ext h')) with hk | hk
  · have he := Nat.mul_le_mul_right w (show k.val + 1 ≤ j.val by omega)
    rw [Nat.add_mul, Nat.one_mul] at he
    omega
  · have he := Nat.mul_le_mul_right w (show j.val + 1 ≤ k.val by omega)
    rw [Nat.add_mul, Nat.one_mul] at he
    omega

private theorem flag_outside (w : ℕ) (k : Fin 3) : flag w ∉ Set.range (lane w k) := by
  rw [range_lane]
  change ¬ (k.val * w ≤ 3 * w ∧ 3 * w < k.val * w + w)
  have he := Nat.mul_le_mul_right w (Nat.lt_iff_add_one_le.mp k.isLt)
  rw [Nat.add_mul, Nat.one_mul] at he
  omega

abbrev Coordinates (w : ℕ) := Reg w × Reg w × Reg w × Bool

/-- Encode the three input words and the flag in a single wire bank. -/
def pack {w : ℕ} (p : Coordinates w) : Reg (Wires w) := fun i =>
  if h : i.val < w then p.1 ⟨i.val, h⟩
  else if h' : i.val < 2 * w then p.2.1 ⟨i.val - w, by omega⟩
  else if h'' : i.val < 3 * w then p.2.2.1 ⟨i.val - (2 * w), by omega⟩
  else p.2.2.2

def unpack {w : ℕ} (z : Reg (Wires w)) : Coordinates w :=
  (RegisterTape.restrict (lane w 0) z, RegisterTape.restrict (lane w 1) z,
    RegisterTape.restrict (lane w 2) z, z (flag w))

@[simp] theorem pack_first {w : ℕ} (p : Coordinates w) :
    RegisterTape.restrict (lane w 0) (pack p) = p.1 := by
  funext i
  simp [RegisterTape.restrict, lane, pack, i.isLt]

@[simp] theorem pack_second {w : ℕ} (p : Coordinates w) :
    RegisterTape.restrict (lane w 1) (pack p) = p.2.1 := by
  funext i
  have h₁ : ¬ w + i.val < w := by omega
  have h₂ : w + i.val < 2 * w := by omega
  simp [RegisterTape.restrict, lane, pack, h₁, h₂]

@[simp] theorem pack_third {w : ℕ} (p : Coordinates w) :
    RegisterTape.restrict (lane w 2) (pack p) = p.2.2.1 := by
  funext i
  have h₁ : ¬ 2 * w + i.val < w := by omega
  have h₂ : ¬ 2 * w + i.val < 2 * w := by omega
  have h₃ : 2 * w + i.val < 3 * w := by omega
  simp [RegisterTape.restrict, lane, pack, h₁, h₂, h₃]

@[simp] theorem pack_flag {w : ℕ} (p : Coordinates w) : pack p (flag w) = p.2.2.2 := by
  simp [pack, flag, show ¬ 3 * w < w by omega, show ¬ 3 * w < 2 * w by omega]

theorem pack_unpack {w : ℕ} (z : Reg (Wires w)) : pack (unpack z) = z := by
  funext i
  have hi : i.val ≤ 3 * w := by have := i.isLt; unfold Wires at this; omega
  unfold pack
  split
  · rename_i h
    change z (lane w 0 ⟨i.val, h⟩) = z i
    congr 1
    apply Fin.ext
    change 0 * w + i.val = i.val
    simp
  · split
    · change z (lane w 1 ⟨i.val - w, by omega⟩) = z i
      congr 1
      apply Fin.ext
      change 1 * w + (i.val - w) = i.val
      omega
    · split
      · change z (lane w 2 ⟨i.val - 2 * w, by omega⟩) = z i
        congr 1
        apply Fin.ext
        change 2 * w + (i.val - 2 * w) = i.val
        omega
      · change z (flag w) = z i
        congr 1
        apply Fin.ext
        change 3 * w = i.val
        omega

/-- The layout covers the full register, including the inactive flag
fibre. This is used for exact state summation. -/
def layout (w : ℕ) : Coordinates w ≃ Reg (Wires w) where
  toFun := pack
  invFun := unpack
  left_inv p := by simp [unpack]
  right_inv := pack_unpack

private theorem outside23 {w : ℕ} (u v : Coordinates w) :
    BellRegister.Outside (lane w 1) (lane w 2) (pack u) (pack v) ↔
      u.1 = v.1 ∧ u.2.2.2 = v.2.2.2 := by
  constructor
  · intro h
    constructor
    · rw [← pack_first u, ← pack_first v]
      funext i
      exact h _ (fun hi => Set.disjoint_left.mp (lanes_disjoint w 0 1 (by decide)) ⟨i, rfl⟩ hi)
        (fun hi => Set.disjoint_left.mp (lanes_disjoint w 0 2 (by decide)) ⟨i, rfl⟩ hi)
    · simpa only [pack_flag] using h _ (flag_outside w 1) (flag_outside w 2)
  · rintro ⟨h₁, hf⟩ i hm hr
    rw [range_lane] at hm hr
    change ¬ (1 * w ≤ i.val ∧ i.val < 1 * w + w) at hm
    change ¬ (2 * w ≤ i.val ∧ i.val < 2 * w + w) at hr
    by_cases hi : i.val < w
    · simp [pack, hi, h₁]
    · have hn₁ : ¬ i.val < 2 * w := by omega
      have hn₂ : ¬ i.val < 3 * w := by omega
      simp [pack, hi, hn₁, hn₂, hf]

private theorem outside12 {w : ℕ} (u v : Coordinates w) :
    BellRegister.Outside (lane w 0) (lane w 1) (pack u) (pack v) ↔
      u.2.2.1 = v.2.2.1 ∧ u.2.2.2 = v.2.2.2 := by
  constructor
  · intro h
    constructor
    · rw [← pack_third u, ← pack_third v]
      funext i
      exact h _ (fun hi => Set.disjoint_left.mp (lanes_disjoint w 2 0 (by decide)) ⟨i, rfl⟩ hi)
        (fun hi => Set.disjoint_left.mp (lanes_disjoint w 2 1 (by decide)) ⟨i, rfl⟩ hi)
    · simpa only [pack_flag] using h _ (flag_outside w 0) (flag_outside w 1)
  · rintro ⟨h₁, hf⟩ i hl hm
    rw [range_lane] at hl hm
    change ¬ (0 * w ≤ i.val ∧ i.val < 0 * w + w) at hl
    change ¬ (1 * w ≤ i.val ∧ i.val < 1 * w + w) at hm
    have hn₁ : ¬ i.val < w := by omega
    have hn₂ : ¬ i.val < 2 * w := by omega
    simp [pack, hn₁, hn₂, h₁, hf]

private theorem insert1 {w : ℕ} (a b c : Reg w) (f : Bool) (v : Reg w) :
    RegisterTape.insert (lane w 0) (pack (a, b, c, f)) v = pack (v, b, c, f) := by
  have ho : RegisterTape.SameOutside (lane w 0) (pack (a, b, c, f)) (pack (v, b, c, f)) := by
    intro i hi
    rw [range_lane] at hi
    change ¬ (0 * w ≤ i.val ∧ i.val < 0 * w + w) at hi
    simp [pack, show ¬ i.val < w by omega]
  simpa only [pack_first] using RegisterTape.insert_eq_of_same (lane w 0) ho

private theorem insert3 {w : ℕ} (a b c : Reg w) (f : Bool) (v : Reg w) :
    RegisterTape.insert (lane w 2) (pack (a, b, c, f)) v = pack (a, b, v, f) := by
  have ho : RegisterTape.SameOutside (lane w 2) (pack (a, b, c, f)) (pack (a, b, v, f)) := by
    intro i hi
    rw [range_lane] at hi
    change ¬ (2 * w ≤ i.val ∧ i.val < 2 * w + w) at hi
    by_cases h : i.val < 2 * w
    · simp [pack, h]
    · simp [pack, h, show ¬ i.val < w by omega, show ¬ i.val < 3 * w by omega]
  simpa only [pack_third] using RegisterTape.insert_eq_of_same (lane w 2) ho

/-- Prepare a Bell pair of word registers on lanes 1 and 2. The only
control wire is the flag stored alongside the three data words. -/
def startWord (w : ℕ) : List (FixedGates.Gate (Wires w)) :=
  BellBank.word (flag w) (BellRegister.pairs (lane w 1) (lane w 2))

/-- In the exit word, the bridge is between lanes 0 and 1. Its inverse
is emitted at the end, giving the actual Bell bra. -/
def exitWord (w : ℕ) : List (FixedGates.Gate (Wires w)) :=
  BellBank.word (flag w) (BellRegister.pairs (lane w 0) (lane w 1))

/-- The two data words act on disjoint lanes inside the same tape.
Both Bell boundaries are physical fixed-gate instructions. -/
def tape {w aw slots vw : ℕ} (l r : Tape w aw slots vw) : Tape (Wires w) aw slots vw :=
  serial (startWord w) ++
    LaneOverlay.weave (RegisterTape.lift (lane w 0) l) (RegisterTape.lift (lane w 2) r) ++
    PhysicalTape.adjoint (serial (exitWord w))

private theorem serial_legal {n aw slots vw : ℕ} (word : List (FixedGates.Gate n))
    (h : reflectionLegal (word.map FixedGates.denote)) :
    (serial (aw := aw) (slots := slots) (vw := vw) word).Legal := by
  intro layer hl
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
  refine ⟨?_, by simp⟩
  intro op ho
  have he : op = Op.gate g := List.mem_singleton.mp ho
  subst op
  have hgate := h (FixedGates.denote g) (List.mem_map.mpr ⟨g, hg, rfl⟩)
  cases g <;> first | exact True.intro | exact hgate

private theorem exit_legal (w : ℕ) :
    reflectionLegal ((exitWord w).map FixedGates.denote) := by
  unfold exitWord
  apply BellBank.word_legal
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  refine ⟨fun h => flag_outside w 0 ⟨i, h.symm⟩, fun h => flag_outside w 1 ⟨i, h.symm⟩, ?_⟩
  intro h
  exact Set.disjoint_left.mp (lanes_disjoint w 0 1 (by decide)) ⟨i, rfl⟩ ⟨i, h.symm⟩

def zeroReg (w : ℕ) : Reg w := fun _ => false

private theorem start_amplitude {w aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (x : Reg w) (p : Coordinates w) :
    PhysicalTape.run D (serial (startWord w)) (Ket (pack (x, zeroReg w, zeroReg w, true))) (pack p) =
      if p.1 = x ∧ p.2.2.2 = true then
        bellEntry (normalizedBellAmp (Reg w)) p.2.1 p.2.2.1 else 0 := by
  rw [PhysicalTape.run_serial, startWord, BellRegister.bank_amplitude]
  · rw [outside23, pack_second, pack_third]
    by_cases h : p.1 = x ∧ p.2.2.2 = true <;> simp [h]
  · exact lanes_disjoint w 1 2 (by decide)
  · exact flag_outside w 1
  · exact flag_outside w 2
  · simp only [pack_flag]
  · intro i
    exact congrFun (pack_second (x, zeroReg w, zeroReg w, true)) i
  · intro i
    exact congrFun (pack_third (x, zeroReg w, zeroReg w, true)) i

private theorem exit_entry {w aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (y : Reg w) (p : Coordinates w) :
    PhysicalTape.matrix D (serial (exitWord w)) (pack p) (pack (zeroReg w, zeroReg w, y, true)) =
      if p.2.2.1 = y ∧ p.2.2.2 = true then
        bellEntry (normalizedBellAmp (Reg w)) p.1 p.2.1 else 0 := by
  have he : PhysicalTape.run D (serial (exitWord w))
      (Ket (pack (zeroReg w, zeroReg w, y, true))) (pack p) =
      PhysicalTape.matrix D (serial (exitWord w)) (pack p) (pack (zeroReg w, zeroReg w, y, true)) := by
    rw [PhysicalTape.run_matrix, PhysicalTape.apply_ket]
  rw [← he, PhysicalTape.run_serial, exitWord, BellRegister.bank_amplitude]
  · rw [outside12, pack_first, pack_second]
    by_cases h : p.2.2.1 = y ∧ p.2.2.2 = true <;> simp [h]
  · exact lanes_disjoint w 0 1 (by decide)
  · exact flag_outside w 0
  · exact flag_outside w 1
  · simp only [pack_flag]
  · intro i
    exact congrFun (pack_first (zeroReg w, zeroReg w, y, true)) i
  · intro i
    exact congrFun (pack_second (zeroReg w, zeroReg w, y, true)) i

/-- Prepare the bridge, execute both words on their designated lanes,
then project by the emitted inverse Bell word. -/
noncomputable def corner {w aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (l r : Tape w aw slots vw) :
    Matrix (Reg w) (Reg w) ℂ :=
  Matrix.of fun y x => PhysicalTape.run D (tape l r)
    (Ket (pack (x, zeroReg w, zeroReg w, true))) (pack (zeroReg w, zeroReg w, y, true))

/-- The realized join has the ordered product and the exact inverse
dimension, even for noncommuting data words. -/
theorem corner_eq {w aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (l r : Tape w aw slots vw) :
    corner D l r = bellClose (normalizedBellAmp (Reg w)) (PhysicalTape.matrix D r) (PhysicalTape.matrix D l) := by
  let U := PhysicalTape.matrix D l
  let V := PhysicalTape.matrix D r
  let A := normalizedBellAmp (Reg w)
  ext y x
  let s₀ := PhysicalTape.run D (serial (startWord w)) (Ket (pack (x, zeroReg w, zeroReg w, true)))
  let s₁ := PhysicalTape.run D (RegisterTape.lift (lane w 0) l) s₀
  let s₂ := PhysicalTape.run D (RegisterTape.lift (lane w 2) r) s₁
  have h₁ (i j k : Reg w) (f : Bool) :
      s₁ (pack (i, j, k, f)) = if f then U i x * bellEntry A j k else 0 := by
    unfold s₁
    rw [PhysicalTape.run_matrix, RegisterTape.matrix_lift, RegisterTape.apply_lift, pack_first]
    simp only [insert1, s₀, start_amplitude]
    change (∑ z, U i z * (if z = x ∧ f = true then bellEntry A j k else 0)) = _
    cases f <;> simp [mul_ite]
  have h₂ (i j k : Reg w) (f : Bool) :
      s₂ (pack (i, j, k, f)) =
        ∑ z, V k z * (if f then U i x * bellEntry A j z else 0) := by
    unfold s₂
    rw [PhysicalTape.run_matrix, RegisterTape.matrix_lift, RegisterTape.apply_lift, pack_third]
    simp only [insert3, h₁]
    rfl
  change PhysicalTape.run D (tape l r) (Ket (pack (x, zeroReg w, zeroReg w, true)))
    (pack (zeroReg w, zeroReg w, y, true)) = _
  have hwave : PhysicalTape.run D
      (LaneOverlay.weave (RegisterTape.lift (lane w 0) l) (RegisterTape.lift (lane w 2) r)) s₀ = s₂ := by
    simp only [s₂, s₁, PhysicalTape.run_matrix,
      LaneOverlay.matrix_weave D _ _ (lanes_disjoint w 0 2 (by decide)), applyGate_mul]
  simp only [tape, PhysicalTape.run_append]
  change PhysicalTape.run D (PhysicalTape.adjoint (serial (exitWord w)))
      (PhysicalTape.run D
        (LaneOverlay.weave (RegisterTape.lift (lane w 0) l) (RegisterTape.lift (lane w 2) r)) s₀) _ = _
  rw [hwave]
  rw [PhysicalTape.run_matrix, PhysicalTape.matrix_adjoint _ _
    (serial_legal _ (exit_legal w))]
  change (∑ z, star (PhysicalTape.matrix D (serial (exitWord w)) z
    (pack (zeroReg w, zeroReg w, y, true))) * s₂ z) =
      ∑ i, ∑ j, ∑ k, star (bellEntry A i j) * bellEntry A j k * V y k * U i x
  rw [← Equiv.sum_comp (layout w)]
  simp only [layout, Equiv.coe_fn_mk, Fintype.sum_prod_type, exit_entry, h₂]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fintype.sum_bool, Bool.false_eq_true, and_false, ite_false, and_true, ite_true]
  simp only [star_zero, zero_mul, add_zero]
  change (∑ k : Reg w, star (if k = y then bellEntry A i j else 0) *
      ∑ z, V k z * (U i x * bellEntry A j z)) = _
  have hh : (∑ k : Reg w, star (if k = y then bellEntry A i j else 0) *
      ∑ z, V k z * (U i x * bellEntry A j z)) =
      star (bellEntry A i j) * ∑ z, V y z * (U i x * bellEntry A j z) := by
    simp [apply_ite star, ite_mul]
  rw [hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem tape_resources {w aw slots vw : ℕ} (l r : Tape w aw slots vw) :
    resources (tape l r) =
      (60 * w + (resources l).1 + (resources r).1,
        (resources l).2.1 + (resources r).2.1,
        60 * w + max (resources l).2.2 (resources r).2.2) := by
  simp only [tape, resources_append, serial_resources, adjoint_resources,
    startWord, exitWord, BellBank.word_length, BellRegister.pairs, List.length_ofFn, LaneOverlay.weave_resources,
    RegisterTape.lift_resources, Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

end QuantumAlgorithmResearch.QlsParallelDepth.BellJoinTape
