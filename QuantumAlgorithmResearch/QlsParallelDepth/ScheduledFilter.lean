module

public import QuantumAlgorithmResearch.QlsParallelDepth.SegmentProgram
import Mathlib.Tactic.NormNum

/-!

The retained Fourier polynomial is the exact success matrix of the segmented
schedule on a register of the matching Bell dimension.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.ScheduledFilter

open SegmentProgram

private theorem enabledCount (base cutoff depth : ℕ) :
    ((List.ofFn (fun t : Fin depth => base + t.val)).filter
      fun n => n < cutoff).length = min depth (cutoff - base) := by
  induction depth generalizing base with
  | zero => simp
  | succ depth ih =>
    rw [List.ofFn_succ]
    have he : (fun t : Fin depth => base + t.succ.val) =
        fun t => (base + 1) + t.val := by
      funext t
      simp only [Fin.val_succ]
      omega
    rw [he]
    by_cases h : base < cutoff
    · simp [h, ih]
      omega
    · simp [h, ih]
      omega

/-- Exactly the intersection of the lane's slot interval with the active prefix executes. -/
theorem lanePower {I : Type} [Fintype I] [DecidableEq I] (V : Matrix I I ℂ)
    (width depth : ℕ) (k : ℤ) (i : Fin width) :
    runLane V (selectLayers width depth) k i =
      (if k < 0 then Vᴴ else V) ^ min depth (k.natAbs - i.val * depth) := by
  rw [runLane_eq_pow]
  congr 1
  unfold selectLayers
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  simpa only [List.ofFn_eq_map, List.filter_map, List.length_map, Function.comp_def] using
    enabledCount (i.val * depth) k.natAbs depth

private theorem prefixWork (width depth cutoff offset : ℕ) :
    ((List.ofFn (fun i : Fin width =>
      min depth (cutoff - ((offset + i.val) * depth)))).sum) =
      (cutoff - offset * depth) - (cutoff - (offset + width) * depth) := by
  induction width generalizing offset with
  | zero => simp
  | succ width ih =>
    rw [List.ofFn_succ, List.sum_cons]
    have he : (fun i : Fin width => min depth (cutoff - ((offset + i.succ.val) * depth))) =
        fun i => min depth (cutoff - ((offset + 1 + i.val) * depth)) := by
      funext i
      have hi : offset + i.succ.val = offset + 1 + i.val := by
        simp only [Fin.val_succ]
        omega
      rw [hi]
    rw [he, ih]
    simp only [Fin.val_zero, Nat.add_zero]
    have e : offset + 1 + width = offset + (width + 1) := by omega
    rw [e, Nat.add_mul offset 1, Nat.one_mul]
    have hle : (offset + 1) * depth ≤ (offset + (width + 1)) * depth :=
      Nat.mul_le_mul_right depth (by omega)
    rw [Nat.add_mul offset 1, Nat.one_mul] at hle
    omega

private theorem activeLanes {depth k : ℕ} (hd : 0 < depth) :
    laneCount depth k = (k - 1) / depth + 1 := by
  cases k with
  | zero =>
    have he : (depth - 1) / depth = 0 := Nat.div_eq_of_lt (by omega)
    simp [laneCount, he]
  | succ k =>
    have he : k + 1 + depth - 1 = k + depth := by omega
    simp [laneCount, he, Nat.add_div_right k hd]

private theorem takeTabulate {α : Type} {n s : ℕ} (hs : s ≤ n) (f : Fin n → α) :
    (List.ofFn f).take s = List.ofFn (fun i : Fin s => f (i.castLE hs)) := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [List.ofFn_succ, List.ofFn_succ, List.take_succ_cons, ih (Nat.le_of_succ_le_succ hs)]
      rfl

private theorem closePower {I : Type} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℂ) (n : ℕ) (ns : List ℕ) :
    closeActive (W ^ n :: ns.map (fun j => W ^ j)) =
      ((Fintype.card I : ℂ)⁻¹) ^ ns.length • W ^ (n + ns.sum) := by
  have hprod (ls : List ℕ) : (ls.reverse.map (fun j => W ^ j)).prod = W ^ ls.sum := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.sum_cons, Nat.add_comm l]
      simp [pow_add]
  rw [closeActive_cons, List.length_map, ← List.map_reverse, hprod, ← pow_add, Nat.add_comm ns.sum]

/-- The signed SELECT branch has exactly the specified power and one Bell factor per bridge. -/
theorem branchPower {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix I I ℂ) (width depth : ℕ) (k : ℤ) (hd : 0 < depth)
    (hw : laneCount depth k.natAbs ≤ width) :
    branchBlock V width depth k =
      ((Fintype.card I : ℂ)⁻¹) ^ ((k.natAbs - 1) / depth) •
        (if k < 0 then Vᴴ else V) ^ k.natAbs := by
  let W := if k < 0 then Vᴴ else V
  let r := (k.natAbs - 1) / depth
  let n (i : ℕ) := min depth (k.natAbs - i * depth)
  have hw' : r + 1 ≤ width := by simpa [activeLanes hd, r] using hw
  have hcover := (selectLayers_budget depth k.natAbs hd).1
  rw [activeLanes hd] at hcover
  have hsum : (List.ofFn fun i : Fin (r + 1) => n i.val).sum = k.natAbs := by
    have hz : k.natAbs - (r + 1) * depth = 0 := Nat.sub_eq_zero_of_le hcover
    simpa only [n, Nat.zero_add, Nat.zero_mul, Nat.sub_zero, hz] using
      prefixWork (r + 1) depth k.natAbs 0
  unfold branchBlock
  rw [activeLanes hd, takeTabulate hw']
  simp only [lanePower, Fin.val_castLE]
  change closeActive (List.ofFn fun i : Fin (r + 1) => W ^ n i.val) = _
  rw [show (List.ofFn fun i : Fin (r + 1) => W ^ n i.val) =
    (List.ofFn fun i : Fin (r + 1) => n i.val).map (fun j => W ^ j) from (List.map_ofFn (f := fun i : Fin (r + 1) => n i.val)
      (g := fun j => W ^ j)).symm]
  rw [List.ofFn_succ, List.map_cons, closePower, List.length_ofFn]
  rw [List.ofFn_succ, List.sum_cons] at hsum
  simp only [Fin.val_zero] at hsum ⊢
  rw [hsum]

/-- The actual coefficient left after the Bell bridges. -/
noncomputable def coefficient (h : ℝ) (u J : ℕ) (k : ℤ) : ℝ :=
  FilterLcu.windowedCoeff u J (fun j => FourierMass.boxWeight h j) k.natAbs

/-- Bell compensation on the actual qubit register cancels all bridge amplitudes. -/
theorem selectSuccess_eq_polynomial (m : ℕ) (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (h : ℝ) (u J : ℕ) (hd : 0 < u * m) :
    selectSuccess V h u m J =
      ∑ k ∈ Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ),
        (coefficient h u J k : ℂ) • (if k < 0 then Vᴴ else V) ^ k.natAbs := by
  unfold selectSuccess
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k.natAbs ≤ u * J := by
    have hm := Finset.mem_Icc.mp hk
    omega
  have hw : laneCount (u * m) k.natAbs ≤ laneCount (u * m) (u * J) := by
    unfold laneCount
    exact max_le_max_left 1 (Nat.div_le_div_right (by omega))
  rw [branchPower V _ _ _ hd hw, branchWeight, smul_smul, Fintype.card_fin, Nat.cast_pow]
  let r := (k.natAbs - 1) / (u * m)
  have hrestore : ((2 : ℂ) ^ m)⁻¹ ^ r * (2 : ℂ) ^ (m * r) = 1 := by
    rw [pow_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))]
  push_cast
  change ((coefficient h u J k : ℂ) * (2 : ℂ) ^ (m * r) * ((2 : ℂ) ^ m)⁻¹ ^ r) • _ = _
  rw [mul_assoc, mul_comm ((2 : ℂ) ^ (m * r)), hrestore, mul_one]

end QuantumAlgorithmResearch.QlsParallelDepth.ScheduledFilter
