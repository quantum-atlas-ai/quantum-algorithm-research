module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDriverScanModel
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open scoped BigOperators

/-- G278: the wrapper returns precisely its supplied value. -/
theorem gaussian_driver_call_value {α : Type} (k refs : ℕ) (args : List ℕ) (value : α) :
    (gaussianDriverCall k refs args value).value = value := rfl

theorem gaussian_driver_call_charge {α : Type} (k refs : ℕ) (args : List ℕ) (value : α) :
    (gaussianDriverCall k refs args value).charge =
      16 * (16 + refs * (k + 1) + (args.map (fun a => a.size + 1)).sum) := rfl

theorem gaussian_driver_args_charge_le (args : List ℕ) (W : ℕ)
    (h : ∀ a ∈ args, a.size ≤ W) :
    (args.map (fun a => a.size + 1)).sum ≤ args.length * (W + 1) := by
  induction args with
  | nil => simp
  | cons a args ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

/-- G279: only the stated local metadata and logical handles are paid. -/
theorem gaussian_driver_call_charge_le {α : Type} (k refs W : ℕ) (args : List ℕ)
    (value : α) (h : ∀ a ∈ args, a.size ≤ W) :
    (gaussianDriverCall k refs args value).charge ≤
      16 * (16 + refs * (k + 1) + args.length * (W + 1)) := by
  rw [gaussian_driver_call_charge]
  have := gaussian_driver_args_charge_le args W h
  omega

/-- Increasing local width or the number of transferred handles is conservative. -/
theorem gaussian_driver_call_charge_mono (k k' refs refs' : ℕ) (args : List ℕ)
    (hk : k ≤ k') (hr : refs ≤ refs') :
    gaussianDriverCallCharge k refs args ≤ gaussianDriverCallCharge k' refs' args := by
  unfold gaussianDriverCallCharge
  have := Nat.mul_le_mul hr (Nat.add_le_add_right hk 1)
  omega

/-- G280: this is the actual map, with no reference-producer execution. -/
theorem gaussian_driver_map_value {α β : Type} (k : ℕ) {m : ℕ}
    (xs : Vector α m) (f : α → β) :
    (gaussianDriverMap k xs f).value = xs.map f := rfl

theorem gaussian_driver_map_charge {α β : Type} (k : ℕ) {m : ℕ}
    (xs : Vector α m) (f : α → β) :
    (gaussianDriverMap k xs f).charge =
      16 * (m.size + k + 16) + ∑ j : Fin m, 16 * (j.val.size + k + 4) := rfl

/-- Local lengths can attain `2^k`, so their metadata need `k+1` bits. -/
theorem gaussian_driver_length_size (k m : ℕ) (h : m ≤ 2 ^ k) : m.size ≤ k + 1 := by
  simpa only [Nat.size_pow] using Nat.size_le_size h

/-- Local entry indices need at most `k` bits; this also covers `k=0`. -/
theorem gaussian_driver_index_size (k m : ℕ) (h : m ≤ 2 ^ k) (j : Fin m) :
    j.val.size ≤ k :=
  Nat.size_le.mpr (j.isLt.trans_le h)

/-- A sharper head-plus-entries estimate for parent composition. -/
theorem gaussian_driver_map_charge_le_head (k m : ℕ) (h : m ≤ 2 ^ k) :
    gaussianDriverMapCharge k m ≤ 16 * (2 * k + 17) + m * (16 * (2 * k + 4)) := by
  have hm := gaussian_driver_length_size k m h
  have hs : (∑ j : Fin m, 16 * (j.val.size + k + 4)) ≤ m * (16 * (2 * k + 4)) := by
    calc
      _ ≤ ∑ _j : Fin m, 16 * (2 * k + 4) := Finset.sum_le_sum (fun j _ => by
        have := gaussian_driver_index_size k m h j
        omega)
      _ = _ := by simp
  unfold gaussianDriverMapCharge
  omega

/-- G281: traversal alone; no theorem here pays arbitrary callback work. -/
theorem gaussian_driver_map_charge_le {α β : Type} (k : ℕ) {m : ℕ}
    (xs : Vector α m) (f : α → β) (h : m ≤ 2 ^ k) :
    (gaussianDriverMap k xs f).charge ≤ 1024 * (m + 1) * (k + 1) := by
  have ht := gaussian_driver_map_charge_le_head k m h
  change gaussianDriverMapCharge k m ≤ _
  nlinarith

theorem gaussian_driver_map_charge_mono (k k' m : ℕ) (h : k ≤ k') :
    gaussianDriverMapCharge k m ≤ gaussianDriverMapCharge k' m := by
  unfold gaussianDriverMapCharge
  have hs : (∑ j : Fin m, 16 * (j.val.size + k + 4)) ≤
      ∑ j : Fin m, 16 * (j.val.size + k' + 4) :=
    Finset.sum_le_sum (fun _ _ => by omega)
  omega

/-- Even zero entries have a nonzero header fee. -/
theorem gaussian_driver_map_zero_charge (k : ℕ) :
    gaussianDriverMapCharge k 0 = 16 * (k + 16) := by
  simp [gaussianDriverMapCharge]

theorem gaussian_driver_call_charge_pos (k refs : ℕ) (args : List ℕ) :
    0 < gaussianDriverCallCharge k refs args := by
  unfold gaussianDriverCallCharge
  omega

theorem gaussian_driver_map_charge_pos (k m : ℕ) :
    0 < gaussianDriverMapCharge k m := by
  unfold gaussianDriverMapCharge
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
