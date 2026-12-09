import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDriverScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimDriverScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open scoped BigOperators

-- G278: the complete literal expectation, with arbitrary supplied value type.
example : ∀ (α : Type) (k refs : ℕ) (args : List ℕ) (value : α),
    (gaussianDriverCall k refs args value).value = value :=
  fun _ => gaussian_driver_call_value

-- G279: all binders and the per-member width hypothesis are retained.
example : ∀ (α : Type) (k refs W : ℕ) (args : List ℕ) (value : α),
    (∀ a ∈ args, a.size ≤ W) →
    (gaussianDriverCall k refs args value).charge ≤
      16 * (16 + refs * (k + 1) + args.length * (W + 1)) :=
  fun _ => gaussian_driver_call_charge_le

-- G280: the actual source array and an arbitrary, possibly nonidentity callback.
example : ∀ (α β : Type) (k m : ℕ) (xs : Vector α m) (f : α → β),
    (gaussianDriverMap k xs f).value = xs.map f :=
  fun _ _ k _ => gaussian_driver_map_value k

-- G281: traversal only; callback work is a separate enclosing obligation.
example : ∀ (α β : Type) (k m : ℕ) (xs : Vector α m) (f : α → β),
    m ≤ 2 ^ k →
    (gaussianDriverMap k xs f).charge ≤ 1024 * (m + 1) * (k + 1) :=
  fun _ _ k _ => gaussian_driver_map_charge_le k

-- Independent exact fees, including zero-width scalar metadata.
example (α : Type) (k refs : ℕ) (args : List ℕ) (value : α) :
    (gaussianDriverCall k refs args value).charge =
      16 * (16 + refs * (k + 1) + (args.map (fun a => a.size + 1)).sum) :=
  gaussian_driver_call_charge k refs args value

example (α β : Type) (k m : ℕ) (xs : Vector α m) (f : α → β) :
    (gaussianDriverMap k xs f).charge =
      16 * (m.size + k + 16) + ∑ j : Fin m, 16 * (j.val.size + k + 4) :=
  gaussian_driver_map_charge k xs f

-- Source arrays have d+1 entries; m is never silently replaced by 2^k.
example (d k : ℕ) (xs : Vector ℕ (d + 1)) :
    (gaussianDriverMap k xs (fun x => x + 3)).value.toArray.size = d + 1 := by
  exact Vector.size_toArray _

-- Execute a nonidentity callback on all entries. k=0 still maps all 3 entries;
-- only the capacity-dependent fee bound requires m ≤ 2^k.
example : (gaussianDriverMap 0 #v[3, 0, 7] (fun x : ℕ => 2 * x + 1)).value =
    #v[7, 1, 15] := by simp [gaussianDriverMap, Vector.map_mk]

example : (gaussianDriverMap 0 #v[3, 0, 7] (fun x : ℕ => 2 * x + 1)).charge =
    528 := by decide

example : (gaussianDriverMap 2 #v[3, 0, 7] (fun x : ℕ => 2 * x + 1)).charge =
    656 := by decide

-- Empty maps execute no callbacks but retain the nonzero traversal header.
example : (gaussianDriverMap 0 (#v[] : Vector ℕ 0) Nat.succ).value = #v[] ∧
    (gaussianDriverMap 0 (#v[] : Vector ℕ 0) Nat.succ).charge = 256 := by
  constructor
  · simp [gaussianDriverMap, Vector.map_mk]
  · decide

example (k : ℕ) :
    (gaussianDriverMap k (#v[] : Vector ℕ 0) Nat.succ).charge = 16 * (k + 16) :=
  gaussian_driver_map_zero_charge k

example : (gaussianDriverMap 0 #v[0] Nat.succ).value = #v[1] ∧
    (gaussianDriverMap 0 #v[0] Nat.succ).charge = 336 := by
  constructor
  · simp [gaussianDriverMap, Vector.map_mk]
  · decide

example : (gaussianDriverCall 0 0 [] (17 : ℕ)).value = 17 ∧
    (gaussianDriverCall 0 0 [] (17 : ℕ)).charge = 256 := by decide

example : (gaussianDriverCall 2 3 [0, 1, 8] #v[7, 1, 15]).value = #v[7, 1, 15] ∧
    (gaussianDriverCall 2 3 [0, 1, 8] #v[7, 1, 15]).charge = 528 := by decide

-- Both degenerate capacity cases consume the same general G281 proof.
example : (gaussianDriverMap 0 (#v[] : Vector ℕ 0) Nat.succ).charge ≤
    1024 * (0 + 1) * (0 + 1) :=
  gaussian_driver_map_charge_le 0 _ _ (by decide)

example : (gaussianDriverMap 0 #v[0] Nat.succ).charge ≤
    1024 * (1 + 1) * (0 + 1) :=
  gaussian_driver_map_charge_le 0 _ _ (by decide)

-- Runtime execution accompanies the kernel-checked value and fee examples.
#eval do
  let xs : Vector ℕ 3 := #v[3, 0, 7]
  let r := gaussianDriverMap 2 xs (fun x => 2 * x + 1)
  unless r.value == #v[7, 1, 15] && r.value.toArray.size == 3 && r.charge == 656 do
    throw (IO.userError "local driver map value/length/traversal fee")
  IO.println (r.value.toArray, r.charge)

#print axioms gaussian_driver_call_value
#print axioms gaussian_driver_call_charge
#print axioms gaussian_driver_args_charge_le
#print axioms gaussian_driver_call_charge_le
#print axioms gaussian_driver_call_charge_mono
#print axioms gaussian_driver_map_value
#print axioms gaussian_driver_map_charge
#print axioms gaussian_driver_length_size
#print axioms gaussian_driver_index_size
#print axioms gaussian_driver_map_charge_le_head
#print axioms gaussian_driver_map_charge_le
#print axioms gaussian_driver_map_charge_mono
#print axioms gaussian_driver_map_zero_charge
#print axioms gaussian_driver_call_charge_pos
#print axioms gaussian_driver_map_charge_pos

end Qatlib.Tests.QSPNoReclaimDriverScanRegression
