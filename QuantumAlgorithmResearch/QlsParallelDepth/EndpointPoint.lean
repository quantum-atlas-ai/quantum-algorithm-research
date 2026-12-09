module

public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointReduction

/-!

Instantiate the sparse point-access contract on the hard permutation
family using the same replies as in the charged reduction.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.EndpointPoint

open EndpointHistory EndpointOracle EndpointReduction SparsePointWalk

/-- Sector, clock and address survive the binary packing. -/
theorem address_injective {T aw : ℕ} (bits : ℕ) :
    Function.Injective (@addressCode T aw bits) := by
  intro i j hij
  have hn : addressNat i = addressNat j := by
    simpa only [addressCode_exact] using congrArg BitVec.toNat hij
  have hm := Nat.two_pow_pos aw
  have hrem (t : ℕ) (x : BitVec aw) : (t * 2 ^ aw + x.toNat) % 2 ^ aw = x.toNat :=
    Nat.mul_add_mod_of_lt x.isLt
  have hquot (t : ℕ) (x : BitVec aw) : (t * 2 ^ aw + x.toNat) / 2 ^ aw = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt x.isLt, Nat.zero_add]
  have h₁ := congrArg (fun a : ℕ => a % 2 ^ aw) hn
  have h₂ := congrArg (fun a : ℕ => a / 2 ^ aw) hn
  rcases i with ⟨i, x⟩ | ⟨i, x⟩ <;> rcases j with ⟨j, y⟩ | ⟨j, y⟩
  all_goals simp only [addressNat, hrem] at h₁
  all_goals simp only [addressNat, hquot] at h₂
  · change 2 * i.val = 2 * j.val at h₂
    have hclock : i = j := Fin.ext (by omega)
    exact congrArg Sum.inl (Prod.ext hclock (BitVec.eq_of_toNat_eq h₁))
  · omega
  · omega
  · change 2 * i.val + 1 = 2 * j.val + 1 at h₂
    have hclock : i = j := Fin.ext (by omega)
    exact congrArg Sum.inr (Prod.ext hclock (BitVec.eq_of_toNat_eq h₁))

/-- Decode a signed value reply into its exact real quadrature
threshold. Saturation only defines the behavior on unused bitstrings. -/
def threshold (bits w : ℕ) (v : BitVec w) (c : Fin 4) : Fin (2 ^ (bits + 1) + 1) :=
  let n := if c.val = 0 then v.toInt.toNat else if c.val = 1 then (-v.toInt).toNat else 0
  ⟨min (2 ^ (bits + 1)) n, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- From the original two sparse slots and actual returned signed
values, build the point data of the upper-bound model. -/
def access {q T aw : ℕ} (π : Fin q → Equiv.Perm (BitVec aw)) (bits : ℕ) :
    PointAccess (Index T aw) 2 (2 ^ (bits + 1)) (answerWidth T aw bits) (answerWidth T aw bits) where
  encode := addressCode bits
  row := fun (i, k) => addressCode bits (EndpointSparse.position (extend π) i k)
  col := fun (i, k) => addressCode bits (EndpointSparse.position (extend π) i k)
  value := fun (i, j) => valueCode T aw bits (entryAt i j (EndpointSparse.position (extend π) i 1))
  threshold := threshold bits _

private theorem rawCode_exact (bits : ℕ) (e : Entry) :
    (entryCode bits e).toInt = entryNumerator bits e := by
  have hp : (0 : ℤ) < 2 ^ bits := by positivity
  unfold entryCode
  apply BitVec.toInt_ofInt_eq_self (by omega)
  all_goals
    rw [show bits + 2 - 1 = bits + 1 by omega, pow_succ]
    cases e <;> dsimp only [entryNumerator] <;> omega

private theorem xor_zero_answer {A : Type} {w : ℕ} (table : A → BitVec w) (a : A) :
    pointXor table a 0 = table a := by
  change 0#w ^^^ table a = table a
  exact BitVec.zero_xor

/-- Interpreting the exact two's-complement reply in the upper
threshold model gives exactly the original matrix's complex entry. -/
theorem decoded_exact {q T aw : ℕ} (π : Fin q → Equiv.Perm (BitVec aw)) (bits : ℕ) :
    decodedMatrix (access (T := T) π bits) = hardMatrix T (extend π) (1 - ((2 : ℝ) ^ bits)⁻¹) := by
  ext i j
  let e := entryAt i j (EndpointSparse.position (extend π) i 1)
  have hval := (valueCode_exact T aw bits e).trans (rawCode_exact bits e)
  have hpos : (0 : ℤ) < 2 ^ bits := by positivity
  rw [← entry_correct _ _ i j]
  change (∑ c : Fin 4, ((threshold bits _ (pointXor ((access π bits).value) (i, j) 0) c).val : ℂ) *
      channelPhase c) / ((2 ^ (bits + 1) : ℕ) : ℂ) = entryValue _ e
  rw [xor_zero_answer]
  change (∑ c : Fin 4, ((threshold bits _ (valueCode T aw bits e) c).val : ℂ) * channelPhase c) /
    ((2 ^ (bits + 1) : ℕ) : ℂ) = entryValue _ e
  rw [← entryCode_correct]
  rw [rawCode_exact]
  let n := entryNumerator bits e
  have hn (kind : Entry) : -((2 ^ (bits + 1) : ℕ) : ℤ) ≤ entryNumerator bits kind ∧
      entryNumerator bits kind ≤ ((2 ^ (bits + 1) : ℕ) : ℤ) := by
    push_cast
    rw [pow_succ]
    cases kind <;> dsimp only [entryNumerator] <;> omega
  have hl : n.toNat ≤ (2 : ℕ) ^ (bits + 1) := Int.toNat_le.mpr (hn e).2
  have hr : (-n).toNat ≤ (2 : ℕ) ^ (bits + 1) := Int.toNat_le.mpr (neg_le.mp (hn e).1)
  have hv : (n.toNat : ℂ) - ((-n).toNat : ℂ) = (n : ℂ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg n
  simp only [Fin.sum_univ_four, threshold, hval, channelPhase, Fin.val_zero, Fin.val_one]
  rw [show (2 : Fin 4).val = 2 by rfl, show (3 : Fin 4).val = 3 by rfl]
  norm_num only [ite_true, ite_false, Nat.zero_ne_one, one_ne_zero, Nat.min_zero, Nat.cast_zero,
    zero_mul, add_zero, mul_one, mul_neg_one, ← sub_eq_add_neg]
  change (((min (2 ^ (bits + 1)) n.toNat : ℕ) : ℂ) -
      ((min (2 ^ (bits + 1)) (-n).toNat : ℕ) : ℂ)) / ((2 ^ (bits + 1) : ℕ) : ℂ) =
    Complex.ofReal ((n : ℝ) / (2 : ℝ) ^ (bits + 1))
  rw [min_eq_right hl, min_eq_right hr, hv]
  push_cast
  rfl

/-- Every nonzero entry is matched by the original sparse tables on
both sides, even when the last slot repeats a boundary address. -/
theorem matched_support {q T aw : ℕ} (π : Fin q → Equiv.Perm (BitVec aw)) (bits : ℕ)
    (i j : Index T aw) (h : decodedMatrix (access π bits) i j ≠ 0) :
    (access π bits).matched i j = true := by
  rw [decoded_exact] at h
  obtain ⟨r, hr⟩ := EndpointSparse.position_covers (extend π) _ i j h
  obtain ⟨c, hc⟩ := EndpointSparse.column_covers (extend π) _ i j h
  simp only [PointAccess.matched, Bool.and_eq_true, listed, List.contains_iff_mem, List.mem_ofFn,
    xor_zero_answer, access]
  exact ⟨⟨r, congrArg (addressCode bits) hr⟩, ⟨c, congrArg (addressCode bits) hc⟩⟩

theorem zero_threshold {q T aw : ℕ} (π : Fin q → Equiv.Perm (BitVec aw)) (bits : ℕ) (c : Fin 4) :
    (access (T := T) π bits).threshold 0 c = 0 := by
  apply Fin.ext
  simp [access, threshold]

/-- One explicitly encoded family simultaneously satisfies the
original sparse support, Hermitian norm, and least singular value
promises. The gap is stated on the decoded point-access matrix. -/
theorem hard_family_promises {q T aw : ℕ} (π : Fin q → Equiv.Perm (BitVec aw)) (bits : ℕ) :
    let D := access (T := T) π bits
    let A := decodedMatrix D
    Function.Injective D.encode ∧ (∀ c, D.threshold 0 c = 0) ∧
      (∀ i j, A i j ≠ 0 → D.matched i j = true) ∧
      Aᴴ = A ∧ ‖A‖ ≤ 1 ∧
      (∀ v : EuclideanSpace ℂ (Index T aw), ((2 : ℝ) ^ bits)⁻¹ / 2 * ‖v‖ ≤ ‖A.toEuclideanLin v‖) := by
  dsimp only
  refine ⟨address_injective bits, zero_threshold π bits, matched_support π bits, ?_, ?_, ?_⟩
  · rw [decoded_exact]
    exact EndpointSparse.hard_hermitian _ _ _
  · rw [decoded_exact]
    exact (dyadic_promise (T := T) π bits).2.1
  · intro v
    rw [decoded_exact]
    let ρ := 1 - ((2 : ℝ) ^ bits)⁻¹
    have hp : (1 : ℝ) ≤ 2 ^ bits := one_le_pow₀ (by norm_num)
    have hρ : 0 ≤ ρ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)
    have hρ1 : ρ < 1 := sub_lt_self _ (by positivity)
    simpa only [ρ, sub_sub_cancel] using EndpointPromise.singular_lower T (extend π) ρ hρ hρ1 v

end QuantumAlgorithmResearch.QlsParallelDepth.EndpointPoint
