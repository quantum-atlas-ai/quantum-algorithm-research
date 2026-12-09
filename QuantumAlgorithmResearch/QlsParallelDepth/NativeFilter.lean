module

public import QuantumAlgorithmResearch.QlsParallelDepth.NativeTicket

/-!

An explicit finite ticket support connects the rational compiler to
the same signed walk branches used in the continuous filter bound.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.NativeFilter

open SegmentProgram NativeTicket

/-- Centering an integer index enumerates every retained signed mode
once in arithmetic order. -/
def frequencyEquiv (u J : ℕ) :
    Fin (CoarseTicket.supportCount u J) ≃ ↥(Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ)) where
  toFun i := ⟨frequency u J i, Finset.mem_Icc.mpr (by
    have hi := i.isLt
    unfold CoarseTicket.supportCount at hi
    unfold frequency
    omega)⟩
  invFun k := ⟨(k.val + ((u * J : ℕ) : ℤ)).toNat, by
    have hk := Finset.mem_Icc.mp k.property
    unfold CoarseTicket.supportCount
    omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only [frequency]
    omega
  right_inv k := by
    apply Subtype.ext
    have hk := (Finset.mem_Icc.mp k.property).1
    dsimp only [frequency]
    omega

/-- The same integer-indexed tape is used for all matrix inputs at
the same public gap, widths, cutoff and precision. -/
def weightAt (gap : ℚ) (p n u m J : ℕ) (i : Fin (CoarseTicket.supportCount u J)) : ℚ :=
  NativeWeights.weight gap p n u m J (frequency u J i).natAbs

/-- Executable rational sum of certified lost masses in the actual
emitted coefficient table. -/
def loss (gap : ℚ) (p n u m J : ℕ) : ℚ :=
  NativeWeights.sum (fun i => NativeWeights.weightLoss gap p n u m J
    (Int.ofNat i - (u * J : ℕ)).natAbs) (CoarseTicket.supportCount u J)

theorem loss_eq (gap : ℚ) (p n u m J : ℕ) :
    (loss gap p n u m J : ℝ) =
      ∑ i : Fin (CoarseTicket.supportCount u J),
        (NativeWeights.weightLoss gap p n u m J (frequency u J i).natAbs : ℝ) := by
  have h (f : ℕ → ℚ) (k : ℕ) :
      (NativeWeights.sum f k : ℝ) = ∑ i ∈ Finset.range k, (f i : ℝ) := by
    induction k with
    | zero => simp [NativeWeights.sum]
    | succ k ih => simp [NativeWeights.sum, Finset.sum_range_succ, ih]
  rw [loss, h, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Every signed segment branch is a contraction on the walk
workspace. It executes the same padded number of controlled slots. -/
theorem branch_norm {m : ℕ} (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup _ ℂ) (u J : ℕ) (hd : 0 < u * m)
    (k : ℤ) (hk : k.natAbs ≤ u * J) :
    ‖branchBlock V (laneCount (u * m) (u * J)) (u * m) k‖ ≤ 1 := by
  have hw : laneCount (u * m) k.natAbs ≤ laneCount (u * m) (u * J) := by
    unfold laneCount
    exact max_le_max_left 1 (Nat.div_le_div_right (by omega))
  have hnorm : ‖V‖ ≤ 1 := by
    have hv := Matrix.l2_opNorm_conjTranspose_mul_self V
    rw [show Vᴴ * V = 1 from Matrix.mem_unitaryGroup_iff'.mp hV, norm_one] at hv
    nlinarith [norm_nonneg V]
  have hdir : ‖if k < 0 then Vᴴ else V‖ ≤ 1 := by
    split <;> simpa [Matrix.l2_opNorm_conjTranspose] using hnorm
  rw [ScheduledFilter.branchPower V _ _ _ hd hw, norm_smul, norm_pow, norm_inv]
  have hdim : (1 : ℝ) ≤ Fintype.card (Fin (2 ^ m)) := by
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  rw [Complex.norm_natCast]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hdim))).trans
    ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hdir))

/-- The guarded success block uses native integer ticket counts and
the signed branches of the aligned physical schedule. -/
noncomputable def block {m : ℕ} (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (gap : ℚ) (p n u J bits : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  NativeTicket.success bits (weightAt gap p n u m J)
    (fun i => branchBlock V (laneCount (u * m) (u * J)) (u * m) (frequency u J i))

/-- Certified rounding and Taylor loss carry through the actual
interval guards to the signed scheduled success block. -/
theorem block_bound {m : ℕ} (V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup _ ℂ) (hm : 0 < m) (gap : ℚ) (hg : 0 < gap)
    (p n u J bits : ℕ) (hu : 0 < u)
    (hbox : (gap : ℝ) / (2 * Real.pi) ≤ 1)
    (hterms : ∀ i : Fin (CoarseTicket.supportCount u J),
      NativeWeights.EnoughTerms gap n u J (frequency u J i).natAbs) :
    let h := (gap : ℝ) / (2 * Real.pi)
    let C := block V gap p n u J bits
    ‖C‖ ≤ 1 ∧ ‖C - selectSuccess V h u m J‖ ≤
      CoarseTicket.supportCount u J * ((2 : ℝ) ^ bits)⁻¹ + (loss gap p n u m J : ℝ) := by
  let h := (gap : ℝ) / (2 * Real.pi)
  let ideal (i : Fin (CoarseTicket.supportCount u J)) := branchWeight h u m J (frequency u J i)
  let B (i : Fin (CoarseTicket.supportCount u J)) :=
    branchBlock V (laneCount (u * m) (u * J)) (u * m) (frequency u J i)
  have hh : 0 < h := by
    have hg' : (0 : ℝ) < gap := by exact_mod_cast hg
    unfold h
    positivity
  have hmass : ∑ i, ideal i ≤ 1 := by
    change ∑ i, branchWeight h u m J (frequencyEquiv u J i : ℤ) ≤ 1
    rw [Equiv.sum_comp (frequencyEquiv u J) (fun k => branchWeight h u m J (k : ℤ)), Finset.sum_coe_sort]
    exact sub_nonneg.mp (branchWeights_normalized h hh hbox u m J hu).2.1
  have hb i : ‖B i‖ ≤ 1 := by
    apply branch_norm V hV _ _ (Nat.mul_pos hu hm)
    have hi := Finset.mem_Icc.mp (frequencyEquiv u J i).property
    change -((u * J : ℕ) : ℤ) ≤ frequency u J i ∧ frequency u J i ≤ (u * J : ℕ) at hi
    omega
  have hW i := signed_weight gap hg p n u m J (frequency u J i) hbox (hterms i)
  have hin := NativeTicket.success_bound bits (weightAt gap p n u m J) ideal
    (fun i => (NativeWeights.weightLoss gap p n u m J (frequency u J i).natAbs : ℝ)) B
    hmass (fun i => (hW i).1) (fun i => (hW i).2.1) (fun i => (hW i).2.2) hb
  have he : ∑ i, (ideal i : ℂ) • B i = selectSuccess V h u m J := by
    change (∑ i, (branchWeight h u m J (frequencyEquiv u J i : ℤ) : ℂ) •
      branchBlock V (laneCount (u * m) (u * J)) (u * m) (frequencyEquiv u J i : ℤ)) = _
    rw [Equiv.sum_comp (frequencyEquiv u J) (fun k => (branchWeight h u m J (k : ℤ) : ℂ) •
      branchBlock V (laneCount (u * m) (u * J)) (u * m) (k : ℤ))]
    exact Finset.sum_coe_sort (Finset.Icc (-((u * J : ℕ) : ℤ)) ((u * J : ℕ) : ℤ))
      (fun k => (branchWeight h u m J k : ℂ) •
        branchBlock V (laneCount (u * m) (u * J)) (u * m) k)
  rwa [he, ← loss_eq] at hin

end QuantumAlgorithmResearch.QlsParallelDepth.NativeFilter
