import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleFractionExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedule
set_option backward.isDefEq.respectTransparency false
/-! Quadratic bounds for the actual framed fraction macro budgets. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer

theorem signed_encoding_length (z : ℤ) :
    (signedEncoding z).length = z.natAbs.size + 1 := by
  simp only [signedEncoding, rawScheduleSignedEncoding, List.length_cons,
    Nat.size_eq_bits_len]

private theorem integer_add_size (a b : ℤ) :
    (a + b).natAbs.size ≤ a.natAbs.size + b.natAbs.size + 1 := by
  apply Nat.size_le.mpr
  have ht : (a + b).natAbs ≤ a.natAbs + b.natAbs := by
    have h := abs_add_le a b
    simpa only [← Int.natCast_natAbs, ← Int.natCast_add, Int.ofNat_le] using h
  have ha : a.natAbs < 2 ^ (a.natAbs.size + b.natAbs.size) :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : b.natAbs < 2 ^ (a.natAbs.size + b.natAbs.size) :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ]
  omega

private theorem integer_sub_size (a b : ℤ) :
    (a - b).natAbs.size ≤ a.natAbs.size + b.natAbs.size + 1 := by
  simpa only [sub_eq_add_neg, Int.natAbs_neg] using integer_add_size a (-b)

private theorem integer_mul_size (a b : ℤ) :
    (a * b).natAbs.size ≤ a.natAbs.size + b.natAbs.size := by
  apply Nat.size_le.mpr
  rw [Int.natAbs_mul, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem signed_macro_bound_quadratic (op : SignedOp) (x y : ℤ) :
    signedMacroBound op x y ≤ 256 * (x.natAbs.size + y.natAbs.size + 1) ^ 2 := by
  let S := x.natAbs.size + y.natAbs.size + 1
  have hs : 1 ≤ S := by dsimp only [S]; omega
  have hsq : S ≤ S ^ 2 := by nlinarith
  have hm : max x.natAbs.size y.natAbs.size ≤ x.natAbs.size + y.natAbs.size :=
    max_le (by omega) (by omega)
  have hr : (signedOpBits op x y).length ≤ 2 * S := by
    have ha := integer_add_size x y
    have hb := integer_sub_size x y
    have hc := integer_mul_size x y
    cases op <;> simp only [signedOpBits, signedOpValue, signed_encoding_length,
      List.length_cons, List.length_nil] <;> dsimp only [S] <;> omega
  have hk : signedKernelBudget op x.natAbs.bits y.natAbs.bits ≤ 80 * S ^ 2 := by
    cases op <;> simp only [signedKernelBudget, binarySignedArithmeticBudget,
      binarySignedMulBudget, Nat.size_eq_bits_len]
    all_goals dsimp only [S] at *
    all_goals nlinarith
  dsimp only [signedMacroBound]
  rw [signed_encoding_length, signed_encoding_length]
  change _ ≤ 256 * S ^ 2
  dsimp only [S] at hr hk hsq ⊢
  nlinarith

theorem signed_macro_bound_of_size (op : SignedOp) (x y : ℤ) (W : ℕ)
    (hw : x.natAbs.size + y.natAbs.size + 1 ≤ W) :
    signedMacroBound op x y ≤ 256 * W ^ 2 :=
  (signed_macro_bound_quadratic op x y).trans
    (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hw 2))

private theorem num_size (x : RawScheduleFraction) : x.num.natAbs.size ≤ x.width :=
  Nat.le_max_left _ _

private theorem den_size (x : RawScheduleFraction) : x.den.natAbs.size ≤ x.width :=
  Nat.le_max_right _ _

theorem fmul_budget_quadratic (x y : RawScheduleFraction) :
    fmulBudget x y ≤ 1024 * (x.width + y.width + 1) ^ 2 := by
  let W := x.width + y.width + 1
  have hw : 1 ≤ W := by dsimp only [W]; omega
  have hn := signed_macro_bound_of_size .mul x.num y.num W (by
    have hx := num_size x; have hy := num_size y; dsimp only [W]; omega)
  have hd := signed_macro_bound_of_size .mul x.den y.den W (by
    have hx := den_size x; have hy := den_size y; dsimp only [W]; omega)
  change fmulBudget x y ≤ 1024 * W ^ 2
  dsimp only [fmulBudget]
  nlinarith

theorem fadd_sub_budget_quadratic (sub : Bool) (x y : RawScheduleFraction) :
    faddSubBudget sub x y ≤ 2048 * (x.width + y.width + 1) ^ 2 := by
  let W := x.width + y.width + 1
  have hw : 1 ≤ W := by dsimp only [W]; omega
  have hxn := num_size x
  have hxd := den_size x
  have hyn := num_size y
  have hyd := den_size y
  have h₁ := signed_macro_bound_of_size .mul x.num y.den W (by dsimp only [W]; omega)
  have h₂ := signed_macro_bound_of_size .mul y.num x.den W (by dsimp only [W]; omega)
  have h₄ := signed_macro_bound_of_size .mul x.den y.den W (by dsimp only [W]; omega)
  have ha := integer_mul_size x.num y.den
  have hb := integer_mul_size y.num x.den
  have h₃ := signed_macro_bound_of_size (faddSubOp sub) (x.num * y.den)
    (y.num * x.den) (2 * W) (by dsimp only [W]; omega)
  have hla : (signedEncoding (x.num * y.den)).length ≤ W := by
    rw [signed_encoding_length]; dsimp only [W]; omega
  have hlb : (signedEncoding (y.num * x.den)).length ≤ W := by
    rw [signed_encoding_length]; dsimp only [W]; omega
  change faddSubBudget sub x y ≤ 2048 * W ^ 2
  dsimp only [faddSubBudget]
  nlinarith

theorem fabs_budget_quadratic (x : RawScheduleFraction) :
    fabsBudget x ≤ 1024 * (x.width + 1) ^ 2 := by
  let W := x.width + 1
  have hw : 1 ≤ W := by dsimp only [W]; omega
  have hxn := num_size x
  have hxd := den_size x
  have h₁ := signed_macro_bound_of_size .le x.num 0 W (by
    simp only [Int.natAbs_zero, Nat.size_zero]; dsimp only [W]; omega)
  have h₂ := signed_macro_bound_of_size .sub 0 x.num W (by
    simp only [Int.natAbs_zero, Nat.size_zero]; dsimp only [W]; omega)
  have hz := (num_size (rawScheduleAbs x).value).trans (raw_schedule_abs_work x).1
  have hla : (signedEncoding (rawScheduleAbs x).value.num).length ≤ W + 1 := by
    rw [signed_encoding_length]; dsimp only [W]; omega
  have hld : (signedEncoding x.den).length ≤ W := by
    rw [signed_encoding_length]; dsimp only [W]; omega
  have hln : (signedEncoding (-x.num)).length ≤ W := by
    rw [signed_encoding_length, Int.natAbs_neg]; dsimp only [W]; omega
  change fabsBudget x ≤ 1024 * W ^ 2
  dsimp only [fabsBudget]
  nlinarith

theorem finv_budget_quadratic (x : RawScheduleFraction) :
    finvBudget x ≤ 2048 * (x.width + 1) ^ 2 := by
  let W := x.width + 1
  have hw : 1 ≤ W := by dsimp only [W]; omega
  have hxn := num_size x
  have hxd := den_size x
  have h₁ := signed_macro_bound_of_size .le x.num 0 W (by
    simp only [Int.natAbs_zero, Nat.size_zero]; dsimp only [W]; omega)
  have h₂ := signed_macro_bound_of_size .le 0 x.num W (by
    simp only [Int.natAbs_zero, Nat.size_zero]; dsimp only [W]; omega)
  have h₃ := signed_macro_bound_of_size .sub 0 x.num W (by
    simp only [Int.natAbs_zero, Nat.size_zero]; dsimp only [W]; omega)
  have h₄ := signed_macro_bound_of_size .sub 0 x.den W (by
    simp only [Int.natAbs_zero, Nat.size_zero]; dsimp only [W]; omega)
  have hzn := (num_size (rawScheduleInv x).value).trans (raw_schedule_inv_work x).1
  have hzd := (den_size (rawScheduleInv x).value).trans (raw_schedule_inv_work x).1
  have hln : (signedEncoding (rawScheduleInv x).value.num).length ≤ W + 1 := by
    rw [signed_encoding_length]; dsimp only [W]; omega
  have hld : (signedEncoding (rawScheduleInv x).value.den).length ≤ W + 1 := by
    rw [signed_encoding_length]; dsimp only [W]; omega
  have htn : (signedEncoding (-x.num)).length ≤ W := by
    rw [signed_encoding_length, Int.natAbs_neg]; dsimp only [W]; omega
  have htd : (signedEncoding (-x.den)).length ≤ W := by
    rw [signed_encoding_length, Int.natAbs_neg]; dsimp only [W]; omega
  change finvBudget x ≤ 2048 * W ^ 2
  dsimp only [finvBudget]
  nlinarith

theorem fdiv_budget_quadratic (x y : RawScheduleFraction) :
    fdivBudget x y ≤ 8192 * (x.width + y.width + 1) ^ 2 := by
  let W := x.width + y.width + 1
  let iy := (rawScheduleInv y).value
  have hw : 1 ≤ W := by dsimp only [W]; omega
  have hiw : iy.width ≤ y.width + 1 := (raw_schedule_inv_work y).1
  have hb₁ := finv_budget_quadratic y
  have hp₁ : (y.width + 1) ^ 2 ≤ W ^ 2 :=
    Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
  have hb₂ := fmul_budget_quadratic x iy
  have hp₂ : (x.width + iy.width + 1) ^ 2 ≤ (2 * W) ^ 2 :=
    Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
  have hln : (signedEncoding iy.num).length ≤ W + 1 := by
    rw [signed_encoding_length]
    have hn := num_size iy
    dsimp only [W]; omega
  have hld : (signedEncoding iy.den).length ≤ W + 1 := by
    rw [signed_encoding_length]
    have hd := den_size iy
    dsimp only [W]; omega
  change fdivBudget x y ≤ 8192 * W ^ 2
  change finvBudget y + fmulBudget x iy + (signedEncoding iy.num).length +
    (signedEncoding iy.den).length + 5 ≤ 8192 * W ^ 2
  nlinarith

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
