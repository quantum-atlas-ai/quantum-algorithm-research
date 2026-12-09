import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteAtanRaw
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem scalar_floor_error (p : ℕ) (z : ℝ) :
    |(Int.floor ((2:ℝ)^p*z):ℝ)/(2:ℝ)^p-z|≤1/(2:ℝ)^p := by
  have hp : 0<(2:ℝ)^p := by positivity
  have hf := Int.floor_le ((2:ℝ)^p*z)
  have ht := Int.lt_floor_add_one ((2:ℝ)^p*z)
  have hlo : (Int.floor ((2:ℝ)^p*z):ℝ)/(2:ℝ)^p≤z :=
    (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using hf)
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  apply (le_div_iff₀ hp).mpr
  rw [neg_sub,sub_mul,div_mul_cancel₀ _ hp.ne']
  linarith

theorem rhw_finite_atan_binary_error (n : ℤ) (D p : ℕ) :
    |((gaussianScanIntDiv (n*(2:ℤ)^p) D).value:ℝ)/(2:ℝ)^p-(n:ℝ)/D|≤1/(2:ℝ)^p := by
  have he : (gaussianScanIntDiv (n*(2:ℤ)^p) D).value=
      Int.floor ((2:ℝ)^p*((n:ℝ)/D)) := by
    rw [mul_comm n,gaussian_scan_int_div_value,gaussian_unreduced_round_eq,gaussian_rational_round_eq_floor]
    push_cast
    rfl
  rw [he]
  exact scalar_floor_error p _

private theorem final_budget (s : ℕ) :
    1/(2:ℝ)^(s+2)+1/(2:ℝ)^(s+1)≤1/(2:ℝ)^s := by
  rw [pow_add,pow_add]
  norm_num
  have hp : 0<(2:ℝ)^s := by positivity
  field_simp
  norm_num

private theorem angle_word_bits (p : ℕ) (n : ℤ)
    (hn : |(n:ℝ)/(2:ℝ)^p|≤3) : n.natAbs.size≤p+3 := by
  have hp : 0<(2:ℝ)^p := by positivity
  rw [abs_div,abs_of_pos hp] at hn
  have hb := (div_le_iff₀ hp).mp hn
  have hc : (n.natAbs:ℝ)<(2:ℝ)^(p+3) := by
    rw [Nat.cast_natAbs,Int.cast_abs,pow_add]
    norm_num
    nlinarith
  apply Nat.size_le.mpr
  exact_mod_cast hc

/-- G626: a real angle is returned as an actual bounded finite integer word. -/
theorem rhw_finite_atan_certificate (a : ℤ) (D s : ℕ) (hD : 0<D) :
    let r := rhwFiniteAtanRun a D s
    r.precision=s+2 ∧ |rhwFiniteAngleValue r-Real.arctan ((a:ℝ)/D)|≤1/(2:ℝ)^s ∧
      r.numerator.natAbs.size ≤ s + 5 := by
  let r := rhwFiniteAtanRun a D s
  let v := rhwAtanRaw a D s
  have hr := rhw_finite_atan_binary_error v.numerator v.denominator (s+2)
  have hv := (rhw_finite_atan_raw_certificate a D s hD).2
  have he : |rhwFiniteAngleValue r-Real.arctan ((a:ℝ)/D)|≤1/(2:ℝ)^s :=
    ((abs_sub_le (rhwFiniteAngleValue r) ((v.numerator:ℝ)/v.denominator)
      (Real.arctan ((a:ℝ)/D))).trans (add_le_add hr hv)).trans (final_budget s)
  refine ⟨rfl,he,?_⟩
  have hat : |Real.arctan ((a:ℝ)/D)|≤2 := by
    apply abs_le.mpr
    have hp := Real.pi_lt_four
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan ((a:ℝ)/D),Real.arctan_lt_pi_div_two ((a:ℝ)/D)]
  have he1 : 1/(2:ℝ)^s≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hn : |rhwFiniteAngleValue r|≤3 := by
    have hh := abs_add_le (rhwFiniteAngleValue r-Real.arctan ((a:ℝ)/D)) (Real.arctan ((a:ℝ)/D))
    rw [sub_add_cancel] at hh
    linarith
  have hw := angle_word_bits r.precision r.numerator hn
  exact hw

/-- G627: the array consumes each numerical first/second word, not its true angle. -/
theorem rhw_finite_atan_array_certificate (n s : ℕ) (xs : Vector RHWDyadicPhaseWords n)
    (hx : ∀ i : Fin n, 0<(xs[i.val]'(i.isLt)).first) :
    let out := rhwFiniteAtanArray s xs
    ∀ i : Fin n,
      out[i.val]=rhwFiniteAtanRun (xs[i.val]'(i.isLt)).second (xs[i.val]'(i.isLt)).first.toNat s ∧
      (out[i.val]'(i.isLt)).precision=s+2 ∧
      |rhwFiniteAngleValue (out[i.val]'(i.isLt))-rhwDyadicWordAngle (xs[i.val]'(i.isLt))|≤1/(2:ℝ)^s ∧
      (out[i.val]'(i.isLt)).numerator.natAbs.size ≤ s + 5 := by
  dsimp only
  intro i
  have hi := hx i
  have hd : 0<(xs[i.val]'(i.isLt)).first.toNat := by omega
  have hc : (((xs[i.val]'(i.isLt)).first.toNat:ℕ):ℝ)=((xs[i.val]'(i.isLt)).first:ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hi))
  simp only [rhwFiniteAtanArray,Vector.getElem_map]
  refine ⟨trivial,?_⟩
  have h := rhw_finite_atan_certificate (xs[i.val]'(i.isLt)).second _ s hd
  rw [hc] at h
  exact h

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
