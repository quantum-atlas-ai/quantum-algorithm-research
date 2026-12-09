import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSolveRounding
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem nat_product_size (a b A B : ℕ) (ha : a.size≤A) (hb : b.size≤B) :
    (a*b).size≤A+B := by
  have h := gaussian_integer_mul_bits (a:ℤ) (b:ℤ) A B
    (by simpa only [Int.natAbs_natCast] using ha) (by simpa only [Int.natAbs_natCast] using hb)
  simpa only [←Int.natCast_mul,Int.natAbs_natCast] using h

private theorem nat_power_size (D W n : ℕ) (hD : D.size≤W) :
    (D^n).size≤n*W+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (nat_product_size (D^n) D (n*W+1) W ih hD).trans (by nlinarith)

private theorem rational_state_word {d k : ℕ} (x : RHWDyadicState d k)
    (hD : 0<x.denominator) (hx : ‖rhwDyadicDecode x.denominator x.words‖≤2)
    (i : RHWHankelIndex d k) : (rhwDyadicWord x.words i).natAbs.size≤x.denominator.size+2 := by
  have hi := (PiLp.norm_apply_le (rhwDyadicDecode x.denominator x.words) i).trans hx
  change |(rhwDyadicWord x.words i:ℝ)/(x.denominator:ℝ)|≤2 at hi
  rw [abs_div,abs_of_pos (show (0:ℝ)<x.denominator by exact_mod_cast hD)] at hi
  have hv := (div_le_iff₀ (show (0:ℝ)<x.denominator by exact_mod_cast hD)).mp hi
  have hden : (x.denominator:ℝ)<(2:ℝ)^x.denominator.size := by exact_mod_cast Nat.lt_size_self x.denominator
  have hb : ((rhwDyadicWord x.words i).natAbs:ℝ)<(2:ℝ)^(x.denominator.size+2) := by
    rw [Nat.cast_natAbs,Int.cast_abs,pow_add]
    norm_num
    nlinarith [pow_pos (by norm_num : (0:ℝ)<2) x.denominator.size]
  apply Nat.size_le.mpr
  exact_mod_cast hb

/-- G621: every actual rational state has an explicit iteration-dependent width. -/
theorem rhw_dyadic_state_words_certificate : ∀ (d k n : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let x := rhwDyadicLoop d k a K n
  x.denominator.size≤n*(2*K.size+a.precision+1)+1 ∧
  ∀ i : RHWHankelIndex d k,
    (rhwDyadicWord x.words i).natAbs.size≤n*(2*K.size+a.precision+1)+3 := by
  intro d k n a
  let K := rhwDyadicCondition d a
  let x := rhwDyadicLoop d k a K n
  have hc := rhw_dyadic_loop_certificate d k n a
  have hK : 1≤K := (rhw_dyadic_data_certificate d k a).1
  have hK2 : (K^2).size≤2*K.size := by
    simpa only [pow_two,two_mul] using nat_product_size K K K.size K.size le_rfl le_rfl
  have hbase : (K^2*2^a.precision).size≤2*K.size+a.precision+1 := by
    have h := nat_product_size (K^2) (2^a.precision) (2*K.size) (a.precision+1) hK2 (by rw [Nat.size_pow])
    omega
  have hden : x.denominator.size≤n*(2*K.size+a.precision+1)+1 := by
    rw [show x.denominator=(K^2*2^a.precision)^n from hc.1]
    exact nat_power_size _ _ n hbase
  have he : ‖rhwDyadicDecode x.denominator x.words-rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤1 :=
    hc.2.2.trans (pow_le_one₀ (rhw_dyadic_rate_nonneg K hK) (sub_le_self _ (by positivity)))
  have hw := (rhw_hankel_solve_certificate d k (rhwDyadicCoefficients a)).2.2.2 (rhwHankelUnit d k)
  have hwn : ‖rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤1 := by
    simpa [rhwHankelSolution,rhwHankelUnit] using hw.2.2
  have hv : ‖rhwDyadicDecode x.denominator x.words‖≤2 := by
    have h := norm_add_le
      (rhwDyadicDecode x.denominator x.words-rhwHankelSolution d k (rhwDyadicCoefficients a))
      (rhwHankelSolution d k (rhwDyadicCoefficients a))
    rw [sub_add_cancel] at h
    linarith
  refine ⟨hden,fun i => ?_⟩
  change (rhwDyadicWord x.words i).natAbs.size≤n*(2*K.size+a.precision+1)+3
  exact (rational_state_word x hc.2.1 hv i).trans (by omega)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
