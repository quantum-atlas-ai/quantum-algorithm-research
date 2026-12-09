import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSolveConvergence
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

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
  nlinarith only [ht]

private theorem binary_division_floor (n : ℤ) (D p : ℕ) :
    (gaussianScanIntDiv ((2:ℤ)^p*n) D).value=
      Int.floor ((2:ℝ)^p*((n:ℝ)/(D:ℝ))) := by
  rw [gaussian_scan_int_div_value,gaussian_unreduced_round_eq,gaussian_rational_round_eq_floor]
  push_cast
  rfl

/-- G617: the two materialized integer blocks have Euclidean roundoff control. -/
theorem rhw_dyadic_rounding_certificate : ∀ (d k p : ℕ) (x : RHWDyadicState d k), 0<x.denominator →
  (∀ i : RHWHankelIndex d k,
    |(rhwDyadicWord (rhwDyadicRound d k p x) i:ℝ)/(2:ℝ)^p-
      (rhwDyadicWord x.words i:ℝ)/(x.denominator:ℝ)|≤1/(2:ℝ)^p) ∧
  ‖rhwDyadicDecode (2^p) (rhwDyadicRound d k p x)-
    rhwDyadicDecode x.denominator x.words‖≤(2*(d-k+1):ℕ)/(2:ℝ)^p := by
  intro d k p x _hD
  have hi (i : RHWHankelIndex d k) :
      |(rhwDyadicWord (rhwDyadicRound d k p x) i:ℝ)/(2:ℝ)^p-
        (rhwDyadicWord x.words i:ℝ)/(x.denominator:ℝ)|≤1/(2:ℝ)^p := by
    simp only [rhwDyadicRound,rhw_dyadic_word_pack,binary_division_floor]
    exact scalar_floor_error p _
  refine ⟨hi,?_⟩
  apply (rhw_hankel_norm_le_sum _).trans
  calc
    _ ≤ ∑ _i : RHWHankelIndex d k, 1/(2:ℝ)^p := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [PiLp.sub_apply,rhw_dyadic_decode_apply,Nat.cast_pow,Nat.cast_ofNat,Real.norm_eq_abs] using hi i
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,RHWHankelIndex,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring

private theorem round_budget (d k r : ℕ) :
    (2*(d-k+1):ℕ)/(2:ℝ)^(rhwDyadicPrecision d k r)≤1/(2:ℝ)^(r+2) := by
  let C := 2*(d-k+1)
  have hc : (C:ℝ)≤(2:ℝ)^C.size := by exact_mod_cast (Nat.lt_size_self C).le
  change (C:ℝ)/(2:ℝ)^(r+C.size+2)≤_
  calc
    _ ≤ (2:ℝ)^C.size/(2:ℝ)^(r+C.size+2) := div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [show r+C.size+2=(r+2)+C.size by omega,pow_add]
      field_simp

private theorem sum_budget (r : ℕ) :
    1/(2:ℝ)^(r+2)+1/(2:ℝ)^(r+2)≤1/(2:ℝ)^r := by
  rw [pow_add]
  norm_num
  have hp : 0<(2:ℝ)^r := by positivity
  field_simp
  norm_num

theorem rhw_dyadic_run_error (d k r : ℕ) (a : GaussianDyadicArray d) :
    ‖rhwDyadicValue (rhwDyadicRun d k r a)-rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤1/(2:ℝ)^r := by
  let out := rhwDyadicRun d k r a
  have hd : 0<out.exactState.denominator :=
    (rhw_dyadic_loop_certificate d k (rhwDyadicIterations d r a) a).2.1
  have hr := (rhw_dyadic_rounding_certificate d k out.precision out.exactState hd).2
  have he := (rhw_dyadic_stopping_certificate d k r a).2.2
  have hb : (2*(d-k+1):ℕ)/(2:ℝ)^out.precision≤1/(2:ℝ)^(r+2) := round_budget d k r
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (rhwDyadicValue out) (rhwDyadicDecode out.exactState.denominator out.exactState.words)
    (rhwHankelSolution d k (rhwDyadicCoefficients a))
  exact (ht.trans (add_le_add (hr.trans hb) he)).trans (sum_budget r)

private theorem output_word_bits {d k : ℕ} (p : ℕ) (w : RHWDyadicWords d k)
    (hn : ‖rhwDyadicDecode (2^p) w‖≤2) (i : RHWHankelIndex d k) :
    (rhwDyadicWord w i).natAbs.size≤p+2 := by
  have hi := (PiLp.norm_apply_le (rhwDyadicDecode (2^p) w) i).trans hn
  change |(rhwDyadicWord w i:ℝ)/((2^p:ℕ):ℝ)|≤2 at hi
  rw [Nat.cast_pow,Nat.cast_ofNat,abs_div,abs_of_pos (pow_pos (by norm_num : (0:ℝ)<2) p)] at hi
  have hv := (div_le_iff₀ (by positivity : (0:ℝ)<2^p)).mp hi
  have hb : ((rhwDyadicWord w i).natAbs:ℝ)<(2:ℝ)^(p+2) := by
    rw [Nat.cast_natAbs,Int.cast_abs,pow_add]
    norm_num
    nlinarith [pow_pos (by norm_num : (0:ℝ)<2) p]
  apply Nat.size_le.mpr
  exact_mod_cast hb

/-- G618: same finite returned words approximate the original mathematical solve. -/
theorem rhw_dyadic_run_certificate : ∀ (d k r : ℕ) (a : GaussianDyadicArray d),
  let out := rhwDyadicRun d k r a
  out.precision=r+(2*(d-k+1)).size+2 ∧
  ‖rhwDyadicValue out-rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤1/(2:ℝ)^r ∧
  ∀ i : RHWHankelIndex d k,
    |rhwDyadicValue out i-rhwHankelSolution d k (rhwDyadicCoefficients a) i|≤1/(2:ℝ)^r ∧
    (rhwDyadicWord out.words i).natAbs.size≤out.precision+2 := by
  intro d k r a
  let out := rhwDyadicRun d k r a
  let w := rhwHankelSolution d k (rhwDyadicCoefficients a)
  have he := rhw_dyadic_run_error d k r a
  have hw := (rhw_hankel_solve_certificate d k (rhwDyadicCoefficients a)).2.2.2 (rhwHankelUnit d k)
  have hwn : ‖w‖≤1 := by simpa [w, rhwHankelSolution, rhwHankelUnit] using hw.2.2
  have ht : 1/(2:ℝ)^r≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have ho : ‖rhwDyadicValue out‖≤2 := by
    have hh := norm_add_le (rhwDyadicValue out-w) w
    rw [sub_add_cancel] at hh
    linarith
  refine ⟨rfl,he,fun i => ⟨?_,output_word_bits out.precision out.words ho i⟩⟩
  have h := PiLp.norm_apply_le (rhwDyadicValue out-w) i
  exact h.trans he

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
