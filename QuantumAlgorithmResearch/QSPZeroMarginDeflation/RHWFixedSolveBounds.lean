import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedSolveConvergence
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem rhw_fixed_run_error (d k r : ℕ) (a : GaussianDyadicArray d) :
    ‖rhwFixedValue (rhwFixedRun d k r a)-rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤1/(2:ℝ)^r := by
  have he := rhw_fixed_loop_certificate d k (rhwFixedPrecision d k r a) (rhwDyadicIterations d r a) a
  have hd := rhw_dyadic_rate_decay (rhwDyadicCondition d a) r (rhw_dyadic_data_certificate d k a).1
  have hb := rhw_fixed_roundoff_budget d k r a
  have hsum : 1/(2:ℝ)^(r+2)+1/(2:ℝ)^(r+3)≤1/(2:ℝ)^r := by
    rw [pow_add (2:ℝ) r 2,pow_add (2:ℝ) r 3]
    have hp : 0<(2:ℝ)^r := by positivity
    field_simp
    norm_num
  exact he.trans ((add_le_add hd hb).trans hsum)

theorem rhw_fixed_retained_norm (d k r n : ℕ) (a : GaussianDyadicArray d) :
  let p := rhwFixedPrecision d k r a
  let v := rhwFixedLoop d k a (rhwDyadicCondition d a) p n
  ‖rhwDyadicDecode (2^p) v‖≤3 := by
  let K := rhwDyadicCondition d a
  let p := rhwFixedPrecision d k r a
  let v := rhwFixedLoop d k a K p n
  let w := rhwHankelSolution d k (rhwDyadicCoefficients a)
  have hK : 1≤K := (rhw_dyadic_data_certificate d k a).1
  have hrate : (1-1/(2*(K:ℝ)^2))^n≤1 :=
    pow_le_one₀ (rhw_dyadic_rate_nonneg K hK) (sub_le_self _ (by positivity))
  have hb := rhw_fixed_roundoff_budget d k r a
  have hb1 : 1/(2:ℝ)^(r+3)≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have he : ‖rhwDyadicDecode (2^p) v-w‖≤2 := by
    have h := rhw_fixed_loop_certificate d k p n a
    exact h.trans ((add_le_add hrate (hb.trans hb1)).trans_eq (by norm_num))
  have hwn : ‖w‖≤1 := by
    have h := ((rhw_hankel_solve_certificate d k (rhwDyadicCoefficients a)).2.2.2 (rhwHankelUnit d k)).2.2
    simpa [w,rhwHankelSolution,rhwHankelUnit] using h
  have ht := norm_add_le (rhwDyadicDecode (2^p) v-w) w
  rw [sub_add_cancel] at ht
  exact ht.trans (by linarith)

private theorem fixed_word_bits {d k : ℕ} (p : ℕ) (v : RHWDyadicWords d k)
    (hv : ‖rhwDyadicDecode (2^p) v‖≤3) (i : RHWHankelIndex d k) :
    (rhwDyadicWord v i).natAbs.size≤p+2 := by
  have hi := (PiLp.norm_apply_le (rhwDyadicDecode (2^p) v) i).trans hv
  change |(rhwDyadicWord v i:ℝ)/((2^p:ℕ):ℝ)|≤3 at hi
  rw [Nat.cast_pow,Nat.cast_ofNat,abs_div,abs_of_pos (pow_pos (by norm_num : (0:ℝ)<2) p)] at hi
  have hh := (div_le_iff₀ (by positivity : (0:ℝ)<2^p)).mp hi
  have hn : ((rhwDyadicWord v i).natAbs:ℝ)<(2:ℝ)^(p+2) := by
    rw [Nat.cast_natAbs,Int.cast_abs,pow_add]
    norm_num
    nlinarith [pow_pos (by norm_num : (0:ℝ)<2) p]
  exact Nat.size_le.mpr (by exact_mod_cast hn)

/-- G631: explicit stopping and accuracy of the newly computed fixed-point words. -/
theorem rhw_fixed_run_certificate : ∀ (d k r : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let out := rhwFixedRun d k r a
  out.condition=K ∧ out.iterations=2*K^2*(r+2) ∧
  out.precision=r+(2*(d-k+1)).size+2*K.size+4 ∧
  ‖rhwFixedValue out-rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤1/(2:ℝ)^r ∧
  ∀ i : RHWHankelIndex d k,
    |rhwFixedValue out i-rhwHankelSolution d k (rhwDyadicCoefficients a) i|≤1/(2:ℝ)^r ∧
    (rhwDyadicWord out.words i).natAbs.size≤out.precision+2 := by
  intro d k r a
  have he := rhw_fixed_run_error d k r a
  refine ⟨rfl,rfl,rfl,he,fun i => ⟨?_,?_⟩⟩
  · exact (PiLp.norm_apply_le
      (rhwFixedValue (rhwFixedRun d k r a)-rhwHankelSolution d k (rhwDyadicCoefficients a)) i).trans he
  · exact fixed_word_bits _ _ (rhw_fixed_retained_norm d k r (rhwDyadicIterations d r a) a) i

private theorem product_size (a b A B : ℕ) (ha : a.size≤A) (hb : b.size≤B) :
    (a*b).size≤A+B := by
  have h := gaussian_integer_mul_bits (a:ℤ) (b:ℤ) A B
    (by simpa only [Int.natAbs_natCast] using ha) (by simpa only [Int.natAbs_natCast] using hb)
  simpa only [←Int.natCast_mul,Int.natAbs_natCast] using h

private theorem fraction_word_bits {d k : ℕ} (v : RHWDyadicWords d k) (D : ℕ)
    (hD : 0<D) (hv : ‖rhwDyadicDecode D v‖≤3) (i : RHWHankelIndex d k) :
    (rhwDyadicWord v i).natAbs.size≤D.size+2 := by
  have hi := (PiLp.norm_apply_le (rhwDyadicDecode D v) i).trans hv
  change |(rhwDyadicWord v i:ℝ)/(D:ℝ)|≤3 at hi
  rw [abs_div,abs_of_pos (show (0:ℝ)<D by exact_mod_cast hD)] at hi
  have hh := (div_le_iff₀ (show (0:ℝ)<D by exact_mod_cast hD)).mp hi
  have hd : (D:ℝ)<(2:ℝ)^D.size := by exact_mod_cast Nat.lt_size_self D
  have hn : ((rhwDyadicWord v i).natAbs:ℝ)<(2:ℝ)^(D.size+2) := by
    rw [Nat.cast_natAbs,Int.cast_abs,pow_add]
    norm_num
    nlinarith [pow_pos (by norm_num : (0:ℝ)<2) D.size]
  exact Nat.size_le.mpr (by exact_mod_cast hn)

/-- G632: every retained vector and actual pre-round child has n-independent width. -/
theorem rhw_fixed_state_words_certificate : ∀ (d k r n : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let p := rhwFixedPrecision d k r a
  let v := rhwFixedLoop d k a K p n
  let child := rhwDyadicStep d k a K ⟨v,2^p⟩
  (2^p:ℕ).size=p+1 ∧
  child.denominator=K^2*2^a.precision*2^p ∧
  child.denominator.size≤2*K.size+a.precision+p+2 ∧
  ∀ i : RHWHankelIndex d k,
    (rhwDyadicWord v i).natAbs.size≤p+2 ∧
    (rhwDyadicWord child.words i).natAbs.size≤2*K.size+a.precision+p+4 ∧
    ((2:ℤ)^p*rhwDyadicWord child.words i).natAbs.size≤2*K.size+a.precision+2*p+5 := by
  intro d k r n a
  let K := rhwDyadicCondition d a
  let p := rhwFixedPrecision d k r a
  let v := rhwFixedLoop d k a K p n
  let child := rhwDyadicStep d k a K ⟨v,2^p⟩
  have hK : 1≤K := (rhw_dyadic_data_certificate d k a).1
  have hKp : 0<K := by omega
  have hK2 : (K^2).size≤2*K.size := by
    simpa only [pow_two,two_mul] using product_size K K K.size K.size le_rfl le_rfl
  have hbase := product_size (K^2) (2^a.precision) (2*K.size) (a.precision+1) hK2 (by rw [Nat.size_pow])
  have hden : child.denominator.size≤2*K.size+a.precision+p+2 := by
    have h := product_size (K^2*2^a.precision) (2^p) (2*K.size+(a.precision+1)) (p+1) hbase (by rw [Nat.size_pow])
    exact h.trans (by omega)
  have hst := rhw_dyadic_step_certificate d k a K ⟨v,2^p⟩ hKp (by positivity)
  have hnorm : ‖rhwDyadicDecode child.denominator child.words‖≤3 := by
    let w := rhwHankelSolution d k (rhwDyadicCoefficients a)
    have hval : rhwDyadicDecode child.denominator child.words=
        rhwDyadicDecode (2^p) v+(1/(K:ℝ)^2) • (rhwHankelUnit d k-
          rhwHankelSystem d k (rhwDyadicCoefficients a) (rhwDyadicDecode (2^p) v)) := hst.2.2
    have hc : ‖rhwDyadicDecode child.denominator child.words-w‖≤
        (1-1/(2*(K:ℝ)^2))*‖rhwDyadicDecode (2^p) v-w‖ := by
      rw [hval]
      exact rhw_fixed_affine_contraction d k a (rhwDyadicDecode (2^p) v)
    have hq : 0≤1-1/(2*(K:ℝ)^2) := rhw_dyadic_rate_nonneg K hK
    have hq1 : 1-1/(2*(K:ℝ)^2)≤1 := sub_le_self _ (by positivity)
    have hb := rhw_fixed_roundoff_budget d k r a
    have hb1 : 1/(2:ℝ)^(r+3)≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    have hrate : (1-1/(2*(K:ℝ)^2))^n≤1 := pow_le_one₀ hq hq1
    have he : ‖rhwDyadicDecode (2^p) v-w‖≤2 :=
      (rhw_fixed_loop_certificate d k p n a).trans ((add_le_add hrate (hb.trans hb1)).trans_eq (by norm_num))
    have hh : ‖rhwDyadicDecode child.denominator child.words-w‖≤2 :=
      hc.trans ((mul_le_mul hq1 he (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
    have hwn : ‖w‖≤1 := by
      have h := ((rhw_hankel_solve_certificate d k (rhwDyadicCoefficients a)).2.2.2 (rhwHankelUnit d k)).2.2
      simpa [w,rhwHankelSolution,rhwHankelUnit] using h
    have ht := norm_add_le (rhwDyadicDecode child.denominator child.words-w) w
    rw [sub_add_cancel] at ht
    linarith only [ht,hh,hwn]
  refine ⟨by rw [Nat.size_pow],rfl,hden,fun i => ?_⟩
  have hi : (rhwDyadicWord child.words i).natAbs.size≤2*K.size+a.precision+p+4 :=
    (fraction_word_bits child.words child.denominator hst.2.1 hnorm i).trans (by omega)
  refine ⟨fixed_word_bits p v (rhw_fixed_retained_norm d k r n a) i,hi,?_⟩
  have h := gaussian_integer_mul_bits ((2:ℤ)^p) (rhwDyadicWord child.words i) (p+1)
    (2*K.size+a.precision+p+4) (by simp [Int.natAbs_pow,Nat.size_pow]) hi
  change ((2:ℤ)^p*rhwDyadicWord child.words i).natAbs.size≤2*K.size+a.precision+2*p+5
  exact h.trans (by omega)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
