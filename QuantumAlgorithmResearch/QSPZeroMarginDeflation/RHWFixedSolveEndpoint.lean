import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedSolveBounds
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelAngle
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem guard_budgets (K s : ℕ) (hK : 1≤K) :
    1/(2:ℝ)^(s+4*K.size+8)≤1/(2*(K:ℝ)^2) ∧
    16*(K:ℝ)^4*(1/(2:ℝ)^(s+4*K.size+8))≤1/(2:ℝ)^s := by
  have hKr : (0:ℝ)<K := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hk : (K:ℝ)≤(2:ℝ)^K.size := by exact_mod_cast (Nat.lt_size_self K).le
  have hk2 : (K:ℝ)^2≤(2:ℝ)^(2*K.size) := by
    rw [Nat.mul_comm 2 K.size,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hk 2
  have hk4 : (K:ℝ)^4≤(2:ℝ)^(4*K.size) := by
    rw [Nat.mul_comm 4 K.size,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hk 4
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    calc
      2*(K:ℝ)^2 ≤ 2*(2:ℝ)^(2*K.size) := mul_le_mul_of_nonneg_left hk2 (by norm_num)
      _ = (2:ℝ)^(2*K.size+1) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  · have hnum : 16*(K:ℝ)^4≤(2:ℝ)^(4*K.size+8) := by
      rw [pow_add]
      norm_num
      nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) (4*K.size)]
    rw [show 16*(K:ℝ)^4*(1/(2:ℝ)^(s+4*K.size+8))=
      (16*(K:ℝ)^4)/(2:ℝ)^(s+4*K.size+8) by ring]
    rw [show s+4*K.size+8=s+(4*K.size+8) by omega]
    calc
      _ ≤ (2:ℝ)^(4*K.size+8)/(2:ℝ)^(s+(4*K.size+8)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = _ := by rw [pow_add (2:ℝ) s (4*K.size+8)]; field_simp

private theorem original_lower (d k : ℕ) (a : GaussianDyadicArray d) :
    1/(rhwDyadicCondition d a:ℝ)^2≤rhwHankelA d k (rhwDyadicCoefficients a) := by
  have hc := rhw_hankel_denominator_certificate d k (rhwDyadicCoefficients a)
  have hb := (rhw_dyadic_data_certificate d k a).2.1
  have hcp : 0<rhwHankelCondition d (rhwDyadicCoefficients a) := lt_of_lt_of_le zero_lt_one hc.1
  apply (one_div_le_one_div_of_le (by positivity : (0:ℝ)<(rhwHankelCondition d (rhwDyadicCoefficients a))^2) ?_).trans hc.2.2.2.2.1
  exact pow_le_pow_left₀ (by linarith only [hc.1]) hb 2

private theorem fixed_positive : ∀ (d k s : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let out := rhwFixedGuardedRun d k s a
  1/(2*(K:ℝ)^2)≤rhwFixedValue out (Sum.inl ⟨0,by omega⟩) ∧
  0<rhwFixedValue out (Sum.inl ⟨0,by omega⟩) ∧
  0<rhwDyadicWord out.words (Sum.inl ⟨0,by omega⟩) := by
  intro d k s a
  let K := rhwDyadicCondition d a
  let out := rhwFixedGuardedRun d k s a
  let i : RHWHankelIndex d k := Sum.inl ⟨0,by omega⟩
  have hK : 1≤K := (rhw_dyadic_data_certificate d k a).1
  have hp : (0:ℝ)<K := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have herr := ((rhw_fixed_run_certificate d k (rhwDyadicGuard d s a) a).2.2.2.2 i).1
  have hb := (guard_budgets K s hK).1
  have hlo := original_lower d k a
  change |rhwFixedValue out i-rhwHankelA d k (rhwDyadicCoefficients a)|≤1/(2:ℝ)^(s+4*K.size+8) at herr
  have he := (abs_le.mp herr).1
  have hhalf : 1/(K:ℝ)^2=2*(1/(2*(K:ℝ)^2)) := by field_simp
  have hl : 1/(2*(K:ℝ)^2)≤rhwFixedValue out i := by
    change 1/(K:ℝ)^2≤_ at hlo
    linarith only [he,hb,hlo,hhalf]
  have hpos : 0<rhwFixedValue out i := lt_of_lt_of_le (by positivity) hl
  refine ⟨hl,hpos,?_⟩
  have hi : (0:ℝ)<(rhwDyadicWord out.words i:ℝ) := by
    change 0<(rhwDyadicWord out.words i:ℝ)/((2^out.precision:ℕ):ℝ) at hpos
    exact (div_pos_iff_of_pos_right (by positivity)).mp hpos
  exact_mod_cast hi


private theorem fixed_word_angle_value {d k : ℕ} (r : RHWFixedResult d k) :
    rhwDyadicWordAngle (rhwFixedPhaseWords r)=Real.arctan
      (rhwFixedValue r (Sum.inr ⟨0,by omega⟩)/rhwFixedValue r (Sum.inl ⟨0,by omega⟩)) := by
  unfold rhwDyadicWordAngle rhwFixedPhaseWords rhwFixedValue
  simp only [rhw_dyadic_decode_apply]
  congr 1
  rw [div_div_div_comm,div_self (by positivity : ((2^r.precision:ℕ):ℝ)≠0),div_one]

private theorem fixed_angle : ∀ (d k s : ℕ) (a : GaussianDyadicArray d),
  let out := rhwFixedGuardedRun d k s a
  |rhwDyadicWordAngle (rhwFixedPhaseWords out)-rhwHankelAngle d k (rhwDyadicCoefficients a)|≤1/(2:ℝ)^s := by
  intro d k s a
  let K := rhwDyadicCondition d a
  let out := rhwFixedGuardedRun d k s a
  let c := rhwDyadicCoefficients a
  let A := rhwHankelA d k c
  let B := rhwHankelB d k c
  let a' := rhwFixedValue out (Sum.inl ⟨0,by omega⟩)
  let b' := rhwFixedValue out (Sum.inr ⟨0,by omega⟩)
  let e : ℝ := 1/(2:ℝ)^(rhwDyadicGuard d s a)
  have hK : 1≤K := (rhw_dyadic_data_certificate d k a).1
  have hKr : (1:ℝ)≤K := by exact_mod_cast hK
  have h := rhw_fixed_run_certificate d k (rhwDyadicGuard d s a) a
  have hA : |A-a'|≤e := by
    have hh := (h.2.2.2.2 (Sum.inl ⟨0,by omega⟩)).1
    change |a'-A|≤e at hh
    rwa [abs_sub_comm] at hh
  have hB : |B-b'|≤e := by
    have hh := (h.2.2.2.2 (Sum.inr ⟨0,by omega⟩)).1
    change |b'-B|≤e at hh
    rwa [abs_sub_comm] at hh
  obtain ⟨_hC,_hS,_hAsq,hAp,hAu,hA1,hB1⟩ := rhw_hankel_denominator_certificate d k c
  have hnum : 0<a' := (fixed_positive d k s a).2.1
  have he := rhw_hankel_scalar_angle A B a' b' (K:ℝ) e hKr (by positivity)
    hAp hnum hA1 hB1 (original_lower d k a) hA hB
  have hb : 16*(K:ℝ)^4*e≤1/(2:ℝ)^s := (guard_budgets K s hK).2
  dsimp only
  rw [fixed_word_angle_value]
  change |Real.arctan (b'/a')-Real.arctan (B/A)|≤_
  rw [abs_sub_comm]
  exact he.trans hb


/-- G633: the rounded solver's own positive first word and quotient angle. -/
theorem rhw_fixed_guarded_certificate : ∀ (d k s : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let out := rhwFixedGuardedRun d k s a
  1/(2*(K:ℝ)^2)≤rhwFixedValue out (Sum.inl ⟨0,by omega⟩) ∧
  0<(rhwFixedPhaseWords out).first ∧
  |rhwDyadicWordAngle (rhwFixedPhaseWords out)-rhwHankelAngle d k (rhwDyadicCoefficients a)|≤1/(2:ℝ)^s := by
  intro d k s a
  exact ⟨(fixed_positive d k s a).1,(fixed_positive d k s a).2.2,fixed_angle d k s a⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
