import QuantumAlgorithmResearch.LCHSCommutatorScaling.Frequency
set_option backward.isDefEq.respectTransparency false
/-! # A computable radius within a constant factor of the physical radius

Subtracting the certified dyadic error from the actual upper frequency gives
a positive rational lower endpoint. The precision allocation makes this
endpoint close enough for amplification to retain the physical radius scale.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G26: the actual rational lower frequency gives a radius between `D` and `2D`. -/
theorem rational_tight_radius_bounds (a ω t ε : ℚ)
    (ha : 0 < a) (haω : a < ω) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let L1 := rationalTightFrequencyLower a ω t ε
    let R1 := rationalTightFamilyRadius a ω t ε
    let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
    let D := 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν
    0 < L1 ∧ (L1 : ℝ) ≤ ν ∧ ν ≤ 2 * (L1 : ℝ) ∧
      D ≤ (R1 : ℝ) ∧ (R1 : ℝ) ≤ 2 * D := by
  let L := rationalFrequencyLower a ω
  let R := rationalFamilyRadius a ω
  let F := rationalFrequencySensitivity a ω t
  let N := ω + a
  let k := rationalCoefficientFrequencyBits a ω t ε
  let u := rationalCoefficientFrequency a ω t ε
  let E := ω / (2 : ℚ) ^ k
  let L1 := rationalTightFrequencyLower a ω t ε
  let R1 := rationalTightFamilyRadius a ω t ε
  let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
  let D := 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν
  change 0 < L1 ∧ (L1 : ℝ) ≤ ν ∧ ν ≤ 2 * (L1 : ℝ) ∧
    D ≤ (R1 : ℝ) ∧ (R1 : ℝ) ≤ 2 * D
  obtain ⟨_, _, hL, hν, _, hLν, hupper, _⟩ :=
    rational_frequency_actual_bounds_and_precision a ω ha haω
  have hω : 0 < ω := ha.trans haω
  have hN : 0 < N := add_pos hω ha
  have hLω : L ≤ ω := by
    change (ω ^ 2 - a ^ 2) / ω ≤ ω
    apply (div_le_iff₀ hω).mpr
    nlinarith [sq_nonneg a]
  have hLN : L ≤ N := by dsimp [N]; linarith
  have hRexpr : R = 1 + N / L := by
    simp only [R, rationalFamilyRadius, abs_of_pos hω, abs_of_pos ha]
    rfl
  have hFexpr : F = |t| + N * (|t| / L + 1 / L ^ 2) := by
    simp only [F, rationalFrequencySensitivity, abs_of_pos hω, abs_of_pos ha]
    rfl
  have hR1 : 1 ≤ R := by
    rw [hRexpr]
    have hh : 0 ≤ N / L := by positivity
    linarith
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) hR1
  have hFinv : 1 / L ≤ F := by
    calc
      1 / L = L * (1 / L ^ 2) := by field_simp
      _ ≤ N * (1 / L ^ 2) := mul_le_mul_of_nonneg_right hLN (by positivity)
      _ ≤ F := by
        rw [hFexpr]
        have hh : 0 ≤ N * (|t| / L) := by positivity
        nlinarith [abs_nonneg t]
  have hF : 0 < F := (one_div_pos.mpr hL).trans_le hFinv
  have hFL : 1 ≤ F * L := (div_le_iff₀ hL).mp hFinv
  have hRFL : 1 ≤ R * F * L := by
    have hh := mul_le_mul_of_nonneg_right hR1 (mul_nonneg hF.le hL.le)
    nlinarith
  have hscale : 16 * ω * R * F / ε ≤ (2 : ℚ) ^ k :=
    rational_precision_bits_bound _
  have hbudget : E ≤ ε / (16 * R * F) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := (div_le_iff₀ hε).mp hscale
    nlinarith
  have hsmall : E ≤ L / 16 := by
    apply hbudget.trans
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith
  have hLu : L ≤ u := by
    have hh : (L : ℝ) ≤ (u : ℝ) := hLν.trans (hupper k).1
    exact_mod_cast hh
  have hL1 : 0 < L1 := by
    change 0 < u - E
    linarith
  have hL1R : 0 < (L1 : ℝ) := by exact_mod_cast hL1
  have hL1cast : (L1 : ℝ) = (u : ℝ) - (E : ℝ) := by
    simp only [L1, rationalTightFrequencyLower, Rat.cast_sub]
    rfl
  have hsmallR : (E : ℝ) ≤ (L : ℝ) / 16 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hsmall
    push_cast at hh
    exact hh
  have herror : |(u : ℝ) - ν| ≤ (E : ℝ) := by
    have hh := (hupper k).2.2
    simpa only [u, rationalCoefficientFrequency, ν, E, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat] using hh
  have huν : ν ≤ (u : ℝ) := (hupper k).1
  have hL1ν : (L1 : ℝ) ≤ ν := by
    rw [hL1cast]
    have hh := (le_abs_self ((u : ℝ) - ν)).trans herror
    linarith
  have hνL1 : ν ≤ 2 * (L1 : ℝ) := by
    rw [hL1cast]
    linarith
  have hωR : 0 < (ω : ℝ) := by exact_mod_cast hω
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hNR : 0 ≤ (N : ℝ) := by exact_mod_cast hN.le
  have hDexpr : D = 1 + (N : ℝ) / ν := by
    simp only [D, N, Rat.cast_add, abs_of_pos hωR, abs_of_pos haR]
  have hR1expr : (R1 : ℝ) = 1 + (N : ℝ) / (L1 : ℝ) := by
    simp only [R1, rationalTightFamilyRadius, N, Rat.cast_add, Rat.cast_one, Rat.cast_div]
    rfl
  refine ⟨hL1, hL1ν, hνL1, ?_, ?_⟩
  · rw [hDexpr, hR1expr]
    exact add_le_add_right (div_le_div_of_nonneg_left hNR hL1R hL1ν) 1
  · have hratio : (N : ℝ) / (L1 : ℝ) ≤ (2 * (N : ℝ)) / ν := by
      apply (div_le_div_iff₀ hL1R hν).mpr
      have hh := mul_le_mul_of_nonneg_left hνL1 hNR
      nlinarith
    have he : (2 * (N : ℝ)) / ν = 2 * ((N : ℝ) / ν) := by ring
    rw [he] at hratio
    rw [hDexpr, hR1expr]
    linarith

end QuantumAlgorithmResearch.LCHSCommutatorScaling
