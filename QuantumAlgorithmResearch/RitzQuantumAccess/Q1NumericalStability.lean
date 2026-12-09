import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyGuard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-!
# Actual nonzero-frequency denominator and ratio stability

The public theorem consumes the integer-label frequency gap. Positivity of the
approximate denominator is derived from the two scalar errors, rather than
supplied as a promise. It does not assert a rounded arithmetic implementation.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess

private theorem positive_ratio_error
    (T Y x u η τ : ℝ) (hτ : 0 < τ) (hgap : τ ≤ T) (hY : 0 < Y)
    (hu : 0 ≤ u) (huY : u ≤ Y) (hη : 0 ≤ η)
    (hxu : |x-u| ≤ η) (hTY : |Y-T| ≤ 2*η) :
    |x/T-u/Y| ≤ 3*η/τ := by
  have hT : 0 < T := hτ.trans_le hgap
  have hratio : 0 ≤ u/Y := div_nonneg hu hY.le
  have hratio1 : u/Y ≤ 1 := (div_le_one hY).mpr huY
  have hid : x/T-u/Y = (x-u)/T+(u/Y)*((Y-T)/T) := by
    field_simp [hT.ne',hY.ne']
    ring
  have hfirst : |(x-u)/T| ≤ η/T := by
    rw [abs_div, abs_of_pos hT]
    exact div_le_div_of_nonneg_right hxu hT.le
  have hsecond : |(u/Y)*((Y-T)/T)| ≤ 2*η/T := by
    rw [abs_mul, abs_of_nonneg hratio, abs_div, abs_of_pos hT]
    calc
      _ ≤ 1*(2*η/T) := mul_le_mul hratio1
        (div_le_div_of_nonneg_right hTY hT.le)
        (div_nonneg (abs_nonneg _) hT.le) (by norm_num)
      _ = _ := one_mul _
  calc
    |x/T-u/Y| = |(x-u)/T+(u/Y)*((Y-T)/T)| := congrArg abs hid
    _ ≤ |(x-u)/T|+|(u/Y)*((Y-T)/T)| := abs_add_le _ _
    _ ≤ η/T+2*η/T := add_le_add hfirst hsecond
    _ = 3*η/T := by ring
    _ ≤ 3*η/τ := div_le_div_of_nonneg_left (by positivity) hτ hgap

/-- Every actual nonzero coarse label supplies its own denominator guard and
both ratio-error bounds. This includes all positive grid sizes. -/
theorem q1_frequency_coarse_ratio_stability
    (N : ℕ) [NeZero N] (k l : Fin N) (hne : (k,l) ≠ (0,0))
    (u v η : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hη : 0 ≤ η)
    (hsmall : η ≤ 1 / (N : ℝ)^2)
    (huerr : |u - 3*(1-(q1AliasCos N k)^2)/(1+2*(q1AliasCos N k)^2)| ≤ η)
    (hverr : |v - 3*(1-(q1AliasCos N l)^2)/(1+2*(q1AliasCos N l)^2)| ≤ η) :
    let t₁ := 3*(1-(q1AliasCos N k)^2)/(1+2*(q1AliasCos N k)^2)
    let t₂ := 3*(1-(q1AliasCos N l)^2)/(1+2*(q1AliasCos N l)^2)
    let T := t₁+t₂
    2/(N : ℝ)^2 ≤ u+v ∧
      |t₁/T-u/(u+v)| ≤ (3/4 : ℝ)*(N : ℝ)^2*η ∧
      |t₂/T-v/(u+v)| ≤ (3/4 : ℝ)*(N : ℝ)^2*η := by
  dsimp only
  let t₁ : ℝ := 3*(1-(q1AliasCos N k)^2)/(1+2*(q1AliasCos N k)^2)
  let t₂ : ℝ := 3*(1-(q1AliasCos N l)^2)/(1+2*(q1AliasCos N l)^2)
  let T := t₁+t₂
  let τ : ℝ := 4/(N : ℝ)^2
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hNsq : 0 < (N : ℝ)^2 := sq_pos_of_ne_zero hN
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hscale : 16*(1/((2*N : ℕ) : ℝ))^2 = τ := by
    dsimp [τ]
    push_cast
    field_simp [hN]
    ring
  have hgap : τ ≤ T := by
    have hg := q1_frequency_coarse_gap N k l hne
    rw [hscale] at hg
    simpa only [q1SymbolCoarseValue, T, t₁, t₂] using hg
  have hue : |u-t₁| ≤ η := huerr
  have hve : |v-t₂| ≤ η := hverr
  have hTY : |(u+v)-T| ≤ 2*η := by
    calc
      _ = |(u-t₁)+(v-t₂)| := by congr 1; dsimp [T]; ring
      _ ≤ |u-t₁|+|v-t₂| := abs_add_le _ _
      _ ≤ η+η := add_le_add hue hve
      _ = _ := by ring
  have hYlower : 2/(N : ℝ)^2 ≤ u+v := by
    have he := (abs_le.mp hTY).1
    have hτeq : τ = 4*(1/(N : ℝ)^2) := by dsimp [τ]; ring
    rw [hτeq] at hgap
    have htwo : 2/(N : ℝ)^2 = 2*(1/(N : ℝ)^2) := by ring
    rw [htwo]
    linarith
  have hY : 0 < u+v := (div_pos (by norm_num : (0:ℝ)<2) hNsq).trans_le hYlower
  have hbound : 3*η/τ = (3/4 : ℝ)*(N : ℝ)^2*η := by
    dsimp [τ]
    field_simp [hN]
  have hfirst := positive_ratio_error T (u+v) t₁ u η τ hτ hgap hY hu
    (by linarith) hη (by simpa only [abs_sub_comm] using hue) hTY
  have hsecond := positive_ratio_error T (u+v) t₂ v η τ hτ hgap hY hv
    (by linarith) hη (by simpa only [abs_sub_comm] using hve) hTY
  rw [hbound] at hfirst hsecond
  exact ⟨hYlower,hfirst,hsecond⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
