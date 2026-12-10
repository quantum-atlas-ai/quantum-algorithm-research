import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Work parameters are computed from rational input data. The scaling uses
the bit length of the numerator, while the precision budget accounts for every
rounded squaring step. These are arithmetic identities, not bit-time bounds. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

def phaseScale (θ : ℚ) : ℕ := θ.num.natAbs.size + 1

def phasePrecision (θ : ℚ) (r : ℕ) : ℕ := 2 * (phaseScale θ + 1) + r

theorem phase_scale_valid (θ : ℚ) : |θ| ≤ (2 : ℚ)^(phaseScale θ) / 2 := by
  have hden : (1 : ℚ) ≤ θ.den := by
    exact_mod_cast θ.den_pos
  have hnum : |(θ.num : ℚ)| = (θ.num.natAbs : ℚ) := by
    simp
  have hvalue : θ = (θ.num : ℚ) / (θ.den : ℚ) := by
    exact (Rat.num_div_den θ).symm
  have habs : |θ| ≤ (θ.num.natAbs : ℚ) := by
    conv_lhs => rw [hvalue, abs_div]
    rw [hnum, abs_of_nonneg (Nat.cast_nonneg θ.den)]
    exact div_le_self (by positivity) hden
  have hbits : (θ.num.natAbs : ℚ) < (2 : ℚ)^θ.num.natAbs.size := by
    exact_mod_cast Nat.lt_size_self θ.num.natAbs
  have hscale : (2 : ℚ)^(phaseScale θ) / 2 = (2 : ℚ)^θ.num.natAbs.size := by
    simp [phaseScale, pow_succ]
  rw [hscale]
  exact habs.trans hbits.le

theorem phase_precision_positive (θ : ℚ) (r : ℕ) : 0 < phasePrecision θ r := by
  simp only [phasePrecision]
  omega

theorem phase_precision_budget (θ : ℚ) (r : ℕ) :
    (4 : ℚ)^(phaseScale θ+1) / (2 : ℚ)^(phasePrecision θ r) = 1/(2 : ℚ)^r := by
  have hfour : (4 : ℚ)^(phaseScale θ+1) = (2 : ℚ)^(2*(phaseScale θ+1)) := by
    rw [pow_mul]
    norm_num
  rw [hfour, phasePrecision, pow_add]
  field_simp

def coefficientPhaseBits (Δ τ : ℚ) : ℕ := phaseScale (1/(Δ*τ))

def coefficientOutputBits (τ : ℚ) : ℕ := phaseScale (2/τ)

/-- Concrete input-derived precisions satisfy the table's frequency-gap
budget. The conservative choices leave half the requested tolerance unused. -/
theorem coefficient_precision_valid (Δ τ : ℚ) (hΔ : 0 < Δ) (hτ : 0 < τ) :
    1/(2:ℚ)^(coefficientOutputBits τ) +
      (1/(2:ℚ)^(coefficientPhaseBits Δ τ))/(2*Δ) ≤ τ := by
  have hq := phase_scale_valid (2/τ)
  have hr := phase_scale_valid (1/(Δ*τ))
  rw [abs_of_pos (by positivity)] at hq hr
  change 2/τ ≤ (2:ℚ)^(coefficientOutputBits τ)/2 at hq
  change 1/(Δ*τ) ≤ (2:ℚ)^(coefficientPhaseBits Δ τ)/2 at hr
  have hqmul := (div_le_iff₀ hτ).mp hq
  have hrmul := (div_le_iff₀ (mul_pos hΔ hτ)).mp hr
  have hqbound : 1/(2:ℚ)^(coefficientOutputBits τ) ≤ τ/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hrbound : (1/(2:ℚ)^(coefficientPhaseBits Δ τ))/(2*Δ) ≤ τ/4 := by
    rw [div_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  linarith

end QuantumAlgorithmResearch.DenseHistory
