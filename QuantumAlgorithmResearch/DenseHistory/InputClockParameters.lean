import QuantumAlgorithmResearch.DenseHistory.FiniteInputClock
import Mathlib.Analysis.Complex.ExponentialBounds
set_option backward.isDefEq.respectTransparency false
/-! Computable input tolerances, dyadic precision and a capped locality radius.
The scalar core is independent of the common Hamiltonian norm bound, so the
precision and radius choices precede the final normalization and clock bits. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

def coreWindow (T ε Δ : ℚ) : ℚ := (4*(clockParameters T ε Δ 0).m:ℚ)/Δ
def coreScale (T ε Δ : ℚ) : ℚ :=
  rationalNormalizer (clockParameters T ε Δ 0).m (clockParameters T ε Δ 0).d

def hamiltonianTolerance (T ε Δ : ℚ) : ℚ :=
  ε/(128*coreScale T ε Δ*coreWindow T ε Δ*(T+coreWindow T ε Δ))

def readoutTolerance (T ε Δ : ℚ) : ℚ :=
  ε/(64*coreScale T ε Δ*(T+2*coreWindow T ε Δ))

def coefficientBits (count : ℕ) (η : ℚ) : ℕ := dyadicBits ((count:ℚ)/η)

def dyadicRound (bits : ℕ) (x : ℚ) : ℚ :=
  (⌊(2:ℚ)^bits*x⌋:ℤ)/(2:ℚ)^bits

def radiusExponent (T ε Δ Jmax : ℚ) : ℕ := ⌈8*Jmax*(T+coreWindow T ε Δ)⌉₊
def radiusBits (T ε Δ Jmax : ℚ) : ℕ :=
  dyadicBits (32*Jmax*(T+coreWindow T ε Δ)*(T+2*coreWindow T ε Δ)/ε)

def localityRadius (n : ℕ) (T ε Δ Jmax : ℚ) : ℕ :=
  min n (max 2 (1+2*radiusExponent T ε Δ Jmax+radiusBits T ε Δ Jmax))

/-- Changing the valid common norm bound changes only the dyadic clock size. -/
theorem clockParameters_core_independent (T ε Δ α β : ℚ) :
    (clockParameters T ε Δ α).m = (clockParameters T ε Δ β).m ∧
      (clockParameters T ε Δ α).d = (clockParameters T ε Δ β).d := ⟨rfl,rfl⟩

theorem coreWindow_pos (T ε Δ : ℚ) (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ) :
    0 < coreWindow T ε Δ := by
  have hm := (clockParameters_spec T ε Δ 0 hT hε hΔ).1
  unfold coreWindow
  have hp : (0:ℚ) < (clockParameters T ε Δ 0).m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  positivity

theorem coreScale_pos (T ε Δ : ℚ) (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ) :
    0 < coreScale T ε Δ := by
  have hs := clockParameters_spec T ε Δ 0 hT hε hΔ
  apply (Rat.cast_pos (K := ℝ)).mp
  exact (sincNormalizer_pos _ hs.1).trans_le (rationalNormalizer_ge _ _ hs.1 hs.2.1)

theorem inputTolerances_pos (T ε Δ : ℚ) (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ) :
    0 < hamiltonianTolerance T ε Δ ∧ 0 < readoutTolerance T ε Δ := by
  have hS := coreWindow_pos T ε Δ hT hε hΔ
  have hg := coreScale_pos T ε Δ hT hε hΔ
  unfold hamiltonianTolerance readoutTolerance
  constructor <;> positivity

/-- For a norm-one observable, the three input errors together cost ε/16. -/
theorem inputTolerances_budget (T ε Δ : ℚ) (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ) :
    let S := coreWindow T ε Δ
    let g := coreScale T ε Δ
    4*g*S*(T+S)*hamiltonianTolerance T ε Δ+
      g*(T+2*S)*readoutTolerance T ε Δ+g*(T+2*S)*readoutTolerance T ε Δ = ε/16 := by
  have hS := coreWindow_pos T ε Δ hT hε hΔ
  have hg := coreScale_pos T ε Δ hT hε hΔ
  have hL : 0 < T+coreWindow T ε Δ := by positivity
  have hW : 0 < T+2*coreWindow T ε Δ := by positivity
  dsimp [hamiltonianTolerance, readoutTolerance]
  field_simp
  ring

theorem coefficientBits_budget (count : ℕ) (η : ℚ) (hη : 0 < η) :
    (count:ℚ)/(2:ℚ)^(coefficientBits count η) ≤ η := by
  have h := dyadicBits_bound ((count:ℚ)/η)
  apply (div_le_iff₀ (by positivity : (0:ℚ) < 2^(coefficientBits count η))).mpr
  simpa only [coefficientBits, mul_comm] using (div_le_iff₀ hη).mp h

/-- Actual rational floor rounding, including negative coefficients. -/
theorem dyadicRound_error (bits : ℕ) (x : ℚ) : |x-dyadicRound bits x| ≤ 1/(2:ℚ)^bits := by
  have hp : (0:ℚ) < (2:ℚ)^bits := by positivity
  have hlo := Int.floor_le ((2:ℚ)^bits*x)
  have hhi := Int.lt_floor_add_one ((2:ℚ)^bits*x)
  have he : x-dyadicRound bits x = ((2:ℚ)^bits*x-(⌊(2:ℚ)^bits*x⌋:ℤ))/(2:ℚ)^bits := by
    unfold dyadicRound
    field_simp
  rw [he, abs_div, abs_of_pos hp, abs_of_nonneg (sub_nonneg.mpr hlo)]
  apply div_le_div_of_nonneg_right _ hp.le
  linarith

noncomputable section

/-- The cap always retains a valid prefix, including empty and one-site registers. -/
theorem localityRadius_le (n : ℕ) (T ε Δ Jmax : ℚ) : localityRadius n T ε Δ Jmax ≤ n :=
  min_le_left _ _

/-- In the non-full branch the general chain locality theorem is applicable. -/
theorem localityRadius_proper (n : ℕ) (T ε Δ Jmax : ℚ)
    (h : localityRadius n T ε Δ Jmax < n) :
    2 ≤ localityRadius n T ε Δ Jmax ∧
      1+2*radiusExponent T ε Δ Jmax+radiusBits T ε Δ Jmax ≤ localityRadius n T ε Δ Jmax := by
  unfold localityRadius at h ⊢
  have hc : max 2 (1+2*radiusExponent T ε Δ Jmax+radiusBits T ε Δ Jmax) < n := by omega
  rw [min_eq_right hc.le]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

private theorem exp_le_radius_power (T ε Δ Jmax : ℚ) :
    Real.exp (8*(Jmax:ℝ)*((T:ℝ)+(coreWindow T ε Δ:ℝ))) ≤
      (2:ℝ)^(2*radiusExponent T ε Δ Jmax) := by
  let a := radiusExponent T ε Δ Jmax
  have h : 8*(Jmax:ℝ)*((T:ℝ)+(coreWindow T ε Δ:ℝ)) ≤ (a:ℝ) := by
    exact_mod_cast Nat.le_ceil (8*Jmax*(T+coreWindow T ε Δ))
  calc
    _ ≤ Real.exp (a:ℝ) := Real.exp_le_exp.mpr h
    _ = (Real.exp 1)^a := by rw [← Real.exp_nat_mul]; simp
    _ ≤ (4:ℝ)^a := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans (by norm_num)) _
    _ = _ := by rw [pow_mul]; norm_num; rfl

/-- The proper-cut contribution meets ε/16 without dividing by the coupling bound. -/
theorem localityRadius_budget (n : ℕ) (T ε Δ Jmax : ℚ)
    (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ) (hJ : 0 ≤ Jmax)
    (hn : localityRadius n T ε Δ Jmax < n) :
    let R := localityRadius n T ε Δ Jmax
    let S : ℝ := coreWindow T ε Δ
    ((T:ℝ)+2*S)*(2*(Jmax:ℝ)*((T:ℝ)+S)*Real.exp (8*(Jmax:ℝ)*((T:ℝ)+S))/(2:ℝ)^(R-1)) ≤
      (ε:ℝ)/16 := by
  let R := localityRadius n T ε Δ Jmax
  let S : ℝ := coreWindow T ε Δ
  let a := radiusExponent T ε Δ Jmax
  let b := radiusBits T ε Δ Jmax
  have hR := localityRadius_proper n T ε Δ Jmax hn
  have hS : 0 ≤ S := (Rat.cast_nonneg (K := ℝ)).mpr (coreWindow_pos T ε Δ hT hε hΔ).le
  have hT' : (0:ℝ) ≤ T := by exact_mod_cast hT
  have hJ' : (0:ℝ) ≤ Jmax := by exact_mod_cast hJ
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hb : 32*(Jmax:ℝ)*((T:ℝ)+S)*((T:ℝ)+2*S)/(ε:ℝ) ≤ (2:ℝ)^b := by
    have h := (Rat.cast_le (K := ℝ)).mpr
      (dyadicBits_bound (32*Jmax*(T+coreWindow T ε Δ)*(T+2*coreWindow T ε Δ)/ε))
    push_cast at h
    exact h
  have hp : (2:ℝ)^(2*a)*(2:ℝ)^b ≤ (2:ℝ)^(R-1) := by
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    change 2*radiusExponent T ε Δ Jmax+radiusBits T ε Δ Jmax ≤ localityRadius n T ε Δ Jmax-1
    omega
  have he := exp_le_radius_power T ε Δ Jmax
  change _ ≤ (2:ℝ)^(2*a) at he
  dsimp only
  change ((T:ℝ)+2*S)*(2*(Jmax:ℝ)*((T:ℝ)+S)*Real.exp (8*(Jmax:ℝ)*((T:ℝ)+S))/(2:ℝ)^(R-1)) ≤ _
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 16)).mpr
  have hb' := (div_le_iff₀ hε').mp hb
  have hp' := mul_le_mul_of_nonneg_left hp hε'.le
  have hprod := mul_le_mul_of_nonneg_left hb' (show 0 ≤ (2:ℝ)^(2*a) by positivity)
  have hnum := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 32*(Jmax:ℝ)*((T:ℝ)+S)*((T:ℝ)+2*S) by positivity)
  calc
    _ = (32*(Jmax:ℝ)*((T:ℝ)+S)*((T:ℝ)+2*S)*
        Real.exp (8*(Jmax:ℝ)*((T:ℝ)+S)))/(2:ℝ)^(R-1) := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(R-1))).mpr
      nlinarith

end
end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
