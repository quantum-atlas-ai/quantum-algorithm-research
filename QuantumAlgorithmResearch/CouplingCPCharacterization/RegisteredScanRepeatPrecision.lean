import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanReturned
set_option backward.isDefEq.respectTransparency false
/-! Precision budgets for the same actual repeated scan word. These scalar
bounds control implementation error; they assert no stationary-state mixing. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanRepeatPrecision

set_option autoImplicit false
open scoped BigOperators

/-- A rotation and coefficient budget giving total repeated half-trace error
at most `ε/2`. The same budget also supplies count-normalization smallness. -/
theorem repeat_budget (L H j b : ℕ) (η ε : ℝ)
    (hL : 0 < L) (hj : 1 ≤ j) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrot : 48*(j : ℝ)*(H : ℝ)/ε ≤ ((2^b : ℕ) : ℝ))
    (hη : η ≤ ε^2/(32*(L : ℝ)*(j : ℝ)^2)) :
    (j : ℝ)*(12*(H : ℝ)/((2^b : ℕ) : ℝ)+Real.sqrt (2*(L : ℝ)*η)) ≤ ε/2 ∧
      (L : ℝ)*η < 1 := by
  have hLR : 0 < (L : ℝ) := by exact_mod_cast hL
  have hjR : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hjpos : 0 < (j : ℝ) := by linarith
  have hd : 0 < ((2^b : ℕ) : ℝ) := by positivity
  have hden : 0 < 32*(L : ℝ)*(j : ℝ)^2 := by positivity
  have hηmul : η*(32*(L : ℝ)*(j : ℝ)^2) ≤ ε^2 :=
    (le_div_iff₀ hden).mp hη
  have hrotmul : 48*(j : ℝ)*(H : ℝ) ≤ ((2^b : ℕ) : ℝ)*ε :=
    (div_le_iff₀ hε).mp hrot
  have hrr : (j : ℝ)*(12*(H : ℝ)/((2^b : ℕ) : ℝ)) ≤ ε/4 := by
    have hh : 12*(j : ℝ)*(H : ℝ)/((2^b : ℕ) : ℝ) ≤ ε/4 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith only [hrotmul]
    convert hh using 1 <;> ring
  have hsquare : 2*(L : ℝ)*η ≤ (ε/(4*(j : ℝ)))^2 := by
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < 4*(j : ℝ)))).mpr
    nlinarith only [hηmul]
  have hsqrt : Real.sqrt (2*(L : ℝ)*η) ≤ ε/(4*(j : ℝ)) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsquare⟩
  have hcoef : (j : ℝ)*Real.sqrt (2*(L : ℝ)*η) ≤ ε/4 := by
    have hh := mul_le_mul_of_nonneg_left hsqrt hjpos.le
    have he : (j : ℝ)*(ε/(4*(j : ℝ))) = ε/4 := by
      field_simp [ne_of_gt hjpos]
    rwa [he] at hh
  have hεsq : ε^2 ≤ 1 := by nlinarith
  have hj2 : 1 ≤ (j : ℝ)^2 := by nlinarith
  have hsmall : (L : ℝ)*η < 1 := by
    by_cases hn : (L : ℝ)*η < 0
    · linarith
    · have hn' : 0 ≤ (L : ℝ)*η := le_of_not_gt hn
      have hm := mul_le_mul_of_nonneg_left hj2
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hn')
      nlinarith only [hm, hηmul, hεsq]
  exact ⟨by nlinarith only [hrr, hcoef], hsmall⟩

/-- Allocate the three primitive terms and rounding separately. -/
theorem primitive_eta_le_four_alpha (α C ep er rounding : ℝ)
    (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hpe : ep ≤ α/(C+1)) (hre : er ≤ α) (hr : rounding ≤ α) :
    C*ep+er+ep*er+rounding ≤ 4*α := by
  have hden : 0 < C+1 := by linarith
  have hepmul : ep*(C+1) ≤ α := (le_div_iff₀ hden).mp hpe
  have hepα : ep ≤ α := by nlinarith [mul_nonneg hC hep]
  have hep1 : ep ≤ 1 := hepα.trans hα1
  have hcross : ep*er ≤ α :=
    (mul_le_mul_of_nonneg_right hep1 her).trans (by simpa using hre)
  nlinarith

/-- A concrete allocation achieving the coefficient part of `repeat_budget`.
The widths and actual primitive programs must still realize these bounds. -/
theorem primitive_eta_budget (L j k : ℕ) (ε C ep er : ℝ)
    (hL : 0 < L) (hj : 1 ≤ j) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hC : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hpe : ep ≤ (ε^2/(128*(L : ℝ)*(j : ℝ)^2))/(C+1))
    (hre : er ≤ ε^2/(128*(L : ℝ)*(j : ℝ)^2))
    (hr : 1/((2^k : ℕ) : ℝ) ≤ ε^2/(128*(L : ℝ)*(j : ℝ)^2)) :
    C*ep+er+ep*er+1/((2^k : ℕ) : ℝ) ≤ ε^2/(32*(L : ℝ)*(j : ℝ)^2) := by
  have hLR : 1 ≤ (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hL)
  have hjR : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hLR0 : 0 < (L : ℝ) := by linarith
  have hjpos : 0 < (j : ℝ) := by linarith
  have hj2 : 1 ≤ (j : ℝ)^2 := by nlinarith
  have hden : 0 < 128*(L : ℝ)*(j : ℝ)^2 := by positivity
  have hprod : 1 ≤ (L : ℝ)*(j : ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hj2 (by linarith : 0 ≤ (L : ℝ))]
  have hα1 : ε^2/(128*(L : ℝ)*(j : ℝ)^2) ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hh := primitive_eta_le_four_alpha _ C ep er (1/((2^k : ℕ) : ℝ))
    hα1 hC hep her hpe hre hr
  have he : 4*(ε^2/(128*(L : ℝ)*(j : ℝ)^2)) =
      ε^2/(32*(L : ℝ)*(j : ℝ)^2) := by
    field_simp [ne_of_gt hLR0, ne_of_gt hjpos]
    ring
  rwa [he] at hh

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanRepeatPrecision
