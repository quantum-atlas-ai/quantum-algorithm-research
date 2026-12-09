import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteAtanModel
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalPiApproximation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G623: exact integer accumulation equals the existing rational series. -/
theorem rhw_finite_atan_series_certificate (a : ℤ) (D n : ℕ) (hD : 0<D) :
    let r := rhwAtanSeries a D n
    0<r.denominator ∧ (r.numerator:ℚ)/r.denominator=atanRatSeries ((a:ℚ)/D) n := by
  induction n with
  | zero => simp [rhwAtanSeries,atanRatSeries]
  | succ n ih =>
    let r := rhwAtanSeries a D n
    have hr : 0<r.denominator := ih.1
    have hDq : (D:ℚ)≠0 := by positivity
    have hrq : (r.denominator:ℚ)≠0 := by positivity
    have ho : (2*(n:ℚ)+1)≠0 := by positivity
    refine ⟨?_,?_⟩
    · change 0<r.denominator*(D^(2*n+1)*(2*n+1))
      positivity
    · change (((r.numerator:ℤ)*(D^(2*n+1)*(2*n+1):ℕ)+
          (-1:ℤ)^n*a^(2*n+1)*(r.denominator:ℤ):ℤ):ℚ)/
          (r.denominator*(D^(2*n+1)*(2*n+1)):ℕ)=_
      rw [atanRatSeries,←ih.2]
      change _=(r.numerator:ℚ)/r.denominator+_
      push_cast
      rw [div_pow]
      field_simp

theorem rhw_finite_atan_series_error (a : ℤ) (D n : ℕ) (hD : 0<D)
    (hx : |(a:ℝ)/D|≤1/2) :
    let r := rhwAtanSeries a D n
    |(r.numerator:ℝ)/r.denominator-Real.arctan ((a:ℝ)/D)|≤1/(2:ℝ)^(2*n+1) := by
  have he := (rhw_finite_atan_series_certificate a D n hD).2
  have heR : ((rhwAtanSeries a D n).numerator:ℝ)/(rhwAtanSeries a D n).denominator=
      (atanRatSeries ((a:ℚ)/D) n:ℝ) := by exact_mod_cast he
  dsimp only
  rw [heR]
  have hxq : |(((a:ℚ)/D:ℚ):ℝ)|≤1/2 := by simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using hx
  have h := rational_arctan_series_explicit_remainder ((a:ℚ)/D) n hxq
  simp only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] at h
  apply h.trans
  calc
    _ ≤ |(a:ℝ)/D|^(2*n+1) := div_le_self (by positivity) (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
    _ ≤ (1/2:ℝ)^(2*n+1) := pow_le_pow_left₀ (abs_nonneg _) hx _
    _ = _ := by rw [div_pow,one_pow]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
