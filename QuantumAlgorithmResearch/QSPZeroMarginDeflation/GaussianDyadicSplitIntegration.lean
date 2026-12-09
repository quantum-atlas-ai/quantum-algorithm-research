import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitResources
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimized
set_option backward.isDefEq.respectTransparency false
/-! Narrow integration of the B-side optimized producer and A-side complete
split numerical-data audit. Neither producer nor its frozen contracts changes. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G204: all exposed split-exp data of the actual new third FFT have a
parameter-polynomial word bound, with no caller-supplied intermediate bound. -/
theorem gaussian_optimized_full_split_work (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
      (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
      (gaussianShortShiftReencode input P.first)
    ∀ j : Fin (2 ^ k),
      GaussianSplitAllWorkBounded P.half third.values[j.val] (s + 2) P.last
        (65536 * (128 * (k + s + v + 16)) ^ 3) := by
  let P := gaussianOptimizedPrecisions k s v
  let T := k + s + v + 16
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode input P.first)
  dsimp only
  intro j
  let x := third.values[j.val]
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * T ∧ P.log ≤ 32 * T ∧ P.half ≤ 32 * T ∧ P.last ≤ 32 * T at henv
  have hy := (gaussian_optimized_half_bits d k s v input hfit hP j).2
  change x.2.natAbs.size ≤ P.half + k + (s + 2).size + 2 at hy
  have hsize : (s + 2).size ≤ s + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hS : gaussianSplitSize P.half (s + 2) P.last x ≤ 128 * T := by
    change P.half + P.last + (s + 2) + x.2.natAbs.size + 80 ≤ 128 * T
    dsimp only [T] at henv ⊢
    omega
  have hx : |(gaussianScalarDecode P.half x).re| ≤ ((s + 2 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      gaussian_optimized_half_real_bound d k s v input hfit hP j
  exact gaussian_split_all_work_mono P.half (s + 2) P.last _ _ x
    (gaussian_split_all_work_bits P.half (s + 2) P.last x hx)
    (Nat.mul_le_mul_left 65536 (Nat.pow_le_pow_left hS 3))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
