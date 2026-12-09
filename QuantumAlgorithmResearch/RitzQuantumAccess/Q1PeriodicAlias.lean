import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicStencil
import Qatlib.Concepts.QuditTeleport.TeleportCore.Transform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-!
# Actual periodic Q1 interpolation at every Fourier frequency

The proof starts with the original nodal interpolator: even rows copy a coarse
node, and odd rows average its two periodic neighbors. Natural powers of the
positive primitive root identify the two fine aliases, including the wrapped
last interval. The final square-root identity converts the unnormalized waves
to the library's normalized `QFTMatrix`; no Fourier interpolation identity is
assumed. The natural frequency representative permits a negative cosine.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

private theorem q1_qft_natural_power (N : ℕ) (i k : Fin N) :
    QFTMatrix N i k = (Real.sqrt (N : ℝ) : ℂ)⁻¹ *
      (primRoot N ^ k.val) ^ i.val := by
  rw [qftMatrix_apply,
    show (i.val : ℤ) * (k.val : ℤ) = ((k.val * i.val : ℕ) : ℤ) by
      push_cast; ring,
    zpow_natCast, pow_mul]

private theorem q1_root_double_square (N : ℕ) [NeZero N] :
    primRoot (2 * N) ^ 2 = primRoot N := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  unfold primRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hN]

private theorem q1_root_double_half (N : ℕ) [NeZero N] :
    primRoot (2 * N) ^ N = -1 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  unfold primRoot
  rw [← Complex.exp_nat_mul]
  have hangle : (N : ℂ) * (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℝ)) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp [hN]
  rw [hangle, Complex.exp_pi_mul_I]

private theorem q1_alias_phase_exp (N : ℕ) [NeZero N] (k : Fin N) :
    primRoot (2 * N) ^ k.val =
      Complex.exp (((Real.pi * (k.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  unfold primRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hN]

private theorem q1_alias_phase_midpoint (N : ℕ) [NeZero N] (k : Fin N) :
    1 + (primRoot (2 * N) ^ k.val) ^ 2 =
      2 * (q1AliasCos N k : ℂ) * (primRoot (2 * N) ^ k.val) := by
  let z : ℂ := primRoot (2 * N) ^ k.val
  have hre : z.re = q1AliasCos N k := by
    dsimp [z]
    rw [q1_alias_phase_exp, Complex.exp_ofReal_mul_I_re]
    rfl
  have hnorm : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [z, norm_pow, norm_primRoot]
  have hsum : z + (starRingEnd ℂ) z = 2 * (q1AliasCos N k : ℂ) := by
    rw [Complex.add_conj, hre]
    push_cast
    rfl
  change 1 + z ^ 2 = 2 * (q1AliasCos N k : ℂ) * z
  calc
    1 + z ^ 2 = z * (z + (starRingEnd ℂ) z) := by
      rw [mul_add, hnorm]
      ring
    _ = 2 * (q1AliasCos N k : ℂ) * z := by rw [hsum]; ring

private theorem q1_alias_phase_square (N : ℕ) [NeZero N] (k : Fin N) :
    (primRoot (2 * N) ^ k.val) ^ 2 = primRoot N ^ k.val := by
  rw [← pow_mul, Nat.mul_comm k.val 2, pow_mul, q1_root_double_square]

private theorem q1_coarse_phase_period (N : ℕ) [NeZero N] (k : Fin N) :
    (primRoot N ^ k.val) ^ N = 1 := by
  have hroot : primRoot N ^ N = 1 := by
    simpa only [zpow_natCast] using primRoot_zpow_natCast_eq_one (NeZero.pos N)
  rw [← pow_mul, Nat.mul_comm k.val N, pow_mul, hroot, one_pow]

/-- The elementary two-row calculation, with periodicity proved separately for
our actual root of unity. In particular, the odd row retains both terms when
they refer to the same coarse node. -/
private theorem q1_alias_node_formula {N : ℕ} (m : ℕ) (w z c : ℂ)
    (hw : w = z ^ 2) (hperiod : w ^ N = 1)
    (hmid : 1 + z ^ 2 = 2 * c * z) :
    (if m % 2 = 0 then w ^ (m / 2)
      else (w ^ (m / 2) + w ^ ((m / 2 + 1) % N)) / 2) =
      ((1 + c) / 2) * z ^ m + ((1 - c) / 2) * (-z) ^ m := by
  let j := m / 2
  change (if m % 2 = 0 then w ^ j else (w ^ j + w ^ ((j + 1) % N)) / 2) = _
  by_cases hm : m % 2 = 0
  · have hv : m = 2 * j := by dsimp [j]; omega
    rw [if_pos hm, hv]
    simp only [hw, pow_mul, neg_sq]
    ring
  · have hv : m = 2 * j + 1 := by dsimp [j]; omega
    rw [if_neg hm, ← pow_eq_pow_mod (j + 1) hperiod, hv]
    simp only [hw, pow_add, pow_mul, pow_one, neg_sq]
    calc
      ((z ^ 2) ^ j + (z ^ 2) ^ j * z ^ 2) / 2 =
          (z ^ 2) ^ j * (1 + z ^ 2) / 2 := by ring
      _ = ((1 + c) / 2) * ((z ^ 2) ^ j * z) +
          ((1 - c) / 2) * ((z ^ 2) ^ j * -z) := by rw [hmid]; ring

private theorem q1_grid_interpolation_wave (N : ℕ) [NeZero N] (k : Fin N) :
    q1GridInterpolation N *ᵥ (fun j => (primRoot N ^ k.val) ^ j.val) =
      ((1 + (q1AliasCos N k : ℂ)) / 2) •
        (fun i : Fin (2 * N) => (primRoot (2 * N) ^ k.val) ^ i.val) +
      ((1 - (q1AliasCos N k : ℂ)) / 2) •
        (fun i : Fin (2 * N) => (-(primRoot (2 * N) ^ k.val)) ^ i.val) := by
  funext i
  rw [q1_grid_interpolation_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q1CoarseFloor, q1Next]
  exact q1_alias_node_formula i.val _ _ _ (q1_alias_phase_square N k).symm
    (q1_coarse_phase_period N k) (q1_alias_phase_midpoint N k)

private theorem q1_alias_qft_low (N : ℕ) (k : Fin N) (i : Fin (2 * N)) :
    QFTMatrix (2 * N) i (q1AliasIndex N 0 k) =
      (Real.sqrt ((2 * N : ℕ) : ℝ) : ℂ)⁻¹ *
        (primRoot (2 * N) ^ k.val) ^ i.val := by
  rw [q1_qft_natural_power]
  simp [q1AliasIndex, finProdFinEquiv]

private theorem q1_alias_qft_high (N : ℕ) [NeZero N] (k : Fin N)
    (i : Fin (2 * N)) :
    QFTMatrix (2 * N) i (q1AliasIndex N 1 k) =
      (Real.sqrt ((2 * N : ℕ) : ℝ) : ℂ)⁻¹ *
        (-(primRoot (2 * N) ^ k.val)) ^ i.val := by
  rw [q1_qft_natural_power]
  have hi : (q1AliasIndex N 1 k).val = k.val + N := by
    simp [q1AliasIndex, finProdFinEquiv]
  rw [hi, pow_add, q1_root_double_half, mul_neg_one]

private theorem q1_alias_normalization (N : ℕ) :
    (Real.sqrt (N : ℝ) : ℂ)⁻¹ / 2 =
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt ((2 * N : ℕ) : ℝ) : ℂ)⁻¹ := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  push_cast
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  rw [← mul_inv, ← mul_assoc, ← pow_two, hs, _root_.mul_inv_rev]
  rfl

/-- Every actual coarse QFT column interpolates into its two natural fine
aliases. The coefficient `1 / sqrt 2` is the normalized-QFT factor, not the
`1 / 2` used for unnormalized Fourier waves. -/
theorem q1_grid_interpolation_qft (N : ℕ) [NeZero N] (k : Fin N) :
    q1GridInterpolation N *ᵥ (fun j => Qatlib.Concepts.SpectralFilter.PhaseReadout.QFTMatrix N j k) =
      (((1 + q1AliasCos N k) / Real.sqrt 2 : ℝ) : ℂ) •
        (fun i => Qatlib.Concepts.SpectralFilter.PhaseReadout.QFTMatrix (2 * N) i (q1AliasIndex N 0 k)) +
      (((1 - q1AliasCos N k) / Real.sqrt 2 : ℝ) : ℂ) •
        (fun i => Qatlib.Concepts.SpectralFilter.PhaseReadout.QFTMatrix (2 * N) i (q1AliasIndex N 1 k)) := by
  have hcoarse : (fun j => QFTMatrix N j k) =
      (Real.sqrt (N : ℝ) : ℂ)⁻¹ • (fun j => (primRoot N ^ k.val) ^ j.val) := by
    funext j
    simp only [q1_qft_natural_power, Pi.smul_apply, smul_eq_mul]
  rw [hcoarse, Matrix.mulVec_smul, q1_grid_interpolation_wave]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [q1_alias_qft_low, q1_alias_qft_high]
  push_cast
  calc
    (Real.sqrt (N : ℝ) : ℂ)⁻¹ *
        (((1 + (q1AliasCos N k : ℂ)) / 2) * (primRoot (2 * N) ^ k.val) ^ i.val +
          ((1 - (q1AliasCos N k : ℂ)) / 2) * (-(primRoot (2 * N) ^ k.val)) ^ i.val) =
        ((Real.sqrt (N : ℝ) : ℂ)⁻¹ / 2) *
          ((1 + (q1AliasCos N k : ℂ)) * (primRoot (2 * N) ^ k.val) ^ i.val +
            (1 - (q1AliasCos N k : ℂ)) * (-(primRoot (2 * N) ^ k.val)) ^ i.val) := by ring
    _ = _ := by
      rw [q1_alias_normalization]
      push_cast
      ring

end QuantumAlgorithmResearch.RitzQuantumAccess
