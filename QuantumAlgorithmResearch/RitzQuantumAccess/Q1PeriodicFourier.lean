import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicStencil
import Qatlib.Concepts.QuditTeleport.TeleportCore.Transform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-!
# Complete Fourier diagonalization of the actual periodic Q1 matrices

The transform is the existing positive-phase `QFTMatrix`, on the original
`Fin N` nodal register. Character calculations only prove identities for its
entries; they do not replace the raw grid by a different model. Both inverse
identities and full matrix reconstructions are included for every positive `N`,
including coincident neighbors at `N = 1` and `N = 2`.

These are exact matrix identities, not bounds for Fourier-circuit synthesis,
finite-precision arithmetic, or quantum access to a Ritz correction.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

/-- The existing `Fin N` QFT has the positive character entry, without changing
its index type or normalization. -/
theorem q1_qft_character_entry (N : ℕ) [NeZero N] (i k : Fin N) :
    QFTMatrix N i k = (Real.sqrt (N : ℝ) : ℂ)⁻¹ *
      ZMod.stdAddChar ((i.val : ZMod N) * (k.val : ZMod N)) := by
  have h := qftMatrix_stdAddChar ((ZMod.finEquiv N) i) ((ZMod.finEquiv N) k)
  simp only [RingEquiv.symm_apply_apply] at h
  simpa only [finEquiv_apply_val] using h

private theorem q1_next_zmod {N : ℕ} [NeZero N] (i : Fin N) :
    ((q1Next i).val : ZMod N) = (i.val : ZMod N) + 1 := by
  simp only [q1Next, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

private theorem q1_prev_zmod {N : ℕ} [NeZero N] (i : Fin N) :
    ((q1Prev i).val : ZMod N) = (i.val : ZMod N) - 1 := by
  have hi : 1 ≤ i.val + N := by have hN := NeZero.pos N; omega
  change (((i.val + N - 1) % N : ℕ) : ZMod N) = _
  rw [ZMod.natCast_mod, Nat.cast_sub hi, Nat.cast_add, ZMod.natCast_self,
    Nat.cast_one, add_zero]

/-- The real part of the exact character is the transparent trigonometric
symbol used for the original grid. -/
theorem q1_periodic_character_re (N : ℕ) [NeZero N] (k : Fin N) :
    (ZMod.stdAddChar (k.val : ZMod N)).re = q1PeriodicCos N k := by
  have he : ZMod.stdAddChar (k.val : ZMod N) =
      Complex.exp ((q1PeriodicAngle N k : ℂ) * Complex.I) := by
    calc
      _ = Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) := by
        simpa only [Int.cast_natCast] using
          (ZMod.stdAddChar_coe (N := N) (k.val : ℤ))
      _ = _ := by
        congr 1
        simp only [q1PeriodicAngle]
        push_cast
        ring
  simpa only [Complex.exp_ofReal_mul_I_re, q1PeriodicCos] using congrArg Complex.re he

private theorem q1_periodic_character_pair (N : ℕ) [NeZero N] (k : Fin N) :
    ZMod.stdAddChar (k.val : ZMod N) + ZMod.stdAddChar (-(k.val : ZMod N)) =
      2 * (q1PeriodicCos N k : ℂ) := by
  rw [← conj_stdAddChar (k.val : ZMod N), Complex.add_conj,
    q1_periodic_character_re]
  push_cast
  rfl

/-- The two actual periodic neighboring QFT entries sum to the cosine symbol.
The identity does not require the two neighbors to be distinct. -/
theorem q1_qft_neighbor_sum (N : ℕ) [NeZero N] (i k : Fin N) :
    QFTMatrix N (q1Next i) k + QFTMatrix N (q1Prev i) k =
      (2 * (q1PeriodicCos N k : ℂ)) * QFTMatrix N i k := by
  simp only [q1_qft_character_entry, q1_next_zmod, q1_prev_zmod]
  have hn : ((i.val : ZMod N) + 1) * (k.val : ZMod N) =
      (i.val : ZMod N) * (k.val : ZMod N) + (k.val : ZMod N) := by ring
  have hp : ((i.val : ZMod N) - 1) * (k.val : ZMod N) =
      (i.val : ZMod N) * (k.val : ZMod N) + -(k.val : ZMod N) := by ring
  rw [hn, hp]
  simp only [AddChar.map_add_eq_mul]
  calc
    _ = ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
        ZMod.stdAddChar ((i.val : ZMod N) * (k.val : ZMod N))) *
          (ZMod.stdAddChar (k.val : ZMod N) +
            ZMod.stdAddChar (-(k.val : ZMod N))) := by ring
    _ = _ := by rw [q1_periodic_character_pair]; ring

/-- Both exact QFT inverse identities on the complete original nodal register. -/
theorem q1_grid_fourier_unitary (N : ℕ) [NeZero N] :
    (QFTMatrix N)ᴴ * QFTMatrix N = 1 ∧
      QFTMatrix N * (QFTMatrix N)ᴴ = 1 := by
  have hr := qftMatrix_mul_conjTranspose N (NeZero.pos N)
  exact ⟨mul_eq_one_comm.mp hr, hr⟩

/-- All Fourier columns diagonalize the actual assembled mass matrix. -/
theorem q1_grid_mass_fourier (N : ℕ) [NeZero N] :
    q1GridMass N * QFTMatrix N = QFTMatrix N *
      Matrix.diagonal (fun k => (q1PeriodicMassSymbol N k : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  ext i k
  rw [Matrix.mul_diagonal]
  change (q1GridMass N *ᵥ (fun j => QFTMatrix N j k)) i =
    QFTMatrix N i k * (q1PeriodicMassSymbol N k : ℂ)
  rw [q1_grid_mass_apply, add_assoc, q1_qft_neighbor_sum]
  simp only [q1PeriodicMassSymbol]
  push_cast
  field_simp [hN]
  ring

/-- All Fourier columns diagonalize the actual assembled stiffness matrix. -/
theorem q1_grid_stiffness_fourier (N : ℕ) [NeZero N] :
    q1GridStiffness N * QFTMatrix N = QFTMatrix N *
      Matrix.diagonal (fun k => (q1PeriodicStiffnessSymbol N k : ℂ)) := by
  ext i k
  rw [Matrix.mul_diagonal]
  change (q1GridStiffness N *ᵥ (fun j => QFTMatrix N j k)) i =
    QFTMatrix N i k * (q1PeriodicStiffnessSymbol N k : ℂ)
  rw [q1_grid_stiffness_apply]
  calc
    _ = (N : ℂ) * (2 * QFTMatrix N i k -
        (QFTMatrix N (q1Next i) k + QFTMatrix N (q1Prev i) k)) := by ring
    _ = _ := by
      rw [q1_qft_neighbor_sum]
      simp only [q1PeriodicStiffnessSymbol]
      push_cast
      ring

/-- Complete diagonalizations and reconstructions, not just selected Fourier
columns. The same actual QFT appears in all four identities. -/
theorem q1_grid_fourier_diagonal (N : ℕ) [NeZero N] :
    (QFTMatrix N)ᴴ * q1GridMass N * QFTMatrix N =
        Matrix.diagonal (fun k => (q1PeriodicMassSymbol N k : ℂ)) ∧
    (QFTMatrix N)ᴴ * q1GridStiffness N * QFTMatrix N =
        Matrix.diagonal (fun k => (q1PeriodicStiffnessSymbol N k : ℂ)) ∧
    q1GridMass N = QFTMatrix N *
        Matrix.diagonal (fun k => (q1PeriodicMassSymbol N k : ℂ)) * (QFTMatrix N)ᴴ ∧
    q1GridStiffness N = QFTMatrix N *
        Matrix.diagonal (fun k => (q1PeriodicStiffnessSymbol N k : ℂ)) * (QFTMatrix N)ᴴ := by
  have hu := q1_grid_fourier_unitary N
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, q1_grid_mass_fourier, ← Matrix.mul_assoc,
      hu.1, Matrix.one_mul]
  · rw [Matrix.mul_assoc, q1_grid_stiffness_fourier, ← Matrix.mul_assoc,
      hu.1, Matrix.one_mul]
  · calc
      q1GridMass N = q1GridMass N * (QFTMatrix N * (QFTMatrix N)ᴴ) := by
        rw [hu.2, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, q1_grid_mass_fourier]
  · calc
      q1GridStiffness N = q1GridStiffness N * (QFTMatrix N * (QFTMatrix N)ᴴ) := by
        rw [hu.2, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, q1_grid_stiffness_fourier]

/-- Every genuine periodic mass eigenvalue is strictly positive. -/
theorem q1_periodic_mass_symbol_pos (N : ℕ) [NeZero N] (k : Fin N) :
    0 < q1PeriodicMassSymbol N k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  unfold q1PeriodicMassSymbol
  apply div_pos
  · have hc := Real.neg_one_le_cos (q1PeriodicAngle N k)
    unfold q1PeriodicCos
    linarith
  · positivity

/-- The true stiffness symbol is nonnegative, including its constant zero mode. -/
theorem q1_periodic_stiffness_symbol_nonneg (N : ℕ) [NeZero N] (k : Fin N) :
    0 ≤ q1PeriodicStiffnessSymbol N k := by
  unfold q1PeriodicStiffnessSymbol q1PeriodicCos
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))

end QuantumAlgorithmResearch.RitzQuantumAccess
