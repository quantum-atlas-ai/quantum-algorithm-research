module

public import QuantumAlgorithmResearch.Concepts.Probability.AdaptiveGaussianInformation
public import QuantumAlgorithmResearch.NsdeWiener.TriangularBridgeInformation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.NormNum

/-!

# A quadratic variance witness after a global linear observation budget
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- A terminal band with two blocks of modes per query-budget level
retains at least one block in the observation kernel. Its orthonormal
compression gives a Gaussian quadratic variance certificate, using only
a common Rayleigh floor on this band. -/
public theorem terminal_band_hidden_quadratic_variance
    {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (observe : E →ₗ[ℝ] Y) (band : Submodule ℝ E)
    (cells queries : ℕ) (hCells : 0 < cells) (hQueries : Module.finrank ℝ Y ≤ queries)
    (hBand : 2 * (cells * (queries / cells + 1)) ≤ Module.finrank ℝ band)
    (entry : E → E → ℝ) (gain : ℝ) (hGain : 0 ≤ gain)
    (hRayleigh : ∀ x ∈ band, gain * ‖x‖ ^ 2 ≤ entry x x) :
    ∃ hidden : Submodule ℝ E, hidden ≤ band ∧ hidden ≤ LinearMap.ker observe ∧
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ hidden)) ℝ hidden,
        2 * ((cells * (queries / cells + 1) : ℕ) : ℝ) * gain ^ 2 ≤
          2 * ∑ i, ∑ j, (entry (b i : E) (b j : E)) ^ 2 := by
  let level := queries / cells + 1
  have hCount : queries ≤ cells * level := by
    have hDiv : queries / cells < level := Nat.lt_succ_self _
    have hMul : queries < level * cells := (Nat.div_lt_iff_lt_mul hCells).1 hDiv
    exact Nat.le_of_lt (hMul.trans_eq (Nat.mul_comm _ _))
  have hDim : Module.finrank ℝ Y + cells * level ≤ Module.finrank ℝ band :=
    (Nat.add_le_add (hQueries.trans hCount) (Nat.le_refl _)).trans
      (by simpa only [two_mul, level] using hBand)
  obtain ⟨hidden, hHidden, hInside, hUnseen, hEnergy⟩ :=
    adaptive_residual_rayleigh_subspace observe band (cells * level) (fun x => entry x x)
      gain hDim hRayleigh
  let b := stdOrthonormalBasis ℝ hidden
  let compressed (i j : Fin (Module.finrank ℝ hidden)) := entry (b i : E) (b j : E)
  have hDiagonal (i : Fin (Module.finrank ℝ hidden)) : gain ≤ |compressed i i| := by
    calc
      _ = gain * ‖b i‖ ^ 2 := by rw [b.orthonormal.1 i, one_pow, mul_one]
      _ ≤ compressed i i := hEnergy (b i : E) (b i).2
      _ ≤ _ := le_abs_self _
  have hRank : ((cells * level : ℕ) : ℝ) ≤ (Module.finrank ℝ hidden : ℝ) := by
    exact_mod_cast hHidden
  refine ⟨hidden, hInside, hUnseen, b, ?_⟩
  calc
    _ ≤ 2 * (Module.finrank ℝ hidden : ℝ) * gain ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRank (by norm_num)) (sq_nonneg gain)
    _ ≤ _ := by
      simpa only [Fintype.card_fin] using
        twice_frobenius_sq_ge_diagonal_cells compressed gain hGain hDiagonal

end QuantumAlgorithmResearch.NsdeWiener
