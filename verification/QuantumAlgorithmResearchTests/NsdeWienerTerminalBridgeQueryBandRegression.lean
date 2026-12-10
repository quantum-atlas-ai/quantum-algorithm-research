module

public import QuantumAlgorithmResearch.NsdeWiener.TerminalBridgeQueryBand

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual sine covariance of a physical bridge band
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerTerminalBridgeQueryBandRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- On the first sine levels of each terminal cell, the physical
bridge occupation is diagonal in the standardized Gaussian scores.
The cell coefficient is the signed tangent gain after choosing the
common sign of the terminal band. -/
@[expose] noncomputable def terminalSineCovarianceForm
    {cells levels : ℕ} (h : ℝ) (gain : Fin cells → ℝ)
    (x y : EuclideanSpace ℝ (Fin cells × Fin levels)) : ℝ :=
  ∑ i : Fin cells × Fin levels,
    (gain i.1 * h ^ 2 / (Real.pi ^ 2 * ((i.2.val : ℝ) + 1) ^ 2)) * x i * y i

/-- With a global observation map of dimension at most the score
budget, the actual sine eigenvalues of the terminal cells give an
inverse-cubic lower bound on the hidden quadratic variance. -/
theorem physical_terminal_sine_variance_floor
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (cells queries : ℕ) (hCells : 0 < cells) (hQueries : Module.finrank ℝ Y ≤ queries)
    (h minimumGain : ℝ) (hGain : 0 ≤ minimumGain) (gain : Fin cells → ℝ)
    (hEach : ∀ j, minimumGain ≤ gain j)
    (observe : EuclideanSpace ℝ (Fin cells × Fin (2 * (queries / cells + 1))) →ₗ[ℝ] Y) :
    let level := queries / cells + 1
    let E := EuclideanSpace ℝ (Fin cells × Fin (2 * level))
    ∃ hidden : Submodule ℝ E, hidden ≤ LinearMap.ker observe ∧
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ hidden)) ℝ hidden,
        (cells : ℝ) * minimumGain ^ 2 * h ^ 4 /
            (8 * Real.pi ^ 4 * (level : ℝ) ^ 3) ≤
          2 * ∑ i, ∑ j, (terminalSineCovarianceForm h gain (b i : E) (b j : E)) ^ 2 := by
  let level := queries / cells + 1
  let E := EuclideanSpace ℝ (Fin cells × Fin (2 * level))
  let floorGain := minimumGain * h ^ 2 / (Real.pi ^ 2 * (2 * (level : ℝ)) ^ 2)
  have hLevelNat : 0 < level := Nat.zero_lt_succ _
  have hLevel : 0 < (level : ℝ) := by exact_mod_cast hLevelNat
  have hFloor : 0 ≤ floorGain :=
    div_nonneg (mul_nonneg hGain (sq_nonneg h)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hMode (i : Fin (2 * level)) : (i.val : ℝ) + 1 ≤ 2 * (level : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hRayleigh (x : E) : floorGain * ‖x‖ ^ 2 ≤ terminalSineCovarianceForm h gain x x := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, terminalSineCovarianceForm]
    apply Finset.sum_le_sum
    intro i _
    have hi : 0 < (i.2.val : ℝ) + 1 := by positivity
    have hDenom : Real.pi ^ 2 * ((i.2.val : ℝ) + 1) ^ 2 ≤
        Real.pi ^ 2 * (2 * (level : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.le (hMode i.2) 2) (sq_nonneg _)
    have hDenomPos : 0 < Real.pi ^ 2 * ((i.2.val : ℝ) + 1) ^ 2 :=
      mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hi)
    have hSpectral : floorGain ≤
        gain i.1 * h ^ 2 / (Real.pi ^ 2 * ((i.2.val : ℝ) + 1) ^ 2) :=
      (div_le_div_of_nonneg_left (mul_nonneg hGain (sq_nonneg h)) hDenomPos hDenom).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hEach i.1) (sq_nonneg h))
          hDenomPos.le)
    calc
      _ ≤ (gain i.1 * h ^ 2 / (Real.pi ^ 2 * ((i.2.val : ℝ) + 1) ^ 2)) * (x i) ^ 2 :=
        mul_le_mul_of_nonneg_right hSpectral (sq_nonneg _)
      _ = _ := by ring
  have hBand : 2 * (cells * (queries / cells + 1)) ≤
      Module.finrank ℝ (⊤ : Submodule ℝ E) := by
    rw [finrank_top]
    change 2 * (cells * level) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin cells × Fin (2 * level)))
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.mul_left_comm 2 cells level]
  obtain ⟨hidden, _, hUnseen, b, hVariance⟩ :=
    terminal_band_hidden_quadratic_variance observe (⊤ : Submodule ℝ E)
      cells queries hCells hQueries hBand (terminalSineCovarianceForm h gain)
      floorGain hFloor (fun x _ => hRayleigh x)
  refine ⟨hidden, hUnseen, b, ?_⟩
  calc
    _ = 2 * ((cells * level : ℕ) : ℝ) * floorGain ^ 2 := by
      simp only [Nat.cast_mul, floorGain]
      field_simp [Real.pi_ne_zero, hLevel.ne']
      ring
    _ ≤ _ := hVariance

end QuantumAlgorithmResearchTests.NsdeWienerTerminalBridgeQueryBandRegression
