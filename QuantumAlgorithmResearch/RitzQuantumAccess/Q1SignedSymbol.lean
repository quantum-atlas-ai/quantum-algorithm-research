import QuantumAlgorithmResearch.RitzQuantumAccess.Q1Rotation
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1Coupling
/-!
# Signed Q1 alias cosines

Natural coarse-frequency representatives have cosine in `[-1,1]`, not `[0,1]`.
The existing rotation and coupling certificates extend without an unproved
frequency recentering. Negative cosines keep the sign of the off-diagonal
coupling; only its square is bounded. The old nonnegative contracts are unchanged.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

/-- Reversing a cosine exchanges the two explicit interpolation components. -/
theorem q1_p_plus_neg (c : ℝ) : q1PPlus (-c) = q1PMinus c := by
  simp [q1PPlus, q1PMinus, sub_eq_add_neg]

/-- The other component under the same alias reversal. -/
theorem q1_p_minus_neg (c : ℝ) : q1PMinus (-c) = q1PPlus c := by
  simp [q1PPlus, q1PMinus]

/-- The explicit coarse interpolation column has unit norm for signed cosines. -/
theorem q1_p_norm_sq_signed (c : ℝ) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    q1PPlus c ^ 2 + q1PMinus c ^ 2 = 1 := by
  by_cases hc : 0 ≤ c
  · exact q1_p_norm_sq c hc hhi
  · have hn := q1_p_norm_sq (-c) (by linarith) (by linarith)
    simpa [q1_p_plus_neg, q1_p_minus_neg, add_comm] using hn

/-- Two-sided orthogonality on the full cosine interval. -/
theorem q1_rotation_orthogonal_signed (c : ℝ) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    (q1Rotation c).transpose * q1Rotation c = 1 ∧
      q1Rotation c * (q1Rotation c).transpose = 1 := by
  have hn := q1_p_norm_sq_signed c hlo hhi
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [q1Rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith only [hn]

/-- The actual rotated symbol also retains negative off-diagonal couplings. -/
theorem q1_rotation_symbol_signed (c : ℝ) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    (q1Rotation c).transpose * Matrix.diagonal ![q1Lambda c, q1Lambda (-c)] *
      q1Rotation c = q1RotatedSymbol c := by
  by_cases hc : 0 ≤ c
  · exact q1_rotation_symbol c hc hhi
  · have hn := q1_rotation_symbol (-c) (by linarith) (by linarith)
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hn
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hn
    have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hn
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [q1Rotation, q1RotatedSymbol, q1_p_plus_neg, q1_p_minus_neg,
        Matrix.mul_apply, Fin.sum_univ_two, neg_div] at h00 h01 h11 ⊢ <;>
      nlinarith only [h00, h01, h11]

/-- The physical mass-ratio bridge is valid for the natural signed representatives. -/
theorem q1_mass_ratio_signed (c : ℝ) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    ((1+c)/2) * Real.sqrt ((2+c)/3) / Real.sqrt ((1+2*c^2)/3) = q1PPlus c ∧
      ((1-c)/2) * Real.sqrt ((2-c)/3) / Real.sqrt ((1+2*c^2)/3) = q1PMinus c := by
  by_cases hc : 0 ≤ c
  · exact q1_mass_ratio c hc hhi
  · have hn := q1_mass_ratio (-c) (by linarith) (by linarith)
    simpa [q1_p_plus_neg, q1_p_minus_neg, sub_eq_add_neg] using And.intro hn.2 hn.1

/-- Signed alias couplings inherit the same square bounds, with the correct
nonzero coarse-mode condition excluding either common endpoint. -/
theorem q1_alias_coupling_bound_signed
    (c₁ c₂ : ℝ) (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) (hne : c₁ ^ 2 ≠ 1 ∨ c₂ ^ 2 ≠ 1) :
    let t : ℝ → ℝ := fun c => 3 * (1-c^2)/(1+2*c^2)
    let r : ℝ → ℝ := fun c => 3*c/Real.sqrt (4-c^2)
    let s : ℝ → ℝ := fun c => 12*(1+2*c^2)/(4-c^2)
    (0 ≤ t c₁ ∧ t c₁ ≤ 3 ∧ (r c₁)^2 ≤ 3 ∧ 3 ≤ s c₁ ∧ s c₁ ≤ 12) ∧
    (0 ≤ t c₂ ∧ t c₂ ≤ 3 ∧ (r c₂)^2 ≤ 3 ∧ 3 ≤ s c₂ ∧ s c₂ ≤ 12) ∧
    0 < t c₁ + t c₂ ∧
    (t c₂*r c₂/(t c₁+t c₂))^2 + (t c₁*r c₁/(t c₁+t c₂))^2 ≤ 3 := by
  have hn : |c₁| ≠ 1 ∨ |c₂| ≠ 1 := by
    rcases hne with h | h
    · left
      intro he
      apply h
      have hh := sq_abs c₁
      rw [he] at hh
      nlinarith
    · right
      intro he
      apply h
      have hh := sq_abs c₂
      rw [he] at hh
      nlinarith
  have hb := q1_alias_coupling_bound |c₁| |c₂| (abs_nonneg c₁)
    (abs_le.mpr ⟨h₁₀, h₁₁⟩) (abs_nonneg c₂) (abs_le.mpr ⟨h₂₀, h₂₁⟩) hn
  dsimp only at hb ⊢
  simpa only [mul_pow, div_pow, sq_abs] using hb

end QuantumAlgorithmResearch.RitzQuantumAccess
