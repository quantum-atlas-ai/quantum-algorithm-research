module

public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityBlock
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Matrix consumer of the finite-multiplicity elimination

The same input-independent leakage witness from the scalar proof decreases
the actual half trace norm of the defined complex block matrices for every
closed-interval input weight. This does not supply the still separate
arbitrary-CP/TNI map to physical block-normal-form theorem.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

/-- The full scalar-cone elimination consumed by actual matrix half trace norms. -/
theorem finite_elimination_matrix (m : ℕ) (hm : 1 ≤ m) (C e b nParam c : ℝ)
    (hC : 1 ≤ C) (he : 0 ≤ e) (hb : 0 ≤ b) (hn : 0 ≤ nParam)
    (ha : 0 ≤ C - (m : ℝ) * e)
    (hd : 0 ≤ 1 - b - ((m : ℝ) - 1 / (m : ℝ)) * nParam)
    (hc : c ^ 2 ≤ (C - (m : ℝ) * e) *
      (1 - b - ((m : ℝ) - 1 / (m : ℝ)) * nParam)) :
    ∃ e' : ℝ, 0 ≤ e' ∧ e' ≤ e ∧ 0 ≤ C - (m : ℝ) * e' ∧
      c ^ 2 ≤ C - (m : ℝ) * e' ∧ ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
        Matrix.traceNorm (scalarErrorMatrix m C e' 0 0 c w) / 2 ≤
          Matrix.traceNorm (scalarErrorMatrix m C e b nParam c w) / 2 := by
  obtain ⟨e', he', he'le, ha', hc', herr⟩ :=
    finite_elimination m hm C e b nParam c hC he hb hn ha hd hc
  refine ⟨e', he', he'le, ha', hc', ?_⟩
  intro w hw hw1
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr hmR
  have hv : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hQ : 0 < Q C w := by
    unfold Q
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) hw]
  have hR : 0 ≤ R m e nParam w := by
    unfold R
    exact mul_nonneg hm0 (add_nonneg (mul_nonneg he hw) (mul_nonneg hn hv))
  have hR' : 0 ≤ R m e' 0 w := by
    unfold R
    simpa only [zero_mul, add_zero] using mul_nonneg hm0 (mul_nonneg he' hw)
  rw [scalarErrorMatrix_half_traceNorm m hm C e' 0 0 c w hQ hR' hw hw1,
    scalarErrorMatrix_half_traceNorm m hm C e b nParam c w hQ hR hw hw1]
  exact herr w hw hw1

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
