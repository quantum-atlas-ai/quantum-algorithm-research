module

public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityTransport
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# One elimination witness for every normalized complex direction

The witness is chosen before the two directions and the input weight. The
conclusion compares actual directional matrices, including the zero low
subspace and the complete high perpendicular part. This is not a theorem
asserting that every CP/TNI map has the given directional normal form.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

/-- The scalar cone supplies a single leakage witness for all directions and weights. -/
theorem finite_elimination_directions (l m : ℕ) (hm : 1 ≤ m)
    (C e b nParam c : ℝ) (hC : 1 ≤ C) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hn : 0 ≤ nParam) (ha : 0 ≤ C - (m : ℝ) * e)
    (hd : 0 ≤ 1 - b - ((m : ℝ) - 1 / (m : ℝ)) * nParam)
    (hc : c ^ 2 ≤ (C - (m : ℝ) * e) *
      (1 - b - ((m : ℝ) - 1 / (m : ℝ)) * nParam)) :
    ∃ e' : ℝ, 0 ≤ e' ∧ e' ≤ e ∧ 0 ≤ C - (m : ℝ) * e' ∧
      c ^ 2 ≤ C - (m : ℝ) * e' ∧
      ∀ (u : Fin l → ℂ) (v : Fin m → ℂ),
        (∑ i, ‖u i‖ ^ 2) = 1 → (∑ j, ‖v j‖ ^ 2) = 1 →
        ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
          Matrix.traceNorm (directionalErrorMatrix l m u v C e' 0 0 c w) / 2 ≤
            Matrix.traceNorm (directionalErrorMatrix l m u v C e b nParam c w) / 2 := by
  obtain ⟨e', he', he'le, ha', hc', herr⟩ :=
    finite_elimination m hm C e b nParam c hC he hb hn ha hd hc
  refine ⟨e', he', he'le, ha', hc', ?_⟩
  intro u v hu hv w hw hw1
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr hmR
  have hvw : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hQ : 0 < Q C w := by
    unfold Q
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) hw]
  have hR : 0 ≤ R m e nParam w :=
    mul_nonneg hm0 (add_nonneg (mul_nonneg he hw) (mul_nonneg hn hvw))
  have hR' : 0 ≤ R m e' 0 w := by
    unfold R
    simpa only [zero_mul, add_zero] using mul_nonneg hm0 (mul_nonneg he' hw)
  rw [directionalErrorMatrix_half_traceNorm l m hm u v hu hv C e' 0 0 c w hQ hR' hw hw1,
    directionalErrorMatrix_half_traceNorm l m hm u v hu hv C e b nParam c w hQ hR hw hw1]
  exact herr w hw hw1

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
