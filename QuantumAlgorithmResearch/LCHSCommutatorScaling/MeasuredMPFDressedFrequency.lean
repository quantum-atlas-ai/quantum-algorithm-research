module

public import Mathlib.Analysis.Normed.Ring.Basic

public section

/-!

# Cancellation of the common factor in a dressed row
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFDressedFrequency

/-- In the right-relative comparison of dressed rows, the common right
factor and rotation cancel. The two residual factors are conjugated
by their own diagonal heats, with one heat ratio between them. -/
theorem dressed_relative_product {A : Type*} [Ring A]
    (U Ui H Hi D Di E Ei B Bi R Ri : A)
    (hB : B * Bi = 1) (hR : R * Ri = 1)
    (hH : Hi * H = 1) (hD : D * Di = 1) :
    (U * H * E * B * R) * (Ri * Bi * Ei * D * Ui) =
      U * (H * E * Hi) * (H * D) * (Di * Ei * D) * Ui := by
  have cancel {x y : A} (h : x * y = 1) (a : A) : x * (y * a) = a := by
    rw [← mul_assoc, h, one_mul]
  simp only [mul_assoc, cancel hB, cancel hR, cancel hH, cancel hD]

/-- When the middle heat ratio is contractive and the outer frame is
unitary in norm, the relative product pays only the two independently
heat-conjugated residuals. -/
theorem norm_dressed_relative_product_le {A : Type*} [NormedRing A]
    (U Ui H Hi D Di E Ei B Bi R Ri : A) (a b : ℝ)
    (hB : B * Bi = 1) (hR : R * Ri = 1)
    (hH : Hi * H = 1) (hD : D * Di = 1)
    (hU : ‖U‖ ≤ 1) (hUi : ‖Ui‖ ≤ 1) (hheat : ‖H * D‖ ≤ 1)
    (hE : ‖H * E * Hi‖ ≤ a) (hEi : ‖Di * Ei * D‖ ≤ b) :
    ‖(U * H * E * B * R) * (Ri * Bi * Ei * D * Ui)‖ ≤ a * b := by
  rw [dressed_relative_product U Ui H Hi D Di E Ei B Bi R Ri hB hR hH hD]
  have ha : 0 ≤ a := (norm_nonneg _).trans hE
  have hb : 0 ≤ b := (norm_nonneg _).trans hEi
  have hleft : ‖U * (H * E * Hi)‖ ≤ a := by
    simpa only [one_mul] using
      (norm_mul_le U (H * E * Hi)).trans (mul_le_mul hU hE (norm_nonneg _) zero_le_one)
  have hmiddle : ‖U * (H * E * Hi) * (H * D)‖ ≤ a := by
    simpa only [mul_one] using
      (norm_mul_le (U * (H * E * Hi)) (H * D)).trans
        (mul_le_mul hleft hheat (norm_nonneg _) ha)
  have hright : ‖U * (H * E * Hi) * (H * D) * (Di * Ei * D)‖ ≤ a * b :=
    (norm_mul_le _ _).trans (mul_le_mul hmiddle hEi (norm_nonneg _) ha)
  simpa only [mul_one] using
    (norm_mul_le _ Ui).trans (mul_le_mul hright hUi (norm_nonneg _) (mul_nonneg ha hb))

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFDressedFrequency
