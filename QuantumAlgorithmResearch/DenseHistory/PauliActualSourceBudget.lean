import QuantumAlgorithmResearch.DenseHistory.PauliSourceBudget
import QuantumAlgorithmResearch.DenseHistory.FinitePauliReferenceCorner
set_option backward.isDefEq.respectTransparency false
/-!
Actual finite Pauli source at the coefficient and PREPARE precisions already
selected by PauliSourceBudget. The Hamiltonian below is the actual fresh
corner of the same packet's ordinary source word, multiplied by that packet's
scale. Its source error is proved, rather than accepted as an input.

Positive mass uses the exact reference corner and whole-space PREPARE error.
At zero mass the actual scale, hence the actual induced Hamiltonian, is zero;
the same rounded cut is zero and the original coefficient rounding bound is
retained. This branch makes no assertion that the source word is identity or
that the original cut is zero.

Coefficient rounding spends at most kappa/2 and actual source preparation at
most kappa/4. The final kappa/4 is reserved for a future actual compiler: its
separate bias premise below remains explicit. This candidate does not supply
a fixed-alphabet compiler or the original problem's full clock algorithm.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliActualSourceBudget

open Matrix
open FilteredEvolution FilteredEvolution.PauliChain
open PauliSourceBudget
open scoped Classical Matrix.Norms.L2Operator

/-- The actual same-n fresh-corner Hamiltonian at both selected precisions. -/
noncomputable def actualHamiltonian (n R : ℕ) (hRn : R≤n) (κ : ℚ)
    (h J : ℕ → ℚ) : Spin n :=
  FinitePauliCornerHermitian.tildeHamiltonian (packet n R hRn κ h J)
    (preparePrecision n R hRn κ h J)

/-- Positive denominator is a property of the actual dyadic producer. -/
theorem packet_denominator_pos (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) :
    0<(packet n R hRn κ h J).denominator :=
  PauliDyadicWeights.produce_denominator_pos n R hRn (coefficientBits R κ) h J

/-- The packet used by the physical source reconstructs exactly the same
rounded cut used by the coefficient-rounding half-budget. -/
theorem packet_reconstructedCut (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) :
    PauliDyadicWeights.reconstructedCut (packet n R hRn κ h J)=roundedCut n R κ h J :=
  PauliDyadicWeights.reconstructedCut_eq n R hRn (coefficientBits R κ) h J

theorem actualHamiltonian_hermitian (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) :
    (actualHamiltonian n R hRn κ h J).IsHermitian :=
  FinitePauliCornerHermitian.tildeHamiltonian_hermitian (packet n R hRn κ h J)
    (preparePrecision n R hRn κ h J)

theorem actualHamiltonian_norm_le_scale (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) :
    ‖actualHamiltonian n R hRn κ h J‖≤(sourceScale n R hRn κ h J:ℝ) :=
  FinitePauliCornerHermitian.tildeHamiltonian_norm_le_scale (packet n R hRn κ h J)
    (preparePrecision n R hRn κ h J)

theorem sourceScale_zero_of_mass_zero (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ)
    (hW : PauliDyadicWeights.mass (packet n R hRn κ h J)=0) :
    sourceScale n R hRn κ h J=0 := by
  simp only [sourceScale,PauliDyadicWeights.scale,hW,Nat.cast_zero,zero_div]

/-- Zero scale kills the actual scaled corner even if its actual word is
nontrivial. In particular, this does not assume a zero-mass source-word law. -/
theorem actualHamiltonian_zero_of_mass_zero (n R : ℕ) (hRn : R≤n) (κ : ℚ)
    (h J : ℕ → ℚ) (hW : PauliDyadicWeights.mass (packet n R hRn κ h J)=0) :
    actualHamiltonian n R hRn κ h J=0 := by
  have hs : PauliDyadicWeights.scale (packet n R hRn κ h J)=0 :=
    sourceScale_zero_of_mass_zero n R hRn κ h J hW
  simp only [actualHamiltonian,FinitePauliCornerHermitian.tildeHamiltonian,
    hs,Rat.cast_zero,zero_smul]

theorem roundedCut_zero_of_mass_zero (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ)
    (hW : PauliDyadicWeights.mass (packet n R hRn κ h J)=0) :
    roundedCut n R κ h J=0 :=
  PauliDyadicWeights.zero_mass_rounded_cut n R hRn (coefficientBits R κ) h J hW

theorem reconstructedCut_zero_of_mass_zero (n R : ℕ) (hRn : R≤n) (κ : ℚ)
    (h J : ℕ → ℚ) (hW : PauliDyadicWeights.mass (packet n R hRn κ h J)=0) :
    PauliDyadicWeights.reconstructedCut (packet n R hRn κ h J)=0 := by
  rw [packet_reconstructedCut]
  exact roundedCut_zero_of_mass_zero n R hRn κ h J hW

/-- The actual word's source bias at its automatically chosen kH, valid in
both mass branches. No source-bias premise is supplied by the caller. -/
theorem rounded_actual_error (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) :
    ‖roundedCut n R κ h J-actualHamiltonian n R hRn κ h J‖≤
      2*(sourceScale n R hRn κ h J:ℝ)*
        (1/(2:ℝ)^(preparePrecision n R hRn κ h J)) := by
  by_cases hW : PauliDyadicWeights.mass (packet n R hRn κ h J)=0
  · rw [roundedCut_zero_of_mass_zero n R hRn κ h J hW,
      actualHamiltonian_zero_of_mass_zero n R hRn κ h J hW,
      sourceScale_zero_of_mass_zero n R hRn κ h J hW]
    simp
  · have hp : 0 < PauliDyadicWeights.mass (packet n R hRn κ h J) :=
      Nat.pos_of_ne_zero hW
    have hs := FinitePauliReferenceCorner.tildeHamiltonian_error (packet n R hRn κ h J)
      (preparePrecision n R hRn κ h J) (packet_denominator_pos n R hRn κ h J) hp
    rw [packet_reconstructedCut n R hRn κ h J] at hs
    rw [norm_sub_rev]
    exact hs

/-- The quarter-budget is now consumed by the actual physical source. -/
theorem rounded_actual_quarter (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ)
    (hκ : 0<κ) :
    ‖roundedCut n R κ h J-actualHamiltonian n R hRn κ h J‖≤(κ:ℝ)/4 :=
  (rounded_actual_error n R hRn κ h J).trans (actual_prepare_budget n R hRn κ h J hκ)

/-- The actual source-induced Hamiltonian has original-input error at most
3*kappa/4. Both the same-packet source bias and coefficient rounding are
proved here or consumed from their actual producer theorems. -/
theorem original_actual_error (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ)
    (hκ : 0<κ) :
    ‖originalCut n R h J-actualHamiltonian n R hRn κ h J‖≤3*(κ:ℝ)/4 :=
  compose_source_bias_budget n R hRn κ h J hκ (actualHamiltonian n R hRn κ h J)
    (rounded_actual_error n R hRn κ h J)

/-- The zero-mass branch keeps its original rounding error, rather than
declaring the inaccessible original input to vanish. -/
theorem original_actual_zero_mass_error (n R : ℕ) (hRn : R≤n) (κ : ℚ)
    (h J : ℕ → ℚ) (hκ : 0<κ)
    (hW : PauliDyadicWeights.mass (packet n R hRn κ h J)=0) :
    ‖originalCut n R h J-actualHamiltonian n R hRn κ h J‖≤(κ:ℝ)/2 := by
  have hr := rounding_half n R κ h J hκ
  rw [roundedCut_zero_of_mass_zero n R hRn κ h J hW] at hr
  rw [actualHamiltonian_zero_of_mass_zero n R hRn κ h J hW]
  exact hr

/-- Conditional compiler composition only: the actual source bias has been
discharged, while the remaining compiler bias must concern a real later word. -/
theorem compiled_error_of_bias (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ)
    (hκ : 0<κ) (B : Spin n)
    (hcompiler : ‖actualHamiltonian n R hRn κ h J-B‖≤(κ:ℝ)/4) :
    ‖originalCut n R h J-B‖≤(κ:ℝ) :=
  compose_compiled_source_budget n R hRn κ h J hκ (actualHamiltonian n R hRn κ h J) B
    (rounded_actual_error n R hRn κ h J) hcompiler

/-- This is the same finite a used by the actual source, compared to a
supplied bound on the original cut; the additive kappa is retained. -/
theorem actual_scale_le_original (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ)
    (hκ : 0<κ) (α : ℝ) (hα : ‖originalCut n R h J‖≤α) :
    (sourceScale n R hRn κ h J:ℝ)≤2*α+(κ:ℝ) :=
  sourceScale_le_original n R hRn κ h J hκ α hα

/-- Finite common normalization, for the original cut and the actual source
Hamiltonian. This is only a clock-input bound, not a new clock circuit. -/
def commonNormalizer (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) : ℚ :=
  sourceScale n R hRn κ h J+κ

theorem commonNormalizer_pos (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ)
    (hκ : 0<κ) : 0<commonNormalizer n R hRn κ h J :=
  add_pos_of_nonneg_of_pos (sourceScale_nonneg n R hRn κ h J) hκ

theorem actual_norm_le_commonNormalizer (n R : ℕ) (hRn : R≤n) (κ : ℚ)
    (h J : ℕ → ℚ) (hκ : 0<κ) :
    ‖actualHamiltonian n R hRn κ h J‖≤(commonNormalizer n R hRn κ h J:ℝ) := by
  rw [commonNormalizer,Rat.cast_add]
  have hn := actualHamiltonian_norm_le_scale n R hRn κ h J
  have hk : (0:ℝ)<(κ:ℝ) := (Rat.cast_pos (K := ℝ)).2 hκ
  linarith

/-- The proven actual error and contraction control the original cut at the
same finite a+kappa common normalization, including the zero-mass branch. -/
theorem original_norm_le_commonNormalizer (n R : ℕ) (hRn : R≤n) (κ : ℚ)
    (h J : ℕ → ℚ) (hκ : 0<κ) :
    ‖originalCut n R h J‖≤(commonNormalizer n R hRn κ h J:ℝ) := by
  rw [commonNormalizer,Rat.cast_add]
  have he := original_actual_error n R hRn κ h J hκ
  have hn := actualHamiltonian_norm_le_scale n R hRn κ h J
  have hk : (0:ℝ)<(κ:ℝ) := (Rat.cast_pos (K := ℝ)).2 hκ
  calc
    _=‖(originalCut n R h J-actualHamiltonian n R hRn κ h J)+
        actualHamiltonian n R hRn κ h J‖ := by congr 1; abel
    _≤‖originalCut n R h J-actualHamiltonian n R hRn κ h J‖+
        ‖actualHamiltonian n R hRn κ h J‖ := norm_add_le _ _
    _≤(sourceScale n R hRn κ h J:ℝ)+(κ:ℝ) := by linarith

theorem commonNormalizer_le_original (n R : ℕ) (hRn : R≤n) (κ : ℚ)
    (h J : ℕ → ℚ) (hκ : 0<κ) (α : ℝ) (hα : ‖originalCut n R h J‖≤α) :
    (commonNormalizer n R hRn κ h J:ℝ)≤2*α+2*(κ:ℝ) := by
  simpa only [commonNormalizer,Rat.cast_add] using
    common_clock_bound n R hRn κ h J hκ α hα

end QuantumAlgorithmResearch.DenseHistory.PauliActualSourceBudget
