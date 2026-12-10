module

public import QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainderRelativeLayer
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

public section

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def correctionLayerExp {I : Type*} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) : (Matrix I I ℂ)ˣ where
  val := NormedSpace.exp X
  inv := NormedSpace.exp (-X)
  val_inv := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  inv_val := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]

private theorem correctionLayerExp_val {I : Type*} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) :
    (correctionLayerExp X : Matrix I I ℂ) = NormedSpace.exp X := rfl

private theorem correctionLayerExp_inv {I : Type*} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) :
    (↑((correctionLayerExp X)⁻¹) : Matrix I I ℂ) = NormedSpace.exp (-X) := rfl

/-- The affine defect from the actual Simpson-averaged layer generators
vanishes in the palindromic half-layer order used for one correction slice. -/
theorem actual_simpson_layers_affine_defect_zero {I : Type*} [Fintype I] [DecidableEq I]
    (layers : List (ℝ → Matrix I I ℂ)) (a h : ℝ) :
    let halfLayers := layers.map fun A =>
      (1 / 2 : ℝ) • ((1 / 6 : ℝ) • A a + (2 / 3 : ℝ) • A (a + h / 2) +
        (1 / 6 : ℝ) • A (a + h))
    orderedLayerBracket (halfLayers ++ halfLayers.reverse) = 0 := by
  intro halfLayers
  exact orderedLayerBracket_palindrome halfLayers

/-- For a slice with two Simpson-averaged colors and two ordering-correction
terms, the actual matrix exponentials transport the second relative defect
by the exact first factor. Both inverse factors are opposite-time exponentials. -/
theorem actual_split_slice_exact_prefix {I : Type*} [Fintype I] [DecidableEq I]
    (A B : ℝ → Matrix I I ℂ) (D₁ D₂ : Matrix I I ℂ) (a h g : ℝ) :
    let avg := fun F : ℝ → Matrix I I ℂ =>
      (1 / 6 : ℝ) • F a + (2 / 3 : ℝ) • F (a + h / 2) + (1 / 6 : ℝ) • F (a + h)
    let H := h • (avg A + avg B)
    let G := g • (D₁ + D₂)
    let P := (h / 2) • avg A
    let Q := (h / 2) • avg B
    let V := NormedSpace.exp P * NormedSpace.exp Q *
      NormedSpace.exp Q * NormedSpace.exp P
    let W := NormedSpace.exp (g • D₁) * NormedSpace.exp (g • D₂)
    (V * W) * (NormedSpace.exp (-G) * NormedSpace.exp (-H)) =
      (V * NormedSpace.exp (-H)) *
        (NormedSpace.exp H * W * NormedSpace.exp (-G) * NormedSpace.exp (-H)) := by
  intro avg H G P Q V W
  let U₁ := correctionLayerExp H
  let U₂ := correctionLayerExp G
  let V₁ := correctionLayerExp P * correctionLayerExp Q *
    correctionLayerExp Q * correctionLayerExp P
  let V₂ := correctionLayerExp (g • D₁) * correctionLayerExp (g • D₂)
  have hq := prefixRelativeFactors_prod (1 : (Matrix I I ℂ)ˣ) [(U₁, V₁), (U₂, V₂)]
  have hspecial :
      (V₁ * U₁⁻¹) * (U₁ * V₂ * U₂⁻¹ * U₁⁻¹) =
        (V₁ * V₂) * (U₂⁻¹ * U₁⁻¹) := by
    simpa only [prefixRelativeFactors, List.prod_cons, List.prod_nil, List.map_cons,
      List.map_nil, Prod.fst, Prod.snd, inv_one, one_mul, mul_one, mul_inv_rev] using hq
  have hm := congrArg (fun u : (Matrix I I ℂ)ˣ => (u : Matrix I I ℂ)) hspecial.symm
  simpa only [U₁, U₂, V₁, V₂, V, W, Units.val_mul, correctionLayerExp_val,
    correctionLayerExp_inv] using hm

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
