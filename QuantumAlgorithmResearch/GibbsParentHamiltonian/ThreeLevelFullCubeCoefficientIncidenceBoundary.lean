import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeFiniteReduction
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner


/-!
# Canonical coefficients on the zero-gain boundary

Both gain indices are zero, while the other three indices stay arbitrary.
The actual nine-piece coefficient table then retains only the zeroth source
piece. The same statement survives every selected lower elevation.
-/

open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCoefficientIncidence

open ThreeLevelFullCubeBernstein
open ThreeLevelFullCubeElevation ThreeLevelFullCubeFiniteReduction

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

noncomputable section

def zeroIndex (degree : Fin 5 → ℕ) : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree :=
  fun k => ⟨0, Nat.zero_lt_succ (degree k)⟩

theorem coefficientWeight_zero_gains (t u : Fin 9)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) (hp : index 2 = 0) (hq : index 3 = 0) :
    coefficientWeight t u index = if t = 0 ∧ u = 0 then 1 else 0 := by
  fin_cases t <;> fin_cases u <;>
    norm_num [coefficientWeight, Fin.prod_univ_five, axisPairCoefficient, axisKind,
      gainPairCoefficient, plainPairCoefficient, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Fin.reduceFinMk, hp, hq]

theorem gramCoefficient_zero_gains {m n : Type*} [Fintype m]
    (K : Fin 9 → Matrix m n ℂ) (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree)
    (hp : index 2 = 0) (hq : index 3 = 0) :
    gramCoefficient K index = (K 0)ᴴ * K 0 := by
  simp [gramCoefficient, coefficientWeight_zero_gains _ _ index hp hq,
    Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem cubeCoefficient_zero_gains (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree)
    (hp : index 2 = 0) (hq : index 3 = 0) :
    cubeCoefficient σ index = (sourcePiece σ 0)ᴴ * sourcePiece σ 0 :=
  gramCoefficient_zero_gains (sourcePiece σ) index hp hq

theorem cubeCoefficient_zero (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) :
    cubeCoefficient σ (zeroIndex gramDegree) =
      (sourcePiece σ 0)ᴴ * sourcePiece σ 0 :=
  cubeCoefficient_zero_gains σ _ rfl rfl

theorem patternElevation_gain_zero (t : Fin 4) (k : Fin 5)
    (hk : k = 2 ∨ k = 3) (j : Fin (gramDegree k + 1)) (hj : j ≠ 0) :
    (patternElevation t k).entry 0 j = 0 := by
  have hidentity (a : Fin 3) (ha : a ≠ 0) :
      (AxisElevation.identity 2).entry 0 a = 0 := by
    change (if (0 : Fin 3) = a then (1 : ℝ) else 0) = 0
    exact ite_eq_right (Ne.symm ha)
  have hraise (a : Fin 3) (ha : a ≠ 0) : raiseTwoToThree.entry 0 a = 0 := by
    change (rationalElevation 2 3 0 a : ℝ) = 0
    have hav : ¬ a.val ≤ 0 := by
      intro h
      apply ha
      exact Fin.ext (Nat.eq_zero_of_le_zero h)
    simp [rationalElevation, hav]
  rcases hk with rfl | rfl
  all_goals
    fin_cases t
    all_goals
      first
      | simpa only [] using! hidentity j hj
      | simpa only [] using! hraise j hj

theorem lower_tensor_nonzero_gains (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex (lowerDegree σ))
    (hp : index 2 = 0) (hq : index 3 = 0)
    (j : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree)
    (hne : tensorEntry gramDegree (lowerDegree σ)
      (patternElevation (lowerPattern σ)) index j ≠ 0) :
    j 2 = 0 ∧ j 3 = 0 := by
  constructor
  · by_contra h
    apply hne
    unfold tensorEntry
    apply Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 5))
    rw [hp]
    exact patternElevation_gain_zero _ 2 (Or.inl rfl) (j 2) h
  · by_contra h
    apply hne
    unfold tensorEntry
    apply Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 5))
    rw [hq]
    exact patternElevation_gain_zero _ 3 (Or.inr rfl) (j 3) h

theorem lowerCoefficient_zero_gains (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m : ℝ)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex (lowerDegree σ))
    (hp : index 2 = 0) (hq : index 3 = 0) :
    lowerCoefficient σ m index =
      (sourcePiece σ 0)ᴴ * sourcePiece σ 0 - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric := by
  rw [lowerCoefficient_eq_elevatedGram]
  congr 1
  calc
    _ = elevate gramDegree (lowerDegree σ) (patternElevation (lowerPattern σ))
        (fun _ => (sourcePiece σ 0)ᴴ * sourcePiece σ 0) index := by
      unfold elevate
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : tensorEntry gramDegree (lowerDegree σ)
          (patternElevation (lowerPattern σ)) index j = 0
      · simp only [h, zero_smul]
      · have hj := lower_tensor_nonzero_gains σ index hp hq j h
        rw [cubeCoefficient_zero_gains σ j hj.1 hj.2]
    _ = _ := elevate_const _ _ _ _ _

theorem lowerCoefficient_zero (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m : ℝ) :
    lowerCoefficient σ m (zeroIndex (lowerDegree σ)) =
      (sourcePiece σ 0)ᴴ * sourcePiece σ 0 - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric :=
  lowerCoefficient_zero_gains σ m _ rfl rfl

#print axioms cubeCoefficient_zero_gains
#print axioms lowerCoefficient_zero_gains

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCoefficientIncidence
