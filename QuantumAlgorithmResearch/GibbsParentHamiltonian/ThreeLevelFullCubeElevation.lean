import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockInvariantForm

/-!
# Exact tensor elevation for the full five-variable certificate

Axis reconstruction identities are tensored before matrix coefficients are
transformed. The finite rational lifts 2 to3,4 to6, and4 to9 cover the selective
degree patterns of the frozen full-cube calculation. No matrix positivity is
asserted by the degree transformation itself.
-/

open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeElevation


set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
noncomputable section

/-- A finite univariate Bernstein transformation, including its convex row weights. -/
structure AxisElevation (n N : ℕ) where
  entry : Fin (N+1) → Fin (n+1) → ℝ
  nonneg : ∀ i j, 0 ≤ entry i j
  row_sum : ∀ i, (∑ j, entry i j) = 1
  reconstruction : ∀ (j : Fin (n+1)) (x : ℝ),
    (∑ i : Fin (N+1), Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight N i x * entry i j) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight n j x

def AxisElevation.identity (n : ℕ) : AxisElevation n n where
  entry := fun i j => if i = j then 1 else 0
  nonneg := by intro i j; split_ifs <;> norm_num
  row_sum := by intro i; simp
  reconstruction := by intro j x; simp

/-- Closed rational degree-elevation weights; all arguments are finite indices. -/
def rationalElevation (n N : ℕ) (i : Fin (N+1)) (j : Fin (n+1)) : ℚ :=
  if j.val ≤ i.val then
    (n.choose j.val : ℚ) * ((N-n).choose (i.val-j.val) : ℚ) / (N.choose i.val : ℚ)
  else 0

theorem rationalElevation_nonneg (n N : ℕ) (i : Fin (N+1)) (j : Fin (n+1)) :
    (0 : ℝ) ≤ (rationalElevation n N i j : ℝ) := by
  unfold rationalElevation
  split_ifs <;> positivity

def raiseTwoToThree : AxisElevation 2 3 where
  entry := fun i j => (rationalElevation 2 3 i j : ℝ)
  nonneg := rationalElevation_nonneg 2 3
  row_sum := by
    intro i
    fin_cases i <;> norm_num [rationalElevation, Fin.sum_univ_succ, Nat.choose]
  reconstruction := by
    intro j x
    fin_cases j <;>
      norm_num [rationalElevation, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight, Fin.sum_univ_succ, Nat.choose] <;> ring

def raiseFourToSix : AxisElevation 4 6 where
  entry := fun i j => (rationalElevation 4 6 i j : ℝ)
  nonneg := rationalElevation_nonneg 4 6
  row_sum := by
    intro i
    fin_cases i <;> norm_num [rationalElevation, Fin.sum_univ_succ, Nat.choose]
  reconstruction := by
    intro j x
    fin_cases j <;>
      norm_num [rationalElevation, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight, Fin.sum_univ_succ, Nat.choose] <;> ring

def raiseFourToNine : AxisElevation 4 9 where
  entry := fun i j => (rationalElevation 4 9 i j : ℝ)
  nonneg := rationalElevation_nonneg 4 9
  row_sum := by
    intro i
    fin_cases i <;> norm_num [rationalElevation, Fin.sum_univ_succ, Nat.choose]
  reconstruction := by
    intro j x
    fin_cases j <;>
      norm_num [rationalElevation, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight, Fin.sum_univ_succ, Nat.choose] <;> ring

variable (degree raised : Fin 5 → ℕ)
variable (axes : ∀ k, AxisElevation (degree k) (raised k))

def tensorEntry (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex raised) (j : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree) : ℝ :=
  ∏ k, (axes k).entry (i k) (j k)

theorem tensorEntry_nonneg (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex raised) (j : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree) :
    0 ≤ tensorEntry degree raised axes i j :=
  Finset.prod_nonneg fun k _ => (axes k).nonneg (i k) (j k)

theorem tensorEntry_row_sum (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex raised) :
    (∑ j, tensorEntry degree raised axes i j) = 1 := by
  unfold tensorEntry
  rw [← Fintype.prod_sum]
  simp only [AxisElevation.row_sum, Finset.prod_const_one]

theorem tensorEntry_reconstruction (j : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree) (z : Fin 5 → ℝ) :
    (∑ i, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight raised i z * tensorEntry degree raised axes i j) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight degree j z := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight, tensorEntry, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ k : Fin 5, ∑ i : Fin (raised k+1),
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight (raised k) i (z k) * (axes k).entry i (j k) :=
      (Fintype.prod_sum (fun (k : Fin 5) (i : Fin (raised k+1)) =>
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight (raised k) i (z k) * (axes k).entry i (j k))).symm
    _ = _ := by simp only [AxisElevation.reconstruction]

variable {m n : Type*}

/-- The transformation is defined on complete rectangular complex matrices. -/
def elevate (coeff : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix m n ℂ)
    (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex raised) : Matrix m n ℂ :=
  ∑ j, tensorEntry degree raised axes i j • coeff j

theorem elevate_const (M : Matrix m n ℂ) (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex raised) :
    elevate degree raised axes (fun _ => M) i = M := by
  simp only [elevate, ← Finset.sum_smul, tensorEntry_row_sum, one_smul]

theorem elevate_sub (C D : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix m n ℂ)
    (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex raised) :
    elevate degree raised axes (fun j => C j - D j) i =
      elevate degree raised axes C i - elevate degree raised axes D i := by
  simp only [elevate, smul_sub, Finset.sum_sub_distrib]

/-- The matrix polynomial is exactly preserved on all real five-space. -/
theorem matrixValue_elevate (coeff : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix n n ℂ)
    (z : Fin 5 → ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue raised (elevate degree raised axes coeff) z =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue degree coeff z := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue, elevate, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul, tensorEntry_reconstruction]

/-- Positivity of an existing coefficient family is preserved by convex elevation. -/
theorem elevate_posSemidef (coeff : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix n n ℂ)
    (hcoeff : ∀ j, (coeff j).PosSemidef) (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex raised) :
    (elevate degree raised axes coeff i).PosSemidef :=
  Matrix.posSemidef_sum _ fun j _ =>
    (hcoeff j).smul (tensorEntry_nonneg degree raised axes i j)

/-- Residuals commute with elevation, including the unchanged actual reference metric. -/
theorem elevate_lower_residual (coeff : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix n n ℂ)
    (M : Matrix n n ℂ) (a : ℝ) (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex raised) :
    elevate degree raised axes (fun j => coeff j - a • M) i =
      elevate degree raised axes coeff i - a • M := by
  rw [elevate_sub, elevate_const]

theorem elevate_upper_residual (coeff : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix n n ℂ)
    (M : Matrix n n ℂ) (a : ℝ) (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex raised) :
    elevate degree raised axes (fun j => a • M - coeff j) i =
      a • M - elevate degree raised axes coeff i := by
  rw [elevate_sub, elevate_const]

#print axioms raiseTwoToThree
#print axioms raiseFourToSix
#print axioms raiseFourToNine
#print axioms tensorEntry_reconstruction
#print axioms matrixValue_elevate
#print axioms elevate_posSemidef
#print axioms elevate_lower_residual

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeElevation
