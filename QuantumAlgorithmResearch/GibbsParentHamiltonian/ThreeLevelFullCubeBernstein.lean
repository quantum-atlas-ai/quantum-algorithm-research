import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeGram
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner


/-!
# Constructive Bernstein reconstruction of the complete five-variable Gram

Nine fixed complex source matrices reconstruct the actual 96-by-15 source.
Their 81 ordered Gram products admit an explicit tensor Bernstein expansion.
The source degree is `(2,2,1,1,1)` with 72 coefficients, and the Gram degree is
`(4,4,2,2,2)` with 675 coefficients. Both identities hold on all real five-space
and retain the full original complex matrices for every spectral permutation.
This module proves reconstruction, not positivity of the coefficient family.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeBernstein
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant
open ThreeLevelFullCubeGram
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
noncomputable section

def directedBlock (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (k : Fin 6) (a b : Fin 3) (Y : Operator 4) : Operator 4 :=
  (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ a * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ b) * Y -
    Y * (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ b * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ a)

def diagonalBlock (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (k : Fin 6) (Y : Operator 4) : Operator 4 :=
  (∑ j : Fin 3, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ j * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ j) * Y -
    Y * (∑ j : Fin 3, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ j * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ j)

/-- Independent seven-block specification: the right leg reverses each block. -/
theorem seven_blocks (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) (k : Fin 6) (Y : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource σ z k Y = diagonalBlock σ k Y +
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstGain z : ℂ) • directedBlock σ k 0 1 Y +
      ((z 0 : ℂ) * (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstGain z : ℂ)) • directedBlock σ k 1 0 Y +
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondGain z : ℂ) • directedBlock σ k 1 2 Y +
      ((z 1 : ℂ) * (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondGain z : ℂ)) • directedBlock σ k 2 1 Y +
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.farGain z : ℂ) • directedBlock σ k 0 2 Y +
      ((z 0 : ℂ) * (z 1 : ℂ) * (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.farGain z : ℂ)) • directedBlock σ k 2 0 Y := by
  simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.fastSource, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.sharpWeights, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.flatWeights, diagonalBlock,
    directedBlock, Fin.sum_univ_succ, Matrix.add_mul, Matrix.mul_add,
    smul_sub]
  abel


/-- Nine real polynomial weights in the fixed variable order `(A,G,p,q,v)`. -/
def sourceWeight (t : Fin 9) (z : Fin 5 → ℝ) : ℝ :=
  ![1, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstGain z, z 0 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstGain z,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondGain z, z 1 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondGain z,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.farGain z, z 0 * z 1 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.farGain z,
    z 1 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondGain z * z 4, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstGain z * z 4] t

/-- Fixed source pieces retain both population columns and all thirteen
complex fast columns. Only the real polynomial weights vary. -/
def pieceColumn (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (t : Fin 9) (k : Fin 6) (j : Fin 15) : Operator 4 :=
  if j = 0 then
    ![Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 1, 0, 0, 0, 0, 0, 0,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 2, 0] t
  else if j = 1 then
    ![Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 1 2, 0, 0, 0, 0, 0, 0, 0,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 2] t
  else
    ![diagonalBlock σ k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j),
      directedBlock σ k 0 1 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j),
      directedBlock σ k 1 0 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j),
      directedBlock σ k 1 2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j),
      directedBlock σ k 2 1 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j),
      directedBlock σ k 0 2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j),
      directedBlock σ k 2 0 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j), 0, 0] t

def sourcePiece (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (t : Fin 9) : Matrix (Fin 96) (Fin 15) ℂ :=
  fun a j => pieceColumn σ t (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a)

theorem cubeColumn_eq_sum (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) (k : Fin 6) (j : Fin 15) :
    cubeColumn σ z k j = ∑ t : Fin 9, (sourceWeight t z : ℂ) • pieceColumn σ t k j := by
  by_cases h0 : j = 0
  · subst j
    simp [cubeColumn, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstColumn, sourceWeight, pieceColumn,
      Fin.sum_univ_succ, ← Complex.ofReal_mul]
  · by_cases h1 : j = 1
    · subst j
      simp [cubeColumn, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondColumn, sourceWeight, pieceColumn,
        Fin.sum_univ_succ, ← Complex.ofReal_mul]
    · rw [cubeColumn, ite_eq_right h0, ite_eq_right h1, seven_blocks]
      simp [sourceWeight, pieceColumn, h0, h1,
        Fin.sum_univ_succ, ← Complex.ofReal_mul, add_assoc]

/-- Exact nine-term expansion of the entire complex source matrix. -/
theorem cubeStack_eq_sum (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) :
    cubeStack σ z = ∑ t : Fin 9, sourceWeight t z • sourcePiece σ t := by
  ext a j
  simp only [cubeStack, Matrix.sum_apply, Matrix.smul_apply, sourcePiece, Complex.real_smul]
  have h := congrArg (fun X : Operator 4 => X (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a))
    (cubeColumn_eq_sum σ z (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) j)
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h


def sourceDegree : Fin 5 → ℕ := ![2,2,1,1,1]

def gramDegree : Fin 5 → ℕ := ![4,4,2,2,2]

def axisKind (t : Fin 9) : Fin 5 → Fin 3 :=
  ![![0,0,0,0,0], ![1,0,1,0,0], ![2,0,1,0,0], ![0,1,0,1,0],
    ![0,2,0,1,0], ![1,1,1,1,1], ![2,2,1,1,1], ![0,2,0,1,1],
    ![1,0,1,0,1]] t

def gainFactor (a : Fin 3) (x : ℝ) : ℝ := ![1,(3-x)/2,x*((3-x)/2)] a

def plainFactor (a : Fin 3) (x : ℝ) : ℝ := ![1,x,0] a

def axisFactor (i : Fin 5) (a : Fin 3) (x : ℝ) : ℝ :=
  if i.val < 2 then gainFactor a x else plainFactor a x

theorem sourceWeight_factorization (t : Fin 9) (z : Fin 5 → ℝ) :
    sourceWeight t z = ∏ i, axisFactor i (axisKind t i) (z i) := by
  fin_cases t <;>
    simp [sourceWeight, axisKind, axisFactor, gainFactor, plainFactor,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.firstGain, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.secondGain, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.farGain, Fin.prod_univ_succ] <;> ring

def gainPairCoefficient (a b : Fin 3) (j : ℕ) : ℝ :=
  let x : ℝ := j
  !![1, (12-x)/8, x*(10-x)/24;
    (12-x)/8, (x^2-19*x+108)/48, (x^3-15*x^2+68*x)/96;
    x*(10-x)/24, (x^3-15*x^2+68*x)/96,
      x*(x-1)*(x^2-11*x+36)/96] a b

def plainPairCoefficient (a b : Fin 3) (j : ℕ) : ℝ :=
  let x : ℝ := j
  !![1,x/2,0; x/2,x*(x-1)/2,0; 0,0,0] a b

theorem gainPair_reconstruction (a b : Fin 3) (x : ℝ) :
    (∑ j : Fin 5, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 4 j x * gainPairCoefficient a b j) =
      gainFactor a x * gainFactor b x := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight, gainPairCoefficient, gainFactor,
      Fin.sum_univ_succ, Nat.choose] <;> ring

theorem plainPair_reconstruction (a b : Fin 3) (x : ℝ) :
    (∑ j : Fin 3, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 2 j x * plainPairCoefficient a b j) =
      plainFactor a x * plainFactor b x := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight, plainPairCoefficient, plainFactor,
      Fin.sum_univ_succ, Nat.choose] <;> ring

def axisPairCoefficient (i : Fin 5) (a b : Fin 3) (j : ℕ) : ℝ :=
  if i.val < 2 then gainPairCoefficient a b j else plainPairCoefficient a b j

theorem axisPair_reconstruction (i : Fin 5) (a b : Fin 3) (x : ℝ) :
    (∑ j : Fin (gramDegree i+1),
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight (gramDegree i) j x * axisPairCoefficient i a b j) =
      axisFactor i a x * axisFactor i b x := by
  fin_cases i <;> first
    | exact gainPair_reconstruction a b x
    | exact plainPair_reconstruction a b x

def coefficientWeight (t u : Fin 9) (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) : ℝ :=
  ∏ i, axisPairCoefficient i (axisKind t i) (axisKind u i) (index i)

theorem coefficientWeight_reconstruction (t u : Fin 9) (z : Fin 5 → ℝ) :
    (∑ index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight gramDegree index z * coefficientWeight t u index) =
      sourceWeight t z * sourceWeight u z := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight, coefficientWeight, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ i, ∑ j : Fin (gramDegree i+1), Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight (gramDegree i) j (z i) *
        axisPairCoefficient i (axisKind t i) (axisKind u i) j :=
      (Fintype.prod_sum (fun (i : Fin 5) (j : Fin (gramDegree i+1)) =>
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight (gramDegree i) j (z i) *
          axisPairCoefficient i (axisKind t i) (axisKind u i) j)).symm
    _ = _ := by
      simp only [axisPair_reconstruction, Finset.prod_mul_distrib,
        ← sourceWeight_factorization]


def sourceGainCoefficient (a : Fin 3) (j : ℕ) : ℝ :=
  let x : ℝ := j
  ![1,(6-x)/4,x*(4-x)/4] a

def sourcePlainCoefficient (a : Fin 3) (j : ℕ) : ℝ := ![1,(j : ℝ),0] a

theorem sourceGain_reconstruction (a : Fin 3) (x : ℝ) :
    (∑ j : Fin 3, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 2 j x * sourceGainCoefficient a j) =
      gainFactor a x := by
  fin_cases a <;>
    norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight, sourceGainCoefficient, gainFactor,
      Fin.sum_univ_succ, Nat.choose] <;> ring

theorem sourcePlain_reconstruction (a : Fin 3) (x : ℝ) :
    (∑ j : Fin 2, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 1 j x * sourcePlainCoefficient a j) =
      plainFactor a x := by
  fin_cases a <;>
    norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight, sourcePlainCoefficient, plainFactor,
      Fin.sum_univ_succ, Nat.choose]

def axisSourceCoefficient (i : Fin 5) (a : Fin 3) (j : ℕ) : ℝ :=
  if i.val < 2 then sourceGainCoefficient a j else sourcePlainCoefficient a j

theorem axisSource_reconstruction (i : Fin 5) (a : Fin 3) (x : ℝ) :
    (∑ j : Fin (sourceDegree i+1),
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight (sourceDegree i) j x * axisSourceCoefficient i a j) =
      axisFactor i a x := by
  fin_cases i <;> first
    | exact sourceGain_reconstruction a x
    | exact sourcePlain_reconstruction a x

def sourceCoefficientWeight (t : Fin 9) (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex sourceDegree) : ℝ :=
  ∏ i, axisSourceCoefficient i (axisKind t i) (index i)

theorem sourceCoefficientWeight_reconstruction (t : Fin 9) (z : Fin 5 → ℝ) :
    (∑ index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex sourceDegree,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight sourceDegree index z * sourceCoefficientWeight t index) = sourceWeight t z := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight, sourceCoefficientWeight, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ i, ∑ j : Fin (sourceDegree i+1), Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight (sourceDegree i) j (z i) *
        axisSourceCoefficient i (axisKind t i) j :=
      (Fintype.prod_sum (fun (i : Fin 5) (j : Fin (sourceDegree i+1)) =>
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight (sourceDegree i) j (z i) * axisSourceCoefficient i (axisKind t i) j)).symm
    _ = _ := by simp only [axisSource_reconstruction, ← sourceWeight_factorization]

theorem sourceCoefficientIndex_card : Fintype.card (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex sourceDegree) = 72 := by
  classical
  change Fintype.card ((i : Fin 5) → Fin (sourceDegree i + 1)) = 72
  rw [Fintype.card_pi]
  norm_num [sourceDegree, Fin.prod_univ_succ]

theorem gramCoefficientIndex_card : Fintype.card (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) = 675 := by
  classical
  change Fintype.card ((i : Fin 5) → Fin (gramDegree i + 1)) = 675
  rw [Fintype.card_pi]
  norm_num [gramDegree, Fin.prod_univ_succ]

variable {m n : Type*}

def sourceSum (K : Fin 9 → Matrix m n ℂ) (z : Fin 5 → ℝ) : Matrix m n ℂ :=
  ∑ t, sourceWeight t z • K t


def sourceCoefficient (K : Fin 9 → Matrix m n ℂ)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex sourceDegree) : Matrix m n ℂ :=
  ∑ t : Fin 9, sourceCoefficientWeight t index • K t

theorem sourceCoefficient_reconstruction (K : Fin 9 → Matrix m n ℂ) (z : Fin 5 → ℝ) :
    (∑ index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex sourceDegree,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight sourceDegree index z • sourceCoefficient K index) = sourceSum K z := by
  simp only [sourceCoefficient, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sourceCoefficientWeight_reconstruction, sourceSum]

variable [Fintype m]

def gramCoefficient (K : Fin 9 → Matrix m n ℂ)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) : Matrix n n ℂ :=
  ∑ tu : Fin 9 × Fin 9, coefficientWeight tu.1 tu.2 index • ((K tu.1)ᴴ * K tu.2)

theorem sourceSum_gram (K : Fin 9 → Matrix m n ℂ) (z : Fin 5 → ℝ) :
    (sourceSum K z)ᴴ * sourceSum K z =
      ∑ tu : Fin 9 × Fin 9, (sourceWeight tu.1 z * sourceWeight tu.2 z) •
        ((K tu.1)ᴴ * K tu.2) := by
  simp [sourceSum, Fintype.sum_prod_type, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem matrixValue_gramCoefficient (K : Fin 9 → Matrix m n ℂ) (z : Fin 5 → ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue gramDegree (gramCoefficient K) z = (sourceSum K z)ᴴ * sourceSum K z := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue, gramCoefficient, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, coefficientWeight_reconstruction]
  exact (sourceSum_gram K z).symm


/-- Complete rectangular source coefficients, at degree `(2,2,1,1,1)`. -/
def cubeSourceCoefficient (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex sourceDegree) :
    Matrix (Fin 96) (Fin 15) ℂ :=
  sourceCoefficient (sourcePiece σ) index

/-- Complete complex Gram coefficients, at degree `(4,4,2,2,2)`. -/
def cubeCoefficient (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) :
    Matrix (Fin 15) (Fin 15) ℂ :=
  gramCoefficient (sourcePiece σ) index

theorem sourceSum_sourcePiece (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) :
    sourceSum (sourcePiece σ) z = cubeStack σ z :=
  (cubeStack_eq_sum σ z).symm

/-- The 72 coefficient matrices exactly reconstruct all 96-by-15 source entries. -/
theorem sourceCoefficient_cubeStack (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) :
    (∑ index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex sourceDegree,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight sourceDegree index z • cubeSourceCoefficient σ index) = cubeStack σ z := by
  change (∑ index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex sourceDegree,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight sourceDegree index z • sourceCoefficient (sourcePiece σ) index) = _
  rw [sourceCoefficient_reconstruction, sourceSum_sourcePiece]

/-- The 81 ordered products retain every complex Gram cross term. -/
theorem cubeGram_eq_sum_products (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) :
    cubeGram σ z =
      ∑ tu : Fin 9 × Fin 9, (sourceWeight tu.1 z * sourceWeight tu.2 z) •
        ((sourcePiece σ tu.1)ᴴ * sourcePiece σ tu.2) := by
  rw [cubeGram, ← sourceSum_sourcePiece σ z]
  exact sourceSum_gram (sourcePiece σ) z

/-- Constructive complete Bernstein reconstruction on all real five-space.
There is no matrix-reconstruction premise and no positive-semidefinite premise. -/
theorem matrixValue_cubeCoefficient (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue gramDegree (cubeCoefficient σ) z = cubeGram σ z := by
  change Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue gramDegree (gramCoefficient (sourcePiece σ)) z = _
  rw [matrixValue_gramCoefficient, sourceSum_sourcePiece]
  rfl

#print axioms seven_blocks
#print axioms cubeStack_eq_sum
#print axioms sourceCoefficient_cubeStack
#print axioms cubeGram_eq_sum_products
#print axioms matrixValue_cubeCoefficient
end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeBernstein
