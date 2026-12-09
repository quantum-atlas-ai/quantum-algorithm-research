import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeFiniteReduction
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner


/-!
# Hermitian and real-gauge structure of every complete cube coefficient

The nine exact source pieces have real representatives in the existing fixed
row and column gauges. Their full complex cross products therefore give real
gauged coefficient matrices, and symmetric real coefficient weights prove
Hermiticity before any positivity estimate. Both canonical finite residual
families, including selective tensor elevation, retain these properties.
The gauge preserves arbitrary complex quadratic inputs. No coefficient PSD
or quantitative source bound is assumed or proved by this structural module.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCoefficientStructure
open ThreeLevelInvariant ThreeLevelFullCubeGram
open ThreeLevelFullCubeElevation ThreeLevelFullCubeFiniteReduction
open ThreeLevelRealStructure ThreeLevelFastRealGauge ThreeLevelFullCubeBernstein
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
noncomputable section

theorem gainPairCoefficient_swap (a b : Fin 3) (j : ℕ) :
    gainPairCoefficient a b j = gainPairCoefficient b a j := by
  fin_cases a <;> fin_cases b <;> rfl

theorem plainPairCoefficient_swap (a b : Fin 3) (j : ℕ) :
    plainPairCoefficient a b j = plainPairCoefficient b a j := by
  fin_cases a <;> fin_cases b <;> rfl

theorem axisPairCoefficient_swap (i : Fin 5) (a b : Fin 3) (j : ℕ) :
    axisPairCoefficient i a b j = axisPairCoefficient i b a j := by
  unfold axisPairCoefficient
  split_ifs
  · exact gainPairCoefficient_swap a b j
  · exact plainPairCoefficient_swap a b j

theorem coefficientWeight_swap (t u : Fin 9) (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) :
    coefficientWeight t u index = coefficientWeight u t index := by
  apply Finset.prod_congr rfl
  intro i _
  exact axisPairCoefficient_swap i (axisKind t i) (axisKind u i) (index i)

theorem gramCoefficient_isHermitian {m n : Type*} [Fintype m]
    (K : Fin 9 → Matrix m n ℂ) (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) :
    (gramCoefficient K index).IsHermitian := by
  change (gramCoefficient K index)ᴴ = gramCoefficient K index
  simp only [gramCoefficient, Fintype.sum_prod_type, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  rw [coefficientWeight_swap]

theorem cubeCoefficient_isHermitian (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) :
    (cubeCoefficient σ index).IsHermitian :=
  gramCoefficient_isHermitian (sourcePiece σ) index

theorem cubeGram_isHermitian (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) :
    (cubeGram σ z).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self (cubeStack σ z)

theorem phased_rotated_block_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (k : Fin 6) (a b : Fin 3) :
    IsEntrywiseReal (channelPhase k • rotate
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ a * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ b)) := by
  have he : channelPhase k • rotate
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ a * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ b) =
      rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ a) * phasedSource k * rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ b) := by
    simp only [rotate_mul, phasedSource, Matrix.mul_smul, Matrix.smul_mul]
  rw [he]
  exact isEntrywiseReal_mul _ _
    (isEntrywiseReal_mul _ _ (rotated_spectralProjectors_real σ a) (phasedSource_real k))
    (rotated_spectralProjectors_real σ b)

theorem phased_rotated_edge_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (k : Fin 6) (a b : Fin 3) :
    IsEntrywiseReal (channelPhase k • rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) a b)) := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge, rotate_sub, smul_sub]
  exact isEntrywiseReal_sub _ _
    (phased_rotated_block_real σ k a b) (phased_rotated_block_real σ k b a)

theorem directedBlock_smul (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (k : Fin 6) (a b : Fin 3)
    (c : ℂ) (Y : Operator 4) :
    directedBlock σ k a b (c • Y) = c • directedBlock σ k a b Y := by
  simp only [directedBlock, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem diagonalBlock_smul (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (k : Fin 6) (c : ℂ) (Y : Operator 4) :
    diagonalBlock σ k (c • Y) = c • diagonalBlock σ k Y := by
  simp only [diagonalBlock, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem phased_rotated_directedBlock_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (k : Fin 6) (a b : Fin 3)
    (Y : Operator 4) (hY : IsEntrywiseReal (rotate Y)) :
    IsEntrywiseReal (channelPhase k • rotate (directedBlock σ k a b Y)) := by
  have he : channelPhase k • rotate (directedBlock σ k a b Y) =
      (channelPhase k • rotate
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ a * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ b)) *
        rotate Y - rotate Y * (channelPhase k • rotate
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ b * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ a)) := by
    simp only [directedBlock, rotate_sub, rotate_mul, smul_sub,
      Matrix.smul_mul, Matrix.mul_smul]
  rw [he]
  exact isEntrywiseReal_sub _ _
    (isEntrywiseReal_mul _ _ (phased_rotated_block_real σ k a b) hY)
    (isEntrywiseReal_mul _ _ hY (phased_rotated_block_real σ k b a))

theorem diagonalBlock_eq_sum (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (k : Fin 6) (Y : Operator 4) :
    diagonalBlock σ k Y = ∑ a : Fin 3, directedBlock σ k a a Y := by
  simp only [diagonalBlock, directedBlock, Matrix.sum_mul, Matrix.mul_sum,
    Finset.sum_sub_distrib]

theorem phased_rotated_diagonalBlock_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (k : Fin 6)
    (Y : Operator 4) (hY : IsEntrywiseReal (rotate Y)) :
    IsEntrywiseReal (channelPhase k • rotate (diagonalBlock σ k Y)) := by
  rw [diagonalBlock_eq_sum, rotate_sum, Finset.smul_sum]
  exact isEntrywiseReal_sum _ _ fun a _ => phased_rotated_directedBlock_real σ k a a Y hY

theorem phased_rotated_zero_real (k : Fin 6) :
    IsEntrywiseReal (channelPhase k • rotate (0 : Operator 4)) := by
  simp [rotate, IsEntrywiseReal]

/-- Every fixed source piece is real in one and the same existing row and
column gauge; no physical-spacing condition is involved. -/
theorem pieceColumn_gauged_rotated_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (t : Fin 9) (k : Fin 6)
    (j : Fin 15) :
    IsEntrywiseReal (channelPhase k • rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • pieceColumn σ t k j)) := by
  by_cases h0 : j = 0
  · subst j
    have hp : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases 0 = 1 := by norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag]
    fin_cases t <;>
      simp [pieceColumn, hp, phased_rotated_edge_real, phased_rotated_zero_real]
  · by_cases h1 : j = 1
    · subst j
      have hp : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases 1 = 1 := by norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag]
      fin_cases t <;>
        simp [pieceColumn, hp, phased_rotated_edge_real, phased_rotated_zero_real]
    · have hd (a b : Fin 3) :
          IsEntrywiseReal (channelPhase k • rotate
            (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • directedBlock σ k a b (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j))) := by
        rw [← directedBlock_smul]
        exact phased_rotated_directedBlock_real σ k a b
          (gaugedInput j) (gaugedInput_rotated_real j)
      have hdiag : IsEntrywiseReal (channelPhase k • rotate
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • diagonalBlock σ k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j))) := by
        rw [← diagonalBlock_smul]
        exact phased_rotated_diagonalBlock_real σ k
          (gaugedInput j) (gaugedInput_rotated_real j)
      fin_cases t <;>
        simp [pieceColumn, h0, h1, hd, hdiag, phased_rotated_zero_real]

theorem operatorStack_cross_entry {ι κ : Type*}
    (C : Fin 6 → ι → Operator 4) (D : Fin 6 → κ → Operator 4) (i : ι) (j : κ) :
    ((operatorStack C)ᴴ * operatorStack D) i j =
      ∑ k : Fin 6, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (C k i) (D k j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, operatorStack,
    Fintype.sum_prod_type, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum]

theorem phased_operatorStack_cross {ι κ : Type*}
    (C : Fin 6 → ι → Operator 4) (D : Fin 6 → κ → Operator 4) :
    (operatorStack (fun k j => channelPhase k • rotate (C k j)))ᴴ *
        operatorStack (fun k j => channelPhase k • rotate (D k j)) =
      (operatorStack C)ᴴ * operatorStack D := by
  ext i j
  simp only [operatorStack_cross_entry, hsInner_phased_rotate]

theorem gauged_operatorStack_cross
    (C D : Fin 6 → Fin 15 → Operator 4) :
    (operatorStack (fun k j => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • C k j))ᴴ *
        operatorStack (fun k j => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • D k j) =
      (Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ * ((operatorStack C)ᴴ * operatorStack D) *
        Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases := by
  rw [gauged_operatorStack, gauged_operatorStack, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem sourcePiece_cross_eq (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (t u : Fin 9) :
    (sourcePiece σ t)ᴴ * sourcePiece σ u =
      (operatorStack (pieceColumn σ t))ᴴ * operatorStack (pieceColumn σ u) := by
  ext i j
  simp only [sourcePiece, Matrix.mul_apply, Matrix.conjTranspose_apply, operatorStack]
  exact Equiv.sum_comp Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.sourceRows (fun a =>
    star (pieceColumn σ t a.1 i a.2.1 a.2.2) * pieceColumn σ u a.1 j a.2.1 a.2.2)

/-- Even the ordered cross products are real under the same fixed input gauge. -/
theorem sourcePiece_cross_gauge_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (t u : Fin 9) :
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      ((sourcePiece σ t)ᴴ * sourcePiece σ u) * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) := by
  have hC : IsEntrywiseReal (operatorStack (fun k j =>
      channelPhase k • rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • pieceColumn σ t k j))) := by
    intro row col
    exact pieceColumn_gauged_rotated_real σ t row.1 col row.2.1 row.2.2
  have hD : IsEntrywiseReal (operatorStack (fun k j =>
      channelPhase k • rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • pieceColumn σ u k j))) := by
    intro row col
    exact pieceColumn_gauged_rotated_real σ u row.1 col row.2.1 row.2.2
  have h := isEntrywiseReal_mul _ _ (isEntrywiseReal_conjTranspose _ hC) hD
  rw [phased_operatorStack_cross, gauged_operatorStack_cross] at h
  rw [sourcePiece_cross_eq]
  exact h

theorem cubeCoefficient_gauge_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) :
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      cubeCoefficient σ index * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) := by
  unfold cubeCoefficient gramCoefficient
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  apply isEntrywiseReal_sum
  intro tu _
  exact isEntrywiseReal_smul (coefficientWeight tu.1 tu.2 index) _
    (sourcePiece_cross_gauge_real σ tu.1 tu.2)

theorem cubeGram_gauge_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) :
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      cubeGram σ z * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) := by
  rw [cubeGram_eq_sum_products]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  apply isEntrywiseReal_sum
  intro tu _
  exact isEntrywiseReal_smul (sourceWeight tu.1 z * sourceWeight tu.2 z) _
    (sourcePiece_cross_gauge_real σ tu.1 tu.2)


/-- The actual reference metric remains Hermitian before any finite estimate. -/
theorem cornerMetric_isHermitian : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric.IsHermitian := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.cornerMetric_eq_maskedGram]
  apply Matrix.IsHermitian.add
  · apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.populationMask, isSelfAdjoint_iff]
  · exact Matrix.isHermitian_conjTranspose_mul_self Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fastInput

/-- The original fixed metric has a real representative in the same existing gauge. -/
theorem cornerMetric_gauge_real :
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) := by
  intro i j
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.metricReal, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.metricImag, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag]


/-- Every real tensor elevation preserves Hermiticity, without a sign premise. -/
theorem elevate_isHermitian {n : Type*} (degree raised : Fin 5 → ℕ)
    (axes : ∀ k, AxisElevation (degree k) (raised k))
    (C : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix n n ℂ)
    (hC : ∀ j, (C j).IsHermitian) (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex raised) :
    (elevate degree raised axes C i).IsHermitian := by
  unfold elevate
  exact isSelfAdjoint_sum _ fun j _ =>
    (hC j).smul (IsSelfAdjoint.all (tensorEntry degree raised axes i j))

theorem elevate_gauge_real (degree raised : Fin 5 → ℕ)
    (axes : ∀ k, AxisElevation (degree k) (raised k))
    (C : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix (Fin 15) (Fin 15) ℂ)
    (hC : ∀ j, IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ * C j * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases))
    (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex raised) :
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      elevate degree raised axes C i * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) := by
  unfold elevate
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact isEntrywiseReal_sum _ _ fun j _ =>
    isEntrywiseReal_smul (tensorEntry degree raised axes i j) _ (hC j)

/-- All canonical lower residual occurrences have the full complex Hermitian shape. -/
theorem lowerCoefficient_isHermitian (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m : ℝ)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex (lowerDegree σ)) :
    (lowerCoefficient σ m index).IsHermitian :=
  elevate_isHermitian gramDegree (lowerDegree σ) (patternElevation (lowerPattern σ))
    (fun i => cubeCoefficient σ i - m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric)
    (fun i => (cubeCoefficient_isHermitian σ i).sub
      (cornerMetric_isHermitian.smul (IsSelfAdjoint.all m))) index

theorem upperCoefficient_isHermitian (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (B : ℝ)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) :
    (upperCoefficient σ B index).IsHermitian :=
  (cornerMetric_isHermitian.smul (IsSelfAdjoint.all B)).sub (cubeCoefficient_isHermitian σ index)

theorem lowerCoefficient_gauge_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m : ℝ)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex (lowerDegree σ)) :
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      lowerCoefficient σ m index * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) := by
  unfold lowerCoefficient
  apply elevate_gauge_real
  intro i
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact isEntrywiseReal_sub _ _ (cubeCoefficient_gauge_real σ i)
    (isEntrywiseReal_smul m _ cornerMetric_gauge_real)

theorem upperCoefficient_gauge_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (B : ℝ)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) :
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      upperCoefficient σ B index * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) := by
  change IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
    (B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - cubeCoefficient σ index) * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact isEntrywiseReal_sub _ _ (isEntrywiseReal_smul B _ cornerMetric_gauge_real)
    (cubeCoefficient_gauge_real σ index)

/-- The fixed coordinate gauge acts on every complex vector, with no real-input restriction. -/
theorem quadratic_fixedGauge (M : Matrix (Fin 15) (Fin 15) ℂ) (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ * M * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) u =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic M (Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases *ᵥ u) := by
  unfold Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star]

theorem quadratic_fixedGauge_inverse (M : Matrix (Fin 15) (Fin 15) ℂ)
    (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ * M * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)
      (fun j => star (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j) * u j) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic M u := by
  rw [quadratic_fixedGauge]
  have h : Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases *ᵥ (fun j => star (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j) * u j) = u := by
    funext j
    simp only [Matrix.mulVec_diagonal, ← mul_assoc, phases_mul_star, one_mul]
  rw [h]

#print axioms gramCoefficient_isHermitian
#print axioms cubeCoefficient_isHermitian
#print axioms cubeGram_isHermitian
#print axioms pieceColumn_gauged_rotated_real
#print axioms sourcePiece_cross_gauge_real
#print axioms cubeCoefficient_gauge_real
#print axioms cubeGram_gauge_real
#print axioms cornerMetric_isHermitian
#print axioms cornerMetric_gauge_real
#print axioms lowerCoefficient_isHermitian
#print axioms upperCoefficient_isHermitian
#print axioms lowerCoefficient_gauge_real
#print axioms upperCoefficient_gauge_real
#print axioms quadratic_fixedGauge_inverse
end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCoefficientStructure
