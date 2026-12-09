import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelRealStructure
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockInvariantForm


/-!
# The fixed real gauge on the literal fast columns

The exact right-hand phases of the finite certificate are connected to
the actual fifteen input columns and Gaussian gradients. The resulting
Gram congruence preserves arbitrary complex coordinate vectors.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFastRealGauge
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual

open ThreeLevelRealStructure

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

noncomputable section

def gaugedInput (j : Fin 15) : Operator 4 := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j

theorem gaugedInput_rotated_real (j : Fin 15) :
    IsEntrywiseReal (rotate (gaugedInput j)) := by
  intro a b
  rw [gaugedInput, rotate_smul]
  simp only [Matrix.smul_apply, smul_eq_mul, rotate_apply]
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag, localPhase, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.inputMatrixReal, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.inputMatrixImag, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.inputReal, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.inputImag,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.flatIndex, Complex.mul_re, Complex.mul_im]

theorem phases_star_mul (j : Fin 15) : star (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j = 1 := by
  fin_cases j <;> norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag]

theorem phases_mul_star (j : Fin 15) : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j * star (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j) = 1 := by
  rw [mul_comm, phases_star_mul]

theorem gaugedInput_combination_inverse (z : Fin 15 → ℂ) :
    (∑ j, (star (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j) * z j) • gaugedInput j) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination z := by
  simp only [gaugedInput, smul_smul, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination]
  apply Finset.sum_congr rfl
  intro j _
  have h : star (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j) * z j * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j = z j := by
    calc
      _ = (star (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j) * z j := by ring
      _ = z j := by rw [phases_star_mul, one_mul]
  rw [h]

theorem gauged_operatorStack (C : Fin 6 → Fin 15 → Operator 4) :
    operatorStack (fun k j => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • C k j) =
      operatorStack C * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases := by
  ext a j
  simp [operatorStack, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem gauged_operatorStack_gram (C : Fin 6 → Fin 15 → Operator 4) :
    (operatorStack (fun k j => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • C k j))ᴴ *
      operatorStack (fun k j => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • C k j) =
      (Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ * ((operatorStack C)ᴴ*operatorStack C) *
        Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases := by
  rw [gauged_operatorStack, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

def literalGradientStack (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) :
    Matrix (Fin 6 × (Fin 4 × Fin 4)) (Fin 15) ℂ :=
  operatorStack (fun k j => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ E k (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j))

theorem actual_literal_gram_gauge_real (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) :
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      ((literalGradientStack σ E)ᴴ*literalGradientStack σ E) *
        Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) := by
  have h := actualGradient_gram_real σ E gaugedInput gaugedInput_rotated_real
  simp_rw [gaugedInput, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.actualGradient_smul] at h
  rw [gauged_operatorStack_gram] at h
  exact h

#print axioms gaugedInput_rotated_real
#print axioms gaugedInput_combination_inverse
#print axioms gauged_operatorStack_gram
#print axioms actual_literal_gram_gauge_real

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFastRealGauge
