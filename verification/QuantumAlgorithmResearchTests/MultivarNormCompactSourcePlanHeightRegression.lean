import QuantumAlgorithmResearch.MultivarNorm.CompactSourcePlanHeight
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! Complete source-plan contract with actual nontrivial normalized fields and shared tolerances. -/
namespace Tests.MultivarNormCompactSourcePlanHeight
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped ComplexOrder

example : ∀ (k r b D : ℕ) (v : CompactMetricVector r) (A : Vector (GaussianRationalTable r) k)
    (T : GaussianRationalTable (b*r)) (B : ℕ) (ε : ℚ),
  2 ≤ B → (compactTailDecode T).PosSemidef →
  (∀ i j : Fin (b*r), compactGaussianHeight T[i][j] ≤ B) →
  (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
  (∀ t : Fin k, ∀ i j : Fin r, compactGaussianHeight A[t][i][j] ≤ B) → 0 < ε →
  let P := compactGradeEvalPlan v A (compactCertificateTraceMetric b r T) D ε
  let κ := ∑ s : Fin D, compactMetricCoordinateGuard P.coefficients[s]
  (∀ s : Fin D, ∀ i j : Fin r,
    compactGaussianHeight P.coefficients[s][i][j] ≤ 2^(compactSourcePlanCoefficientExponent b k r D B ε) ∧
    (compactGaussianHeight P.coefficients[s][i][j]).size ≤ compactSourcePlanCoefficientExponent b k r D B ε+1) ∧
  (compactRationalHeight κ ≤ 2^(compactSourcePlanGuardExponent b k r D B ε) ∧
    (compactRationalHeight κ).size ≤ compactSourcePlanGuardExponent b k r D B ε+1) ∧
  (0 < P.tolerance ∧ compactRationalHeight P.tolerance ≤ 2^(compactSourcePlanToleranceExponent b k r D B ε) ∧
    (compactRationalHeight P.tolerance).size ≤ compactSourcePlanToleranceExponent b k r D B ε+1) := compact_source_plan_height

def realT : GaussianRationalTable 1 := gaussianRationalTable 1
def halfV : CompactMetricVector 1 := #v[⟨1/2,0⟩]
def realG := compactCertificateTraceMetric 1 1 realT
def samplePlan := compactGradeEvalPlan halfV (#v[] : Vector (GaussianRationalTable 1) 0) realG 1 (1/4)

theorem real_psd : (compactTailDecode realT).PosSemidef := by
  have he : compactTailDecode realT=1 := by
    ext i j
    simp [realT,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix,gaussianRationalTable,Matrix.one_apply]
    exact Subsingleton.elim _ _
  rw [he]
  exact Matrix.PosSemidef.one

example : rationalSqrtUpper (1/16) (rationalSqrtPrecision (1/16) ((1/4)/2))=65/256 := by decide +kernel
example : samplePlan.coefficients=#v[#v[#v[(⟨64/65,0⟩ : GaussianRational)]]] := by decide +kernel
example : compactMetricCoordinateGuard samplePlan.coefficients[0]=64/65 := by decide +kernel
example : samplePlan.tolerance=65/1032 := by decide +kernel
example : compactRationalHeight samplePlan.tolerance=1032 := by decide +kernel
example : (compactRationalHeight samplePlan.tolerance).size=11 := by decide +kernel

example : compactGaussianHeight samplePlan.coefficients[0][0][0] ≤ 2^(compactSourcePlanCoefficientExponent 1 0 1 1 2 (1/4)) ∧
    (compactGaussianHeight samplePlan.coefficients[0][0][0]).size ≤ compactSourcePlanCoefficientExponent 1 0 1 1 2 (1/4)+1 :=
  (compact_source_plan_height 0 1 1 1 halfV #v[] realT 2 (1/4) (by omega) real_psd
    (by decide +kernel) (by decide +kernel) (by intro t; exact Fin.elim0 t) (by norm_num)).1 0 0 0

example : 0 < samplePlan.tolerance ∧
    compactRationalHeight samplePlan.tolerance ≤ 2^(compactSourcePlanToleranceExponent 1 0 1 1 2 (1/4)) ∧
    (compactRationalHeight samplePlan.tolerance).size ≤ compactSourcePlanToleranceExponent 1 0 1 1 2 (1/4)+1 :=
  (compact_source_plan_height 0 1 1 1 halfV #v[] realT 2 (1/4) (by omega) real_psd
    (by decide +kernel) (by decide +kernel) (by intro t; exact Fin.elim0 t) (by norm_num)).2.2

def sampleT : GaussianRationalTable 2 := gaussianRationalTable !![1,(⟨0,1⟩ : GaussianRational);⟨0,-1⟩,1]
def sampleV : CompactMetricVector 2 := #v[1,1]
noncomputable def sampleQ : Matrix (Fin 1) (Fin 2) ℂ := fun _ => ![1,Complex.I]
def singularPlan := compactGradeEvalPlan sampleV (#v[] : Vector (GaussianRationalTable 2) 0)
  (compactCertificateTraceMetric 1 2 sampleT) 1 (1/4)

theorem sample_metric : compactTailDecode sampleT=sampleQᴴ*sampleQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [sampleT,sampleQ,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix,
      gaussianRationalTable,gaussianRationalEmbed,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_succ,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

theorem sample_psd : (compactTailDecode sampleT).PosSemidef := by
  rw [sample_metric]
  exact Matrix.posSemidef_conjTranspose_mul_self sampleQ

example : singularPlan.coefficients=#v[#v[#v[(⟨16/23,0⟩ : GaussianRational),⟨16/23,0⟩],#v[0,0]]] := by decide +kernel
example : singularPlan.tolerance=23/440 := by decide +kernel
example : compactRationalHeight (∑ s : Fin 1, compactMetricCoordinateGuard singularPlan.coefficients[s])=32 := by decide +kernel

example : compactRationalHeight (∑ s : Fin 1, compactMetricCoordinateGuard singularPlan.coefficients[s]) ≤
      2^(compactSourcePlanGuardExponent 1 0 2 1 2 (1/4)) ∧
    (compactRationalHeight (∑ s : Fin 1, compactMetricCoordinateGuard singularPlan.coefficients[s])).size ≤
      compactSourcePlanGuardExponent 1 0 2 1 2 (1/4)+1 :=
  (compact_source_plan_height 0 2 1 1 sampleV #v[] sampleT 2 (1/4) (by omega) sample_psd
    (by decide +kernel) (by decide +kernel) (by intro t; exact Fin.elim0 t) (by norm_num)).2.1

example : (compactGradeEvalPlan halfV (#v[] : Vector (GaussianRationalTable 1) 0) realG 0 (1/4)).coefficients=#v[] := by decide +kernel
example : (compactGradeEvalPlan halfV (#v[] : Vector (GaussianRationalTable 1) 0) realG 0 (1/4)).tolerance=1/8 := by decide +kernel

example : 0 < (compactGradeEvalPlan halfV (#v[] : Vector (GaussianRationalTable 1) 0) realG 0 (1/4)).tolerance ∧
    compactRationalHeight (compactGradeEvalPlan halfV (#v[] : Vector (GaussianRationalTable 1) 0) realG 0 (1/4)).tolerance ≤
      2^(compactSourcePlanToleranceExponent 1 0 1 0 2 (1/4)) ∧
    (compactRationalHeight (compactGradeEvalPlan halfV (#v[] : Vector (GaussianRationalTable 1) 0) realG 0 (1/4)).tolerance).size ≤
      compactSourcePlanToleranceExponent 1 0 1 0 2 (1/4)+1 :=
  (compact_source_plan_height 0 1 1 0 halfV #v[] realT 2 (1/4) (by omega) real_psd
    (by decide +kernel) (by decide +kernel) (by intro t; exact Fin.elim0 t) (by norm_num)).2.2

example : (compactGradeEvalPlan (#v[1] : CompactMetricVector 1) (#v[] : Vector (GaussianRationalTable 1) 0)
    (compactCertificateTraceMetric 0 1 (#v[] : GaussianRationalTable 0)) 1 (1/4)).coefficients=#v[#v[#v[0]]] := by decide +kernel

#print axioms compact_source_plan_height
end Tests.MultivarNormCompactSourcePlanHeight
