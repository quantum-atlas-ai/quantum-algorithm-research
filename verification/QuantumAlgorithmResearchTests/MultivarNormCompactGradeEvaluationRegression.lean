import QuantumAlgorithmResearch.MultivarNorm.CompactGradeEvaluation
open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.PolyTransform26.ResidualCert

/-! Actual stored numerical grade output, singular nonreal metric, and shared input precision. -/
namespace Tests.MultivarNormCompactGradeEvaluation
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example : ∀ (k r n D : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (G : GaussianRationalTable r)
    (Q : Matrix (Fin n) (Fin r) ℂ),
  compactTailDecode G=Qᴴ*Q →
  (∀ w : List (Fin k), w.length=D → matrixWord (fun j : Fin k => compactTailDecode A[j]) w=0) →
  ∀ (ε : ℚ), 0 < ε →
  let plan := compactGradeEvalPlan v A G D ε
  0 < plan.tolerance ∧
  ∀ s : Fin D,
  let us := (compactGradeTables v A G D)[s]
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (compactMetricUnitFrame Q G us) ∧
  (compactMetricUnitFrame Q G us).toEuclideanLin.range=
    responseGrade (compactResponse Q (compactTailVector v) (fun j : Fin k => compactTailDecode A[j])) s ∧
  (∀ i : {i : Fin r // (compactMetricMask G us)[i]=true},
    let δ := (compactMetricPair G us[i.val] us[i.val]).re
    0 < δ ∧ rationalSqrtPrecision δ (ε/2) ≤ ((ε/2).den*δ.den).log2+1) ∧
  ∀ Qhat : Vector (CompactMetricVector r) n,
    ‖compactMetricInputDecode Qhat-Q‖ ≤ (plan.tolerance : ℝ) →
    ‖compactMetricFrameDecode (compactMetricMask G us) (compactGradeEvaluate plan Qhat)[s]-
      compactMetricUnitFrame Q G us‖ ≤ (ε : ℝ) := compact_grade_evaluation

def sampleG : GaussianRationalTable 2 :=
  gaussianRationalTable !![1,(⟨0,1⟩ : GaussianRational);⟨0,-1⟩,1]
def sampleColumns : Vector (CompactMetricVector 2) 3 := #v[#v[1,0],#v[0,1],#v[1,1]]

noncomputable def sampleQ : Matrix (Fin 1) (Fin 2) ℂ := fun _ => ![1,Complex.I]

theorem sample_metric : compactTailDecode sampleG=sampleQᴴ*sampleQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [sampleG,sampleQ,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix,
      gaussianRationalTable,gaussianRationalEmbed,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_succ,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

def sampleV : CompactMetricVector 2 := #v[0,1]
def sampleA : Vector (GaussianRationalTable 2) 1 :=
  #v[gaussianRationalTable !![0,1;0,0]]

example : compactGradeTables sampleV sampleA sampleG 2=
    #v[#v[#v[0,0],#v[(⟨0,-1⟩ : GaussianRational),1]],#v[#v[1,0],#v[0,0]]] := by decide +kernel

example : compactMetricMask sampleG (compactGradeTables sampleV sampleA sampleG 2)[(0 : Fin 2)]=
    #v[false,false] := by decide +kernel

example : compactMetricMask sampleG (compactGradeTables sampleV sampleA sampleG 2)[(1 : Fin 2)]=
    #v[true,false] := by decide +kernel

theorem sample_A_decode (j : Fin 1) : compactTailDecode sampleA[j]=
    (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i l
  fin_cases j
  fin_cases i <;> fin_cases l <;> apply Complex.ext <;>
    norm_num [sampleA,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix,
      gaussianRationalTable,gaussianRationalEmbed,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

theorem sample_nilpotent : ∀ w : List (Fin 1), w.length=2 →
    matrixWord (fun j : Fin 1 => compactTailDecode sampleA[j]) w=0 := by
  have hmul (j k : Fin 1) : compactTailDecode sampleA[j]*compactTailDecode sampleA[k]=0 := by
    rw [sample_A_decode j,sample_A_decode k]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]
  intro w hw
  cases w with
  | nil => simp at hw
  | cons j w =>
    cases w with
    | nil => simp at hw
    | cons k w =>
      rw [matrixWord,matrixWord,← Matrix.mul_assoc,hmul,Matrix.zero_mul]

def samplePlan : CompactGradeEvalPlan 2 2 := compactGradeEvalPlan sampleV sampleA sampleG 2 (1/4)
def sampleQhat : Vector (CompactMetricVector 2) 1 := #v[#v[(⟨31/32,0⟩ : GaussianRational),(⟨0,1⟩ : GaussianRational)]]

example : samplePlan.coefficients=
    #v[#v[#v[0,0],#v[0,0]],#v[#v[(⟨16/17,0⟩ : GaussianRational),0],#v[0,0]]] := by decide +kernel
example : samplePlan.tolerance=17/264 := by decide +kernel
example : compactGradeEvaluate samplePlan sampleQhat=
    #v[#v[#v[0,0]],#v[#v[(⟨31/34,0⟩ : GaussianRational),0]]] := by decide +kernel

example : rationalSqrtPrecision (1/2^80) (1/2^40)=121 := by decide +kernel

-- The supplied Q table has a genuine nonzero error; the full theorem pays for it.
theorem sample_input_difference : compactMetricInputDecode sampleQhat-sampleQ=
    (!![(-1/32 : ℂ),0] : Matrix (Fin 1) (Fin 2) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  · change gaussianRationalEmbed (⟨31/32,0⟩ : GaussianRational) - 1 = -1/32
    apply Complex.ext <;> norm_num [gaussianRationalEmbed, QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · change gaussianRationalEmbed (⟨0,1⟩ : GaussianRational) - Complex.I = 0
    apply Complex.ext <;> norm_num [gaussianRationalEmbed]

theorem sample_input_bound : ‖compactMetricInputDecode sampleQhat-sampleQ‖ ≤ (samplePlan.tolerance : ℝ) := by
  rw [sample_input_difference]
  apply (compact_eval_rectangular_norm_le_sum _).trans
  have ht : samplePlan.tolerance=17/264 := by decide +kernel
  rw [ht]
  norm_num [Fin.sum_univ_succ,Complex.norm_div]

example : compactMetricInputDecode sampleQhat ≠ sampleQ := by
  intro h
  have he := sample_input_difference
  rw [h,sub_self] at he
  have hh := congrFun (congrFun he (0 : Fin 1)) (0 : Fin 2)
  norm_num at hh

example (s : Fin 2) :
    let us := (compactGradeTables sampleV sampleA sampleG 2)[s]
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (compactMetricUnitFrame sampleQ sampleG us) ∧
    (compactMetricUnitFrame sampleQ sampleG us).toEuclideanLin.range=
      responseGrade (compactResponse sampleQ (compactTailVector sampleV)
        (fun j : Fin 1 => compactTailDecode sampleA[j])) s ∧
    ‖compactMetricFrameDecode (compactMetricMask sampleG us) (compactGradeEvaluate samplePlan sampleQhat)[s]-
      compactMetricUnitFrame sampleQ sampleG us‖ ≤ (1/4 : ℝ) := by
  have h := (compact_grade_evaluation 1 2 1 2 sampleV sampleA sampleG sampleQ
    sample_metric sample_nilpotent (1/4) (by norm_num)).2 s
  refine ⟨h.1,h.2.1,?_⟩
  simpa only [samplePlan,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    h.2.2.2 sampleQhat sample_input_bound

example {k r n : ℕ} (v : CompactMetricVector r) (A : Vector (GaussianRationalTable r) k)
    (G : GaussianRationalTable r) (ε : ℚ) (Qhat : Vector (CompactMetricVector r) n) :
    compactGradeEvaluate (compactGradeEvalPlan v A G 0 ε) Qhat=#v[] := by
  apply Vector.ext
  intro i hi
  omega

example {k r : ℕ} (v : CompactMetricVector r) (A : Vector (GaussianRationalTable r) k)
    (G : GaussianRationalTable r) (ε : ℚ) :
    (compactGradeEvalPlan v A G 0 ε).tolerance=ε/2 := by
  simp [compactGradeEvalPlan,compactMetricCoordinateGuard]

#print axioms compact_grade_evaluation
end Tests.MultivarNormCompactGradeEvaluation
