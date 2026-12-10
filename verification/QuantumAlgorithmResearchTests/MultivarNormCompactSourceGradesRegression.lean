import QuantumAlgorithmResearch.MultivarNorm.CompactSourceGrades
open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.PolyTransform26.ResidualCert

/-! Original nonreal T, actual stacking and numerical grade output; no supplied Q or Qhat. -/
namespace Tests.MultivarNormCompactSourceGrades
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator ComplexOrder

example : ∀ (k r b D : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (T : GaussianRationalTable (b*r)),
  (compactTailDecode T).PosSemidef →
  (∀ w : List (Fin k), w.length=D → matrixWord (fun j : Fin k => compactTailDecode A[j]) w=0) →
  ∃ K : Matrix (Fin (b*r)) (Fin (b*r)) ℂ, Kᴴ*K=compactTailDecode T ∧
    ∀ ε : ℚ, 0 < ε → ∀ s : Fin D,
      let G := compactCertificateTraceMetric b r T
      let us := (compactGradeTables v A G D)[s]
      let Q := compactCertificateFactorStack b r K
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (compactMetricUnitFrame Q G us) ∧
      (compactMetricUnitFrame Q G us).toEuclideanLin.range=
        responseGrade (compactResponse Q (compactTailVector v) (fun j : Fin k => compactTailDecode A[j])) s ∧
      ‖compactMetricFrameDecode (compactMetricMask G us) (compactSourceGradeTables b v A T D ε)[s]-
        compactMetricUnitFrame Q G us‖ ≤ (ε : ℝ) := compact_source_grades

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

def sampleV : CompactMetricVector 1 := #v[1]
def sampleA : Vector (GaussianRationalTable 1) 1 := #v[#v[#v[0]]]

example : compactCertificateTraceMetric 2 1 sampleG=#v[#v[2]] := by decide +kernel
example : compactMetricMask (compactCertificateTraceMetric 2 1 sampleG)
    (compactGradeTables sampleV sampleA (compactCertificateTraceMetric 2 1 sampleG) 1)[(0 : Fin 1)]=#v[true] := by decide +kernel

example : compactSourceGradeQhat 2 sampleV sampleA sampleG 1 (1/4)=
    #v[#v[(⟨512/513,0⟩ : GaussianRational)],#v[0],#v[⟨0,512/513⟩],#v[0]] := by decide +kernel

example : compactSourceGradeTables 2 sampleV sampleA sampleG 1 (1/4)=
    #v[#v[#v[(⟨8192/11799,0⟩ : GaussianRational)],#v[0],#v[⟨0,8192/11799⟩],#v[0]]] := by decide +kernel

theorem sample_nilpotent : ∀ w : List (Fin 1), w.length=1 →
    matrixWord (fun j : Fin 1 => compactTailDecode sampleA[j]) w=0 := by
  intro w hw
  have hz (j : Fin 1) : compactTailDecode sampleA[j]=0 := by
    ext i l
    fin_cases j
    fin_cases i
    fin_cases l
    simp [sampleA,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix]
  cases w with
  | nil => simp at hw
  | cons j w => rw [matrixWord,hz,Matrix.zero_mul]

example : ∃ K : Matrix (Fin 2) (Fin 2) ℂ, Kᴴ*K=compactTailDecode sampleG ∧
    ∀ ε : ℚ, 0 < ε →
      let G := compactCertificateTraceMetric 2 1 sampleG
      let us := (compactGradeTables sampleV sampleA G 1)[(0 : Fin 1)]
      let Q := compactCertificateFactorStack 2 1 K
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (compactMetricUnitFrame Q G us) ∧
      (compactMetricUnitFrame Q G us).toEuclideanLin.range=
        responseGrade (compactResponse Q (compactTailVector sampleV)
          (fun j : Fin 1 => compactTailDecode sampleA[j])) 0 ∧
      ‖compactMetricFrameDecode (compactMetricMask G us) (compactSourceGradeTables 2 sampleV sampleA sampleG 1 ε)[(0 : Fin 1)]-
        compactMetricUnitFrame Q G us‖ ≤ (ε : ℝ) := by
  have hp : (compactTailDecode sampleG).PosSemidef := by
    rw [sample_metric]
    exact Matrix.posSemidef_conjTranspose_mul_self sampleQ
  obtain ⟨K,hK,hall⟩ := compact_source_grades 1 1 2 1 sampleV sampleA sampleG hp sample_nilpotent
  exact ⟨K,hK,fun ε hε => hall ε hε 0⟩

example (b : ℕ) {k r : ℕ} (v : CompactMetricVector r) (A : Vector (GaussianRationalTable r) k)
    (T : GaussianRationalTable (b*r)) (ε : ℚ) : compactSourceGradeTables b v A T 0 ε=#v[] := by
  apply Vector.ext
  intro i hi
  omega

example (b r : ℕ) (K : Matrix (Fin (b*r)) (Fin (b*r)) ℂ) :
    compactCertificateFactorStack b r K=
      (certificateStackedFactor (fun m p => K m (finProdFinEquiv p))).submatrix
        (finProdFinEquiv : Fin b × Fin (b*r) ≃ Fin (b*(b*r))).symm id :=
  compact_source_grade_stack_original_factor b r K

example (b r : ℕ) (T : GaussianRationalTable (b*r)) :
    compactCertificateTraceMetric b r T=compactSourceMetric
      (fun p q : Fin b × Fin r => T[finProdFinEquiv p][finProdFinEquiv q]) :=
  compact_source_grade_trace_original_metric b r T

example : compactSourceGradeTables 0 sampleV sampleA (#v[] : GaussianRationalTable 0) 1 (1/4)=
    #v[#v[]] := by decide +kernel

#print axioms compact_source_grades
end Tests.MultivarNormCompactSourceGrades
