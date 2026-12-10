import QuantumAlgorithmResearch.MultivarNorm.CompactSourceGradeHeight
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! Original T/v/A consumers of actual grade coordinate widths and root guards. -/
namespace Tests.MultivarNormCompactSourceGradeHeight
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped ComplexOrder

example : ∀ (k r b D : ℕ) (v : CompactMetricVector r) (A : Vector (GaussianRationalTable r) k)
    (T : GaussianRationalTable (b*r)) (B : ℕ),
  2 ≤ B → (compactTailDecode T).PosSemidef →
  (∀ i j : Fin (b*r), compactGaussianHeight T[i][j] ≤ B) →
  (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
  (∀ t : Fin k, ∀ i j : Fin r, compactGaussianHeight A[t][i][j] ≤ B) →
  ∀ s : Fin D,
  let G := compactCertificateTraceMetric b r T
  let us := (compactGradeTables v A G D)[s]
  (∀ i j : Fin r,
    compactGaussianHeight us[i][j] ≤ B^(compactSourceGradeCoordHeightExponent b k r D) ∧
    (compactGaussianHeight us[i][j]).size ≤ compactSourceGradeCoordHeightExponent b k r D*B.size+1) ∧
  (∀ i : Fin r,
    compactGaussianHeight (compactMetricPair G us[i] us[i]) ≤ B^(compactSourceGradeNormHeightExponent b k r D) ∧
    (compactGaussianHeight (compactMetricPair G us[i] us[i])).size ≤ compactSourceGradeNormHeightExponent b k r D*B.size+1) ∧
  (∀ i : Fin r, (compactMetricMask G us)[i]=true → ∀ η : ℚ, 0 < η →
    let δ := (compactMetricPair G us[i] us[i]).re
    0 < δ ∧ rationalSqrtPrecision δ η ≤ η.den.size+compactSourceGradeNormHeightExponent b k r D*B.size) := compact_source_grade_height

def sampleT : GaussianRationalTable 2 := gaussianRationalTable !![1,(⟨0,1⟩ : GaussianRational);⟨0,-1⟩,1]
def sampleV : CompactMetricVector 2 := #v[1,1]
def sampleA : Vector (GaussianRationalTable 2) 0 := #v[]
noncomputable def sampleQ : Matrix (Fin 1) (Fin 2) ℂ := fun _ => ![1,Complex.I]

theorem sample_metric : compactTailDecode sampleT=sampleQᴴ*sampleQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [sampleT,sampleQ,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix,
      gaussianRationalTable,gaussianRationalEmbed,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_succ,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

theorem sample_psd : (compactTailDecode sampleT).PosSemidef := by
  rw [sample_metric]
  exact Matrix.posSemidef_conjTranspose_mul_self sampleQ

def sampleG := compactCertificateTraceMetric 1 2 sampleT
def sampleUs := (compactGradeTables sampleV sampleA sampleG 1)[0]

example : sampleUs=#v[#v[1,1],#v[0,0]] := by decide +kernel
example : compactMetricMask sampleG sampleUs=#v[true,false] := by decide +kernel
example : (compactMetricPair sampleG sampleUs[0] sampleUs[0]).re=2 := by decide +kernel
example : rationalSqrtPrecision (compactMetricPair sampleG sampleUs[0] sampleUs[0]).re (1/8)=4 := by decide +kernel

example (i j : Fin 2) : compactGaussianHeight sampleUs[i][j] ≤ 2^(compactSourceGradeCoordHeightExponent 1 0 2 1) ∧
    (compactGaussianHeight sampleUs[i][j]).size ≤ compactSourceGradeCoordHeightExponent 1 0 2 1*(2 : ℕ).size+1 :=
  (compact_source_grade_height 0 2 1 1 sampleV sampleA sampleT 2 (by omega) sample_psd
    (by decide +kernel) (by decide +kernel) (by intro t; exact Fin.elim0 t) 0).1 i j

example (η : ℚ) (hη : 0 < η) :
    0 < (compactMetricPair sampleG sampleUs[0] sampleUs[0]).re ∧
    rationalSqrtPrecision (compactMetricPair sampleG sampleUs[0] sampleUs[0]).re η ≤
      η.den.size+compactSourceGradeNormHeightExponent 1 0 2 1*(2 : ℕ).size :=
  (compact_source_grade_height 0 2 1 1 sampleV sampleA sampleT 2 (by omega) sample_psd
    (by decide +kernel) (by decide +kernel) (by intro t; exact Fin.elim0 t) 0).2.2 0 (by decide +kernel) η hη

def realT : GaussianRationalTable 1 := gaussianRationalTable 1
def halfV : CompactMetricVector 1 := #v[⟨1/2,0⟩]
def halfUs := (compactGradeTables halfV (#v[] : Vector (GaussianRationalTable 1) 0) (compactCertificateTraceMetric 1 1 realT) 1)[0]
def realG := compactCertificateTraceMetric 1 1 realT

theorem real_psd : (compactTailDecode realT).PosSemidef := by
  have he : compactTailDecode realT=1 := by
    ext i j
    simp [realT,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix,gaussianRationalTable,Matrix.one_apply]
    exact Subsingleton.elim _ _
  rw [he]
  exact Matrix.PosSemidef.one

example : halfUs=#v[#v[⟨1/4,0⟩]] := by decide +kernel
example : (compactMetricPair realG halfUs[0] halfUs[0]).re=1/16 := by decide +kernel
example : rationalSqrtPrecision (compactMetricPair realG halfUs[0] halfUs[0]).re (1/8)=8 := by decide +kernel
example (η : ℚ) (hη : 0 < η) :
    0 < (compactMetricPair realG halfUs[0] halfUs[0]).re ∧
    rationalSqrtPrecision (compactMetricPair realG halfUs[0] halfUs[0]).re η ≤
      η.den.size+compactSourceGradeNormHeightExponent 1 0 1 1*(2 : ℕ).size :=
  (compact_source_grade_height 0 1 1 1 halfV #v[] realT 2 (by omega) real_psd
    (by decide +kernel) (by decide +kernel) (by intro t; exact Fin.elim0 t) 0).2.2 0 (by decide +kernel) η hη

example : compactMetricMask (compactCertificateTraceMetric 0 1 (#v[] : GaussianRationalTable 0))
    (compactGradeTables (#v[1] : CompactMetricVector 1) #v[] (compactCertificateTraceMetric 0 1 (#v[] : GaussianRationalTable 0)) 1)[0]=#v[false] := by decide +kernel

example (i j : Fin 1) :
    (compactGaussianHeight (compactGradeTables (#v[1] : CompactMetricVector 1) #v[]
      (compactCertificateTraceMetric 0 1 (#v[] : GaussianRationalTable 0)) 1)[0][i][j]).size ≤
      compactSourceGradeCoordHeightExponent 0 0 1 1*(2 : ℕ).size+1 := by
  have hp : (compactTailDecode (#v[] : GaussianRationalTable 0)).PosSemidef := by
    rw [show compactTailDecode (#v[] : GaussianRationalTable 0)=(0 : Matrix (Fin 0) (Fin 0) ℂ) from Subsingleton.elim _ _]
    exact Matrix.PosSemidef.zero
  exact ((compact_source_grade_height 0 1 0 1 #v[1] #v[] #v[] 2 (by omega) hp
    (by intro i; exact Fin.elim0 i) (by decide +kernel) (by intro t; exact Fin.elim0 t) 0).1 i j).2

#print axioms compact_source_grade_height
end Tests.MultivarNormCompactSourceGradeHeight
