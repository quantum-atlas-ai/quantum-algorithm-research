import QuantumAlgorithmResearch.MultivarNorm.CompactSourcePacketHeight
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Papers.PolyTransform26.ResidualCert

/-! The complete output contract, exact nonreal singular outputs and same-target accuracy. -/
namespace Tests.MultivarNormCompactSourceOutputHeight
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped ComplexOrder Matrix.Norms.L2Operator

example : ∀ (k r b D : ℕ) (v : CompactMetricVector r) (A : Vector (GaussianRationalTable r) k)
    (T : GaussianRationalTable (b*r)) (B : ℕ) (ε : ℚ),
  2 ≤ B → (compactTailDecode T).PosSemidef →
  (∀ i j : Fin (b*r), compactGaussianHeight T[i][j] ≤ B) →
  (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
  (∀ t : Fin k, ∀ i j : Fin r, compactGaussianHeight A[t][i][j] ≤ B) → 0 < ε →
  let P := compactGradeEvalPlan v A (compactCertificateTraceMetric b r T) D ε
  let δ := P.tolerance/((b*(b*r)*r : ℕ)+1)
  let Khat := compactSourceFactorTable T δ
  (∀ i j : Fin (b*r),
    compactGaussianHeight Khat[i][j] ≤ 2^(compactSourceOutputFactorExponent b k r D B ε) ∧
    (compactGaussianHeight Khat[i][j]).size ≤ compactSourceOutputFactorExponent b k r D B ε+1) ∧
  (∀ x : Fin (b*(b*r)), ∀ t : Fin r,
    compactGaussianHeight (compactSourceGradeQhat b v A T D ε)[x][t] ≤
      2^(compactSourceOutputFactorExponent b k r D B ε) ∧
    (compactGaussianHeight (compactSourceGradeQhat b v A T D ε)[x][t]).size ≤
      compactSourceOutputFactorExponent b k r D B ε+1) ∧
  (∀ s : Fin D, ∀ x : Fin (b*(b*r)), ∀ i : Fin r,
    compactGaussianHeight (compactSourceGradeTables b v A T D ε)[s][x][i] ≤
      2^(compactSourceOutputPacketExponent b k r D B ε) ∧
    (compactGaussianHeight (compactSourceGradeTables b v A T D ε)[s][x][i]).size ≤
      compactSourceOutputPacketExponent b k r D B ε+1) := compact_source_output_height

def sampleT : GaussianRationalTable 2 :=
  gaussianRationalTable !![1,(⟨0,1⟩ : GaussianRational);⟨0,-1⟩,1]
def sampleV : CompactMetricVector 1 := #v[1]
def sampleA : Vector (GaussianRationalTable 1) 1 := #v[#v[#v[0]]]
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

def tinyQhat := compactSourceGradeQhat 2 sampleV sampleA sampleT 1 (1/1024)
def tinyOut := compactSourceGradeTables 2 sampleV sampleA sampleT 1 (1/1024)

example : tinyQhat =
    #v[#v[(⟨131072/131073,0⟩ : GaussianRational)],#v[0],
      #v[⟨0,131072/131073⟩],#v[0]] := by decide +kernel
example : tinyOut =
    #v[#v[#v[(⟨536870912/759305889,0⟩ : GaussianRational)],#v[0],
      #v[⟨0,536870912/759305889⟩],#v[0]]] := by decide +kernel
example : compactGaussianHeight tinyQhat[2][0]=131073 := by decide +kernel
example : (compactGaussianHeight tinyOut[0][2][0]).size=30 := by decide +kernel

example : compactGaussianHeight tinyQhat[2][0] ≤
      2^(compactSourceOutputFactorExponent 2 1 1 1 2 (1/1024)) ∧
    (compactGaussianHeight tinyQhat[2][0]).size ≤
      compactSourceOutputFactorExponent 2 1 1 1 2 (1/1024)+1 :=
  (compact_source_output_height 1 1 2 1 sampleV sampleA sampleT 2 (1/1024)
    (by omega) sample_psd (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num)).2.1 2 0

example : compactGaussianHeight tinyOut[0][3][0] ≤
      2^(compactSourceOutputPacketExponent 2 1 1 1 2 (1/1024)) ∧
    (compactGaussianHeight tinyOut[0][3][0]).size ≤
      compactSourceOutputPacketExponent 2 1 1 1 2 (1/1024)+1 :=
  (compact_source_output_height 1 1 2 1 sampleV sampleA sampleT 2 (1/1024)
    (by omega) sample_psd (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num)).2.2 0 3 0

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

example : ∃ K : Matrix (Fin 2) (Fin 2) ℂ,
    Kᴴ*K=compactTailDecode sampleT ∧
    ∀ ε : ℚ, 0 < ε →
      let G := compactCertificateTraceMetric 2 1 sampleT
      let us := (compactGradeTables sampleV sampleA G 1)[(0 : Fin 1)]
      let Q := compactCertificateFactorStack 2 1 K
      ‖compactMetricFrameDecode (compactMetricMask G us)
          (compactSourceGradeTables 2 sampleV sampleA sampleT 1 ε)[(0 : Fin 1)]-
        compactMetricUnitFrame Q G us‖ ≤ (ε : ℝ) ∧
      (compactGaussianHeight (compactSourceGradeTables 2 sampleV sampleA sampleT 1 ε)[0][2][0] ≤
          2^(compactSourceOutputPacketExponent 2 1 1 1 2 ε) ∧
        (compactGaussianHeight (compactSourceGradeTables 2 sampleV sampleA sampleT 1 ε)[0][2][0]).size ≤
          compactSourceOutputPacketExponent 2 1 1 1 2 ε+1) := by
  obtain ⟨K,hK,hs⟩ := compact_source_grades 1 1 2 1 sampleV sampleA sampleT sample_psd sample_nilpotent
  refine ⟨K,hK,?_⟩
  intro ε hε
  have hw := compact_source_output_height 1 1 2 1 sampleV sampleA sampleT 2 ε
    (by omega) sample_psd (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hε
  exact ⟨(hs ε hε 0).2.2,hw.2.2 0 2 0⟩

example : compactSourceGradeQhat 2 sampleV sampleA sampleT 0 (1/1024) =
    #v[#v[(⟨65536/65537,0⟩ : GaussianRational)],#v[0],
      #v[⟨0,65536/65537⟩],#v[0]] := by decide +kernel
example : compactSourceGradeTables 2 sampleV sampleA sampleT 0 (1/1024)=#v[] := by decide +kernel
example : compactGaussianHeight (compactSourceGradeQhat 2 sampleV sampleA sampleT 0 (1/1024))[2][0] ≤
      2^(compactSourceOutputFactorExponent 2 1 1 0 2 (1/1024)) ∧
    (compactGaussianHeight (compactSourceGradeQhat 2 sampleV sampleA sampleT 0 (1/1024))[2][0]).size ≤
      compactSourceOutputFactorExponent 2 1 1 0 2 (1/1024)+1 :=
  (compact_source_output_height 1 1 2 0 sampleV sampleA sampleT 2 (1/1024)
    (by omega) sample_psd (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num)).2.1 2 0

example : compactSourceGradeQhat 0 sampleV sampleA (#v[] : GaussianRationalTable 0) 1 (1/1024)=#v[] :=
  by decide +kernel
example : compactSourceGradeTables 0 sampleV sampleA (#v[] : GaussianRationalTable 0) 1 (1/1024)=#v[#v[]] :=
  by decide +kernel
example : compactSourceGradeTables 3 (#v[] : CompactMetricVector 0)
    (#v[] : Vector (GaussianRationalTable 0) 0)
    (#v[] : GaussianRationalTable (3*0)) 2 (1/1024)=#v[#v[],#v[]] := by decide +kernel

#print axioms compact_source_output_height
end Tests.MultivarNormCompactSourceOutputHeight
