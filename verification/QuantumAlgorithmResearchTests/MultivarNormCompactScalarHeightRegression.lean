import QuantumAlgorithmResearch.MultivarNorm.CompactScalarHeight
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! Full prefix scalar contract and actual small/zero-pivot consumers. -/
namespace Tests.MultivarNormCompactScalarHeight
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped ComplexOrder

example : ∀ (r c : ℕ) (G : GaussianRationalTable r) (xs : Vector (CompactMetricVector r) c) (B : ℕ),
  2 ≤ B → (compactTailDecode G).PosSemidef →
  (∀ i j : Fin r, compactGaussianHeight G[i][j] ≤ B) →
  (∀ i : Fin c, ∀ j : Fin r, compactGaussianHeight xs[i][j] ≤ B) →
  ∀ (n : ℕ), n ≤ c → ∀ (v : CompactMetricVector r),
  (∀ j : Fin r, compactGaussianHeight v[j] ≤ B) →
  let us := compactMetricOrthogonalRun G xs n
  let ratios := fun i : Fin n => compactMetricPair G us[i] v/compactMetricPair G us[i] us[i]
  (∀ i : Fin n,
    CompactMetricPairScalarProperty G us[i] v (CompactMetricScalarBound r c B) ∧
    CompactMetricPairScalarProperty G us[i] us[i] (CompactMetricScalarBound r c B)) ∧
  (∀ i : Fin n, CompactMetricScalarBound r c B (ratios i)) ∧
  (∀ i : Fin n, ∀ j : Fin r, CompactMetricScalarBound r c B (ratios i*us[i][j])) ∧
  (∀ j : Fin r, ∀ S : Finset (Fin n), CompactMetricScalarBound r c B (∑ i ∈ S, ratios i*us[i][j])) ∧
  (∀ j : Fin r, CompactMetricScalarBound r c B (compactMetricRemove G us v)[j]) := compact_metric_scalar_height

def sampleG : GaussianRationalTable 2 := gaussianRationalTable (1 : Matrix (Fin 2) (Fin 2) GaussianRational)
def tiny : GaussianRational := ⟨1/(2 : ℚ)^80,0⟩
def sampleColumns : Vector (CompactMetricVector 2) 3 := #v[#v[1,0],#v[1,tiny],#v[1,1]]
def inputCap : ℕ := 2^80

theorem sample_metric : compactTailDecode sampleG=1 := by
  ext i j
  simp [sampleG,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix,gaussianRationalTable,Matrix.one_apply]

theorem sample_psd : (compactTailDecode sampleG).PosSemidef := by
  rw [sample_metric]
  exact Matrix.PosSemidef.one

theorem sample_G_height : ∀ i j : Fin 2, compactGaussianHeight sampleG[i][j] ≤ inputCap := by decide +kernel
theorem sample_x_height : ∀ i : Fin 3, ∀ j : Fin 2, compactGaussianHeight sampleColumns[i][j] ≤ inputCap := by decide +kernel

example : (compactMetricOrthogonalRun sampleG sampleColumns 2)[1]=#v[0,tiny] := by decide +kernel
example : compactMetricPair sampleG (compactMetricOrthogonalRun sampleG sampleColumns 2)[1] #v[1,1]=tiny := by decide +kernel
example : compactMetricPair sampleG (compactMetricOrthogonalRun sampleG sampleColumns 2)[1]
    (compactMetricOrthogonalRun sampleG sampleColumns 2)[1]=(⟨1/(2 : ℚ)^160,0⟩ : GaussianRational) := by decide +kernel
example : compactMetricPair sampleG (compactMetricOrthogonalRun sampleG sampleColumns 2)[1] #v[1,1]/
    compactMetricPair sampleG (compactMetricOrthogonalRun sampleG sampleColumns 2)[1]
      (compactMetricOrthogonalRun sampleG sampleColumns 2)[1]=(2 : GaussianRational)^80 := by decide +kernel

example (i : Fin 2) :
    CompactMetricScalarBound 2 3 inputCap
      (compactMetricPair sampleG (compactMetricOrthogonalRun sampleG sampleColumns 2)[i] #v[1,1]/
        compactMetricPair sampleG (compactMetricOrthogonalRun sampleG sampleColumns 2)[i]
          (compactMetricOrthogonalRun sampleG sampleColumns 2)[i]) :=
  (compact_metric_scalar_height 2 3 sampleG sampleColumns inputCap (by decide +kernel)
    sample_psd sample_G_height sample_x_height 2 (by omega) #v[1,1] (by decide +kernel)).2.1 i

example (i : Fin 2) (S : Finset (Fin 2)) :
    CompactMetricScalarBound 2 3 inputCap
      (∑ j ∈ S, sampleG[i][j]*(#v[1,1] : CompactMetricVector 2)[j]) :=
  ((compact_metric_scalar_height 2 3 sampleG sampleColumns inputCap (by decide +kernel)
    sample_psd sample_G_height sample_x_height 2 (by omega) #v[1,1] (by decide +kernel)).1 1).1.2.2.1 i S

example (j : Fin 2) (S : Finset (Fin 2)) :
    CompactMetricScalarBound 2 3 inputCap
      (∑ i ∈ S, (compactMetricPair sampleG (compactMetricOrthogonalRun sampleG sampleColumns 2)[i] #v[1,1]/
        compactMetricPair sampleG (compactMetricOrthogonalRun sampleG sampleColumns 2)[i]
          (compactMetricOrthogonalRun sampleG sampleColumns 2)[i])*(compactMetricOrthogonalRun sampleG sampleColumns 2)[i][j]) :=
  (compact_metric_scalar_height 2 3 sampleG sampleColumns inputCap (by decide +kernel)
    sample_psd sample_G_height sample_x_height 2 (by omega) #v[1,1] (by decide +kernel)).2.2.2.1 j S

example : compactMetricPair sampleG (compactMetricOrthogonalRun sampleG sampleColumns 3)[2] #v[1,1]/
    compactMetricPair sampleG (compactMetricOrthogonalRun sampleG sampleColumns 3)[2]
      (compactMetricOrthogonalRun sampleG sampleColumns 3)[2]=0 := by decide +kernel

example (i : Fin 3) :
    CompactMetricScalarBound 2 3 inputCap
      (compactMetricPair sampleG (compactMetricOrthogonalRun sampleG sampleColumns 3)[i] #v[1,1]/
        compactMetricPair sampleG (compactMetricOrthogonalRun sampleG sampleColumns 3)[i]
          (compactMetricOrthogonalRun sampleG sampleColumns 3)[i]) :=
  (compact_metric_scalar_height 2 3 sampleG sampleColumns inputCap (by decide +kernel)
    sample_psd sample_G_height sample_x_height 3 (by omega) #v[1,1] (by decide +kernel)).2.1 i

def singularG : GaussianRationalTable 2 := gaussianRationalTable !![1,(⟨0,1⟩ : GaussianRational);⟨0,-1⟩,1]
def singularColumns : Vector (CompactMetricVector 2) 3 := #v[#v[1,0],#v[0,1],#v[1,1]]
noncomputable def singularQ : Matrix (Fin 1) (Fin 2) ℂ := fun _ => ![1,Complex.I]

theorem singular_metric : compactTailDecode singularG=singularQᴴ*singularQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [singularG,singularQ,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix,
      gaussianRationalTable,gaussianRationalEmbed,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_succ,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

example : (compactMetricOrthogonalRun singularG singularColumns 3)[1]=#v[⟨0,-1⟩,1] := by decide +kernel
example : compactMetricPair singularG (compactMetricOrthogonalRun singularG singularColumns 3)[1]
    (compactMetricOrthogonalRun singularG singularColumns 3)[1]=0 := by decide +kernel
example : compactMetricPair singularG (compactMetricOrthogonalRun singularG singularColumns 3)[1] #v[1,1]/
    compactMetricPair singularG (compactMetricOrthogonalRun singularG singularColumns 3)[1]
      (compactMetricOrthogonalRun singularG singularColumns 3)[1]=0 := by decide +kernel

example (j : Fin 2) : CompactMetricScalarBound 2 3 2
    (compactMetricRemove singularG (compactMetricOrthogonalRun singularG singularColumns 3) #v[1,1])[j] := by
  have hp : (compactTailDecode singularG).PosSemidef := by
    rw [singular_metric]
    exact Matrix.posSemidef_conjTranspose_mul_self singularQ
  exact (compact_metric_scalar_height 2 3 singularG singularColumns 2 (by omega)
    hp (by decide +kernel) (by decide +kernel) 3 (by omega) #v[1,1] (by decide +kernel)).2.2.2.2 j

example {r : ℕ} (G : GaussianRationalTable r) (v : CompactMetricVector r) (B : ℕ)
    (hB : 2 ≤ B) (hG : (compactTailDecode G).PosSemidef)
    (hGB : ∀ i j : Fin r, compactGaussianHeight G[i][j] ≤ B)
    (hvB : ∀ j : Fin r, compactGaussianHeight v[j] ≤ B) (j : Fin r) :
    CompactMetricScalarBound r 0 B (compactMetricRemove G #v[] v)[j] :=
  (compact_metric_scalar_height r 0 G #v[] B hB hG hGB (by intro i; exact Fin.elim0 i)
    0 le_rfl v hvB).2.2.2.2 j

#print axioms compact_metric_scalar_height
end Tests.MultivarNormCompactScalarHeight
