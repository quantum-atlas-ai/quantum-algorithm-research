import QuantumAlgorithmResearch.MultivarNorm.CompactCoordinateHeight
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! Full height/width contract and exact small-pivot arithmetic with a large temporary quotient. -/
namespace Tests.MultivarNormCompactCoordinateHeight
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped ComplexOrder

example : ∀ (r c : ℕ) (G : GaussianRationalTable r) (xs : Vector (CompactMetricVector r) c) (B : ℕ),
  2 ≤ B → (compactTailDecode G).PosSemidef →
  (∀ i j : Fin r, compactGaussianHeight G[i][j] ≤ B) →
  (∀ i : Fin c, ∀ j : Fin r, compactGaussianHeight xs[i][j] ≤ B) →
  (∀ i : Fin c, ∀ j : Fin r,
    compactGaussianHeight (compactMetricOrthogonalRun G xs c)[i][j] ≤ compactMetricCoordinateHeightCap r c B ∧
    (compactGaussianHeight (compactMetricOrthogonalRun G xs c)[i][j]).size ≤ compactMetricCoordinateBitCap r c B) ∧
  (∀ v : CompactMetricVector r, (∀ j : Fin r, compactGaussianHeight v[j] ≤ B) → ∀ j : Fin r,
    compactGaussianHeight (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)[j] ≤ compactMetricCoordinateHeightCap r c B ∧
    (compactGaussianHeight (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)[j]).size ≤ compactMetricCoordinateBitCap r c B) := compact_metric_coordinate_height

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

example : compactMetricOrthogonalRun sampleG sampleColumns 3=#v[#v[1,0],#v[0,tiny],#v[0,0]] := by decide +kernel
example : compactMetricMask sampleG (compactMetricOrthogonalRun sampleG sampleColumns 3)=#v[true,true,false] := by decide +kernel

example : compactMetricPair sampleG #v[0,tiny] #v[0,tiny]=
    (⟨1/(2 : ℚ)^160,0⟩ : GaussianRational) := by decide +kernel
example : compactMetricPair sampleG #v[0,tiny] #v[0,1]/compactMetricPair sampleG #v[0,tiny] #v[0,tiny]=
    ((2 : GaussianRational)^80) := by decide +kernel
example : (compactGaussianHeight tiny).size=81 := by decide +kernel

theorem sample_G_height : ∀ i j : Fin 2, compactGaussianHeight sampleG[i][j] ≤ inputCap := by decide +kernel
theorem sample_x_height : ∀ i : Fin 3, ∀ j : Fin 2, compactGaussianHeight sampleColumns[i][j] ≤ inputCap := by decide +kernel

example (i : Fin 3) (j : Fin 2) :
    compactGaussianHeight (compactMetricOrthogonalRun sampleG sampleColumns 3)[i][j] ≤ compactMetricCoordinateHeightCap 2 3 inputCap ∧
    (compactGaussianHeight (compactMetricOrthogonalRun sampleG sampleColumns 3)[i][j]).size ≤ compactMetricCoordinateBitCap 2 3 inputCap :=
  (compact_metric_coordinate_height 2 3 sampleG sampleColumns inputCap (by decide +kernel)
    sample_psd sample_G_height sample_x_height).1 i j

example (j : Fin 2) :
    compactGaussianHeight (compactMetricRemove sampleG (compactMetricOrthogonalRun sampleG sampleColumns 3) #v[0,1])[j] ≤ compactMetricCoordinateHeightCap 2 3 inputCap ∧
    (compactGaussianHeight (compactMetricRemove sampleG (compactMetricOrthogonalRun sampleG sampleColumns 3) #v[0,1])[j]).size ≤ compactMetricCoordinateBitCap 2 3 inputCap :=
  (compact_metric_coordinate_height 2 3 sampleG sampleColumns inputCap (by decide +kernel)
    sample_psd sample_G_height sample_x_height).2 #v[0,1] (by decide +kernel) j

def singularG : GaussianRationalTable 2 := gaussianRationalTable !![1,(⟨0,1⟩ : GaussianRational);⟨0,-1⟩,1]
def singularColumns : Vector (CompactMetricVector 2) 3 := #v[#v[1,0],#v[0,1],#v[1,1]]
noncomputable def singularQ : Matrix (Fin 1) (Fin 2) ℂ := fun _ => ![1,Complex.I]

theorem singular_metric : compactTailDecode singularG=singularQᴴ*singularQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [singularG,singularQ,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix,
      gaussianRationalTable,gaussianRationalEmbed,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_succ,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

example (i : Fin 3) (j : Fin 2) :
    (compactGaussianHeight (compactMetricOrthogonalRun singularG singularColumns 3)[i][j]).size ≤
      compactMetricCoordinateBitCap 2 3 2 := by
  have hp : (compactTailDecode singularG).PosSemidef := by
    rw [singular_metric]
    exact Matrix.posSemidef_conjTranspose_mul_self singularQ
  exact ((compact_metric_coordinate_height 2 3 singularG singularColumns 2 (by norm_num)
    hp (by decide +kernel) (by decide +kernel)).1 i j).2

example {r : ℕ} (G : GaussianRationalTable r) (v : CompactMetricVector r) (B : ℕ)
    (hB : 2 ≤ B) (hG : (compactTailDecode G).PosSemidef)
    (hGB : ∀ i j : Fin r, compactGaussianHeight G[i][j] ≤ B)
    (hvB : ∀ j : Fin r, compactGaussianHeight v[j] ≤ B) (j : Fin r) :
    (compactGaussianHeight (compactMetricRemove G #v[] v)[j]).size ≤ compactMetricCoordinateBitCap r 0 B := by
  exact ((compact_metric_coordinate_height r 0 G #v[] B hB hG hGB (by intro i; exact Fin.elim0 i)).2 v hvB j).2

#print axioms compact_metric_coordinate_height
end Tests.MultivarNormCompactCoordinateHeight
