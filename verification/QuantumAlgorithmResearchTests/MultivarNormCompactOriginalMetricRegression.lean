import QuantumAlgorithmResearch.MultivarNorm.CompactOriginalMetric
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! Complete original-coordinate contract, singular nonreal metric, retained kernel coordinates, and prefixes. -/
namespace Tests.MultivarNormCompactOriginalMetric
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped ComplexOrder

example : ∀ (r c : ℕ) (G : GaussianRationalTable r) (xs : Vector (CompactMetricVector r) c),
  (compactTailDecode G).PosSemidef →
  let B := compactMetricSelectedColumns G xs
  (Bᴴ*compactTailDecode G*B).PosDef ∧
  (∀ v : CompactMetricVector r,
    compactTailVector (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)=
      compactTailVector v-(B*(Bᴴ*compactTailDecode G*B)⁻¹*Bᴴ*compactTailDecode G).toEuclideanLin (compactTailVector v)) ∧
  (∀ i : Fin c,
    let ps := compactMetricInputPrefix xs i.val (Nat.le_of_lt i.isLt)
    let C := compactMetricSelectedColumns G ps
    compactTailVector (compactMetricOrthogonalRun G xs c)[i]=
      compactTailVector xs[i]-(C*(Cᴴ*compactTailDecode G*C)⁻¹*Cᴴ*compactTailDecode G).toEuclideanLin (compactTailVector xs[i])) := compact_metric_original_coordinates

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

theorem sample_psd : (compactTailDecode sampleG).PosSemidef := by
  rw [sample_metric]
  exact Matrix.posSemidef_conjTranspose_mul_self sampleQ

example : compactMetricInputPrefix sampleColumns 2 (by norm_num)=#v[#v[1,0],#v[0,1]] := by decide +kernel
example : compactMetricMask sampleG (compactMetricOrthogonalRun sampleG sampleColumns 3)=#v[true,false,false] := by decide +kernel
example : Fintype.card (CompactMetricActiveOriginal sampleG sampleColumns)=1 := by decide +kernel
example : compactMetricRemove sampleG (compactMetricOrthogonalRun sampleG sampleColumns 3) #v[0,1]=
    #v[(⟨0,-1⟩ : GaussianRational),1] := by decide +kernel

example :
    let B := compactMetricSelectedColumns sampleG sampleColumns
    (Bᴴ*compactTailDecode sampleG*B).PosDef :=
  (compact_metric_original_coordinates 2 3 sampleG sampleColumns sample_psd).1

example :
    let B := compactMetricSelectedColumns sampleG sampleColumns
    (B*(Bᴴ*compactTailDecode sampleG*B)⁻¹*Bᴴ*compactTailDecode sampleG).toEuclideanLin
      (compactTailVector #v[0,1])=compactTailVector #v[(⟨0,1⟩ : GaussianRational),0] := by
  have hm : compactMetricRemove sampleG (compactMetricOrthogonalRun sampleG sampleColumns 3) #v[0,1]=
      #v[(⟨0,-1⟩ : GaussianRational),1] := by decide +kernel
  have hh := (compact_metric_original_coordinates 2 3 sampleG sampleColumns sample_psd).2.1 #v[0,1]
  rw [hm] at hh
  calc
    _ = compactTailVector #v[0,1]-compactTailVector #v[(⟨0,-1⟩ : GaussianRational),1] := by
      rw [hh]
      abel
    _ = _ := by
      apply WithLp.ofLp_injective
      ext i
      fin_cases i <;> apply Complex.ext <;> norm_num [compactTailVector,gaussianRationalEmbed]

example (i : Fin 3) :
    let ps := compactMetricInputPrefix sampleColumns i.val (Nat.le_of_lt i.isLt)
    let B := compactMetricSelectedColumns sampleG ps
    compactTailVector (compactMetricOrthogonalRun sampleG sampleColumns 3)[i]=
      compactTailVector sampleColumns[i]-
        (B*(Bᴴ*compactTailDecode sampleG*B)⁻¹*Bᴴ*compactTailDecode sampleG).toEuclideanLin (compactTailVector sampleColumns[i]) :=
  (compact_metric_original_coordinates 2 3 sampleG sampleColumns sample_psd).2.2 i

def zeroG : GaussianRationalTable 2 := #v[#v[0,0],#v[0,0]]
example : compactMetricOrthogonalRun zeroG sampleColumns 3=sampleColumns := by decide +kernel
example : compactMetricMask zeroG (compactMetricOrthogonalRun zeroG sampleColumns 3)=#v[false,false,false] := by decide +kernel

example {r : ℕ} (G : GaussianRationalTable r) (hG : (compactTailDecode G).PosSemidef) (v : CompactMetricVector r) :
    let B := compactMetricSelectedColumns G (#v[] : Vector (CompactMetricVector r) 0)
    compactTailVector v=compactTailVector v-
      (B*(Bᴴ*compactTailDecode G*B)⁻¹*Bᴴ*compactTailDecode G).toEuclideanLin (compactTailVector v) := by
  have he : compactMetricRemove G (compactMetricOrthogonalRun G (#v[] : Vector (CompactMetricVector r) 0) 0) v=v := by
    apply Vector.ext
    intro i hi
    simp [compactMetricRemove,compactMetricOrthogonalRun]
  simpa only [he] using (compact_metric_original_coordinates r 0 G #v[] hG).2.1 v

#print axioms compact_metric_original_coordinates
end Tests.MultivarNormCompactOriginalMetric
