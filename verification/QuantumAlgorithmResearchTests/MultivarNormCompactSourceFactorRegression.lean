import QuantumAlgorithmResearch.MultivarNorm.CompactSourceFactor
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! Source-only PSD factor approximation with nonreal singular and zero leading pivots. -/
namespace Tests.MultivarNormCompactSourceFactor
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator ComplexOrder

example : ∀ (r : ℕ) (T : GaussianRationalTable r),
  (compactTailDecode T).PosSemidef →
  ∃ K : Matrix (Fin r) (Fin r) ℂ, Kᴴ*K=compactTailDecode T ∧
    ∀ (ε : ℚ), 0 < ε →
      ‖compactTailDecode (compactSourceFactorTable T ε)-K‖ ≤ (ε : ℝ) := compact_source_factor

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

example : compactSourceFactorTable sampleG (1/4)=
    #v[#v[(⟨32/33,0⟩ : GaussianRational),⟨0,32/33⟩],#v[0,0]] := by decide +kernel

theorem sample_psd : (compactTailDecode sampleG).PosSemidef := by
  rw [sample_metric]
  exact Matrix.posSemidef_conjTranspose_mul_self sampleQ

example : ∃ K : Matrix (Fin 2) (Fin 2) ℂ, Kᴴ*K=compactTailDecode sampleG ∧
    ‖compactTailDecode (compactSourceFactorTable sampleG (1/4))-K‖ ≤ (1/4 : ℝ) ∧
    ‖compactTailDecode (compactSourceFactorTable sampleG (1/1024))-K‖ ≤ (1/1024 : ℝ) := by
  obtain ⟨K,hK,he⟩ := compact_source_factor 2 sampleG sample_psd
  refine ⟨K,hK,?_,?_⟩
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using he (1/4) (by norm_num)
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using he (1/1024) (by norm_num)

def leadingZero : GaussianRationalTable 3 :=
  gaussianRationalTable !![0,0,0;0,1,(⟨0,1⟩ : GaussianRational);0,⟨0,-1⟩,1]

example : compactMetricMask leadingZero (compactSourceFactorBasis leadingZero)=#v[false,true,false] := by decide +kernel
example : compactSourceFactorTable leadingZero (1/4)=
    #v[#v[0,0,0],#v[0,(⟨32/33,0⟩ : GaussianRational),⟨0,32/33⟩],#v[0,0,0]] := by decide +kernel

noncomputable def leadingQ : Matrix (Fin 1) (Fin 3) ℂ := fun _ => ![0,1,Complex.I]
theorem leading_metric : compactTailDecode leadingZero=leadingQᴴ*leadingQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [leadingZero,leadingQ,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix,
      gaussianRationalTable,gaussianRationalEmbed,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_succ,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

example : ∃ K : Matrix (Fin 3) (Fin 3) ℂ, Kᴴ*K=compactTailDecode leadingZero ∧
    ∀ ε : ℚ, 0 < ε →
      ‖compactTailDecode (compactSourceFactorTable leadingZero ε)-K‖ ≤ (ε : ℝ) := by
  apply compact_source_factor
  rw [leading_metric]
  exact Matrix.posSemidef_conjTranspose_mul_self leadingQ

example : compactSourceFactorTable (gaussianRationalTable (0 : Matrix (Fin 2) (Fin 2) GaussianRational)) (1/8)=
    #v[#v[0,0],#v[0,0]] := by decide +kernel
example : compactSourceFactorTable (#v[] : GaussianRationalTable 0) (1/8)=#v[] := by decide +kernel

#print axioms compact_source_factor
end Tests.MultivarNormCompactSourceFactor
