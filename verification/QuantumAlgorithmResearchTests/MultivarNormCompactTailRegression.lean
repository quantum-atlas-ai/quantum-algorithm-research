import QuantumAlgorithmResearch.MultivarNorm.CompactTailProgram
open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Papers.PolyTransform26.ResidualCert

/-! Frozen contracts, nonreal nilpotent stored tables, and the actual response tail. -/
namespace Tests.MultivarNormCompactTail
set_option backward.isDefEq.respectTransparency false
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped ComplexOrder

/-- Compact finite Grams give every complete response tail, including singular Q. -/
example : ∀ (J : Type) [Fintype J] (r D : ℕ)
    (a0 : EuclideanSpace ℂ (Fin r)) (Ares : J → Matrix (Fin r) (Fin r) ℂ),
  (∀ w : List J, w.length=D → matrixWord Ares w=0) →
  ∀ (X : Type) [Fintype X] [DecidableEq X] (Q : Matrix X (Fin r) ℂ) (s : ℕ),
    (compactTailGram a0 Ares D s).PosSemidef ∧
    (Q*compactTailGram a0 Ares D s).toEuclideanLin.range=
      responseTail (compactResponse Q a0 Ares) s := compact_response_tail_gram

/-- Actual stored rational tail production: unconditional values and full response ranges. -/
example : ∀ (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k),
  (∀ s : Fin (D+1), compactTailDecode (compactTailTables v A D)[s]=
    compactTailGram (compactTailVector v) (fun j : Fin k => compactTailDecode A[j]) D s) ∧
  ((∀ w : List (Fin k), w.length=D → matrixWord (fun j : Fin k => compactTailDecode A[j]) w=0) →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (Q : Matrix X (Fin r) ℂ) (s : Fin (D+1)),
    (compactTailDecode (compactTailTables v A D)[s]).PosSemidef ∧
    (Q*compactTailDecode (compactTailTables v A D)[s]).toEuclideanLin.range=
      responseTail (compactResponse Q (compactTailVector v) (fun j : Fin k => compactTailDecode A[j])) s) := compact_tail_tables

def sampleV : Vector GaussianRational 2 := #v[0,1]
def sampleA : Vector (GaussianRationalTable 2) 2 := Vector.ofFn (fun j : Fin 2 =>
  gaussianRationalTable (!![0,if j=0 then 1 else (⟨0,1⟩ : GaussianRational);0,0]))

theorem sample_decode_A (j : Fin 2) : compactTailDecode sampleA[j]=
    (!![0,if j=0 then 1 else Complex.I;0,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i l
  fin_cases j <;> fin_cases i <;> fin_cases l <;> apply Complex.ext <;>
    norm_num [compactTailDecode,sampleA,gaussianRationalMatrix,gaussianRationalTableMatrix,gaussianRationalTable,
      gaussianRationalEmbed,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

theorem sample_decode_v : compactTailVector sampleV=WithLp.toLp 2 ![(0 : ℂ),1] := by
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [compactTailVector,sampleV,gaussianRationalEmbed,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

example : compactTailDecode (compactTailTables sampleV sampleA 2)[(0 : Fin 3)]=
    (!![2,0;0,1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hA : (fun j : Fin 2 => compactTailDecode sampleA[j])=
      fun j : Fin 2 => (!![0,if j=0 then 1 else Complex.I;0,0] : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext sample_decode_A
  rw [compact_tail_tables_decode,sample_decode_v,hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [compactTailGram,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,compactLevelGram,
      sample_decode_A,Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.vecMul,
      dotProduct,Matrix.conjTranspose_apply,Fin.sum_univ_succ]

example : compactTailDecode (compactTailTables sampleV sampleA 2)[(1 : Fin 3)]=
    (!![2,0;0,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hA : (fun j : Fin 2 => compactTailDecode sampleA[j])=
      fun j : Fin 2 => (!![0,if j=0 then 1 else Complex.I;0,0] : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext sample_decode_A
  rw [compact_tail_tables_decode,sample_decode_v,hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [compactTailGram,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,compactLevelGram,
      sample_decode_A,Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.vecMul,
      dotProduct,Matrix.conjTranspose_apply,Fin.sum_univ_succ]

example : compactTailDecode (compactTailTables sampleV sampleA 2)[(2 : Fin 3)]=
    (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [compact_tail_tables_decode]
  simp [compactTailGram]

#print axioms compact_tail_tables_response_range
end Tests.MultivarNormCompactTail

namespace Tests.MultivarNormCompactTail
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped ComplexOrder

theorem sample_nilpotent : ∀ w : List (Fin 2), w.length=2 →
    matrixWord (fun j : Fin 2 => compactTailDecode sampleA[j]) w=0 := by
  have hmul (j k : Fin 2) : compactTailDecode sampleA[j]*compactTailDecode sampleA[k]=0 := by
    rw [sample_decode_A j,sample_decode_A k]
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

example {X : Type} [Fintype X] [DecidableEq X] (Q : Matrix X (Fin 2) ℂ) :
    (Q*compactTailDecode (compactTailTables sampleV sampleA 2)[(1 : Fin 3)]).toEuclideanLin.range=
      responseTail (compactResponse Q (compactTailVector sampleV) (fun j : Fin 2 => compactTailDecode sampleA[j])) 1 :=
  (compact_tail_tables_response_range sampleV sampleA 2 sample_nilpotent Q 1).2

example {k r : ℕ} (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) :
    compactTailDecode (compactTailTables v A 0)[(0 : Fin 1)]=0 := by
  rw [compact_tail_tables_decode]
  simp [compactTailGram]
end Tests.MultivarNormCompactTail

#print axioms QuantumAlgorithmResearch.MultivarNorm.compact_response_tail_gram
#print axioms QuantumAlgorithmResearch.MultivarNorm.compact_tail_tables
