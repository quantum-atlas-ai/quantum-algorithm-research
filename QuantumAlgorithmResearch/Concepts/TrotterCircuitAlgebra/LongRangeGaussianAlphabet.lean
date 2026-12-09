module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic

@[expose] public section

/-! Full-phase matrices for the inverse-closed rational Gaussian alphabet.
Words below are chronological: the first letter acts on the input first. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

def gaussianUZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(3+4*Complex.I)/5,0;0,(3-4*Complex.I)/5]

def gaussianUY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(3 : ℂ)/5,(-4 : ℂ)/5;(4 : ℂ)/5,(3 : ℂ)/5]

def gaussianGateMatrix (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![gaussianUZ,gaussianUY,gaussianUZᴴ,gaussianUYᴴ] i

def gaussianAdjointLabel (i : Fin 4) : Fin 4 := ![2,3,0,1] i

def gaussianInverseWord (word : List (Fin 4)) : List (Fin 4) :=
  word.reverse.map gaussianAdjointLabel

def gaussianWordMatrix (word : List (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (word.reverse.map gaussianGateMatrix).prod

private theorem gaussianUZ_unitary : gaussianUZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gaussianUZ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,map_ofNat]
  all_goals ring_nf
  all_goals norm_num

private theorem gaussianUY_unitary : gaussianUY ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gaussianUY,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,map_ofNat]

theorem gaussianGateMatrix_unitary (i : Fin 4) :
    gaussianGateMatrix i ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  fin_cases i
  · exact gaussianUZ_unitary
  · exact gaussianUY_unitary
  · simpa [gaussianGateMatrix,Matrix.star_eq_conjTranspose,Matrix.unitaryGroup] using
      Unitary.star_mem gaussianUZ_unitary
  · simpa [gaussianGateMatrix,Matrix.star_eq_conjTranspose,Matrix.unitaryGroup] using
      Unitary.star_mem gaussianUY_unitary

theorem gaussianAdjointLabel_involutive (i : Fin 4) :
    gaussianAdjointLabel (gaussianAdjointLabel i)=i := by
  fin_cases i <;> rfl

theorem gaussianGateMatrix_adjoint (i : Fin 4) :
    gaussianGateMatrix (gaussianAdjointLabel i)=(gaussianGateMatrix i)ᴴ := by
  fin_cases i <;> simp [gaussianAdjointLabel,gaussianGateMatrix]

theorem gaussianInverseWord_length (word : List (Fin 4)) :
    (gaussianInverseWord word).length=word.length := by
  simp only [gaussianInverseWord,List.length_map,List.length_reverse]

theorem gaussianInverseWord_involutive (word : List (Fin 4)) :
    gaussianInverseWord (gaussianInverseWord word)=word := by
  simp [gaussianInverseWord,List.map_reverse,List.map_map,Function.comp_def,
    gaussianAdjointLabel_involutive]

theorem gaussianWordMatrix_nil : gaussianWordMatrix []=1 := rfl

theorem gaussianWordMatrix_cons (i : Fin 4) (word : List (Fin 4)) :
    gaussianWordMatrix (i::word)=gaussianWordMatrix word*gaussianGateMatrix i := by
  simp only [gaussianWordMatrix,List.reverse_cons,List.map_append,List.map_cons,
    List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,mul_one]

theorem gaussianWordMatrix_append (xs ys : List (Fin 4)) :
    gaussianWordMatrix (xs++ys)=gaussianWordMatrix ys*gaussianWordMatrix xs := by
  simp only [gaussianWordMatrix,List.reverse_append,List.map_append,List.prod_append]

/-- The forward matrix product used by the Python quaternion accumulator
corresponds to the reverse chronological instruction list. -/
theorem gaussianWordMatrix_reverse (word : List (Fin 4)) :
    gaussianWordMatrix word.reverse=(word.map gaussianGateMatrix).prod := by
  simp only [gaussianWordMatrix,List.reverse_reverse]

theorem gaussianWordMatrix_unitary (word : List (Fin 4)) :
    gaussianWordMatrix word ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply (Matrix.unitaryGroup (Fin 2) ℂ).list_prod_mem
  intro U hU
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hU
  exact gaussianGateMatrix_unitary i

theorem gaussianWordMatrix_inverse (word : List (Fin 4)) :
    gaussianWordMatrix (gaussianInverseWord word)=(gaussianWordMatrix word)ᴴ := by
  simp only [gaussianWordMatrix,gaussianInverseWord,List.map_reverse,List.reverse_reverse,
    List.map_map,Function.comp_def,gaussianGateMatrix_adjoint,Matrix.conjTranspose_list_prod]

theorem gaussianWordMatrix_roundtrip (word : List (Fin 4)) :
    gaussianWordMatrix (word++gaussianInverseWord word)=1 ∧
      gaussianWordMatrix (gaussianInverseWord word++word)=1 := by
  rw [gaussianWordMatrix_append,gaussianWordMatrix_append,gaussianWordMatrix_inverse]
  have h := gaussianWordMatrix_unitary word
  exact ⟨by simpa only [Matrix.star_eq_conjTranspose] using h.1,
    by simpa only [Matrix.star_eq_conjTranspose] using h.2⟩

#print axioms gaussianUZ
#print axioms gaussianUY
#print axioms gaussianGateMatrix
#print axioms gaussianAdjointLabel
#print axioms gaussianInverseWord
#print axioms gaussianWordMatrix
#print axioms gaussianGateMatrix_unitary
#print axioms gaussianAdjointLabel_involutive
#print axioms gaussianGateMatrix_adjoint
#print axioms gaussianInverseWord_length
#print axioms gaussianInverseWord_involutive
#print axioms gaussianWordMatrix_nil
#print axioms gaussianWordMatrix_cons
#print axioms gaussianWordMatrix_append
#print axioms gaussianWordMatrix_reverse
#print axioms gaussianWordMatrix_unitary
#print axioms gaussianWordMatrix_inverse
#print axioms gaussianWordMatrix_roundtrip
end TrotterLongRangeResearch
