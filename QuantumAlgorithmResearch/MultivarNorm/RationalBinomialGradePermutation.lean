module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGradeCircuit
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGradeEmitData

@[expose] public section

open Qatlib.Foundations.PureStateMath

/-! # The grade gates are actual coordinate transpositions, not arbitrary numerical gates -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

private theorem active_column (r : QuadraticWorkspace) (i : Fin 3) :
    oneQueryClean (packingStateFrame binomialWorkFrame) r i =
      if r = binomialActiveAddress i then 1 else 0 := by
  rcases r with ⟨m,a⟩ | r
  · rcases m with m | m <;> rcases a with a | a <;>
      simp [oneQueryClean, packingStateFrame, binomialWorkFrame, packingMemoryWork,
        packingMemoryFrame, quadraticFrame, binomialActiveAddress, Matrix.one_apply, eq_comm]
  · simp [oneQueryClean, binomialActiveAddress]

private theorem saved_column (r : QuadraticWorkspace) (i : Fin 3) :
    oneQueryClean binomialSavedFrame r i =
      if r = binomialSavedAddress i then 1 else 0 := by
  rcases r with ⟨m,a⟩ | r
  · rcases m with m | m <;> rcases a with a | a <;>
      simp [oneQueryClean, binomialSavedFrame, packingMemorySaved,
        packingMemoryFrame, quadraticFrame, binomialSavedAddress, Matrix.one_apply, eq_comm]
    split_ifs <;> simp_all
  · simp [oneQueryClean, binomialSavedAddress]

private theorem coordinate_entry {Aux : Type} [_unusedFintypeAux : Fintype Aux]
    (F G : Matrix Aux (Fin 3) ℂ) (i : Fin 3) (r c : Aux) :
    (F*binomialCoordinateProjector i*Gᴴ) r c = F r i * star (G c i) := by
  simp [binomialCoordinateProjector, Matrix.mul_apply, Matrix.diagonal,
    Matrix.conjTranspose_apply, Pi.single_apply]

/-- A coordinate mask swaps exactly the corresponding active and saved addresses. -/
theorem binomial_coordinate_transposition (i : Fin 3) :
    binomialMaskSwap (oneQueryClean (packingStateFrame binomialWorkFrame))
      (oneQueryClean binomialSavedFrame) (binomialCoordinateProjector i) =
      Qatlib.Foundations.PureStateMath.permMatrix (Equiv.swap (binomialActiveAddress i) (binomialSavedAddress i)) := by
  have hab : binomialActiveAddress i ≠ binomialSavedAddress i := by
    simp [binomialActiveAddress, binomialSavedAddress]
  ext r c
  simp only [binomialMaskSwap, Matrix.sub_apply, Matrix.add_apply, coordinate_entry,
    active_column, saved_column, Matrix.one_apply]
  by_cases hra : r = binomialActiveAddress i <;> by_cases hrb : r = binomialSavedAddress i <;>
    by_cases hca : c = binomialActiveAddress i <;> by_cases hcb : c = binomialSavedAddress i <;>
    simp_all [Qatlib.Foundations.PureStateMath.permMatrix, Equiv.swap_apply_def]

private theorem mask_zero {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (F G : Matrix Aux (Fin 3) ℂ) : binomialMaskSwap F G 0 = 1 := by
  simp [binomialMaskSwap]

private theorem complex_zero (u : ℚ × ℚ) :
    rationalBinomialComplex u = 0 ↔ u.1 = 0 ∧ u.2 = 0 := by
  simp [rationalBinomialComplex, Complex.ext_iff]

/-- The emitted finite permutation is always an involution. -/
theorem binomial_grade_permutation_involutive (t : ℚ) (u : ℚ × ℚ) (s : Fin 2) :
    Function.Involutive (binomialGradePermutation t u s) := by
  unfold binomialGradePermutation
  split
  · exact Equiv.swap_apply_self _ _
  · exact fun _ => rfl

/-- G77: rational zero tests emit exactly the old gate, with only zero/one entries. -/
theorem binomial_grade_emit (t : ℚ) (u : ℚ × ℚ) (s : Fin 2) :
    (binomialGradeGateRat t u s).map (fun q => (q : ℂ)) =
        binomialGradeGate (t : ℝ) (rationalBinomialComplex u) s ∧
    Function.Involutive (binomialGradePermutation t u s) ∧
    ∀ r c, binomialGradeGateRat t u s r c = 0 ∨ binomialGradeGateRat t u s r c = 1 := by
  refine ⟨?_,binomial_grade_permutation_involutive t u s,?_⟩
  · have hm : (binomialGradeGateRat t u s).map (fun q => (q : ℂ)) =
        Qatlib.Foundations.PureStateMath.permMatrix (binomialGradePermutation t u s) := by
      ext r c
      by_cases h : r = binomialGradePermutation t u s c <;>
        simp [binomialGradeGateRat, Qatlib.Foundations.PureStateMath.permMatrix, h]
    rw [hm]
    fin_cases s <;> by_cases ht : t = 0 <;> by_cases h1 : u.1 = 0 <;> by_cases h2 : u.2 = 0 <;>
      simp [binomialGradeGate, binomialGradeProjector, binomialGradePermutation,
        binomialGradeEnabled, ht, h1, h2, complex_zero, mul_eq_zero,
        mask_zero, binomial_coordinate_transposition, Qatlib.Foundations.PureStateMath.permMatrix,
        Complex.ofReal_ratCast] <;> rfl
  · intro r c
    unfold binomialGradeGateRat
    split <;> simp

/-- The emitted rational matrix is exactly unitary; no numerical orthogonalization is needed. -/
theorem binomial_grade_emitted_unitary (t : ℚ) (u : ℚ × ℚ) (s : Fin 2) :
    (binomialGradeGateRat t u s).map (fun q => (q : ℂ)) ∈
      Matrix.unitaryGroup QuadraticWorkspace ℂ := by
  have he : (binomialGradeGateRat t u s).map (fun q => (q : ℂ)) =
      Qatlib.Foundations.PureStateMath.permMatrix (binomialGradePermutation t u s) := by
    ext r c
    by_cases h : r = binomialGradePermutation t u s c <;>
      simp [binomialGradeGateRat, Qatlib.Foundations.PureStateMath.permMatrix, h]
  rw [he]
  exact Qatlib.Foundations.PureStateMath.permMatrix_unitary (binomial_grade_permutation_involutive t u s)

end QuantumAlgorithmResearch.MultivarNorm
