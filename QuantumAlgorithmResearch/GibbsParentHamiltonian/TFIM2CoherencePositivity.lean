module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherenceEntries
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherenceBounds
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight

@[expose] public section

/-! # Positivity of both actual four-dimensional coherence sectors

The exact physical conjugation equalities are consumed before applying the
four two-dimensional model estimates. The physical hypotheses are positive
`J,h,beta`; the ordered-gap and proposal-normalization facts are the proved
consequences of the actual complete basis and Pauli table.
-/


namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- Both actual minus-character transpose blocks are positive definite,
after the exact complete-parent entry identity is applied. -/
theorem tfim2CohMinusBlock_conjugate_posDef (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) :
    (tfim2CohTransposeBasisᴴ * tfim2CohMinusBlock J h β * tfim2CohTransposeBasis).PosDef := by
  let x := tfim2FullX J h β
  let y := tfim2FullY J β
  let t := tfim2FullT J h
  let u := tfim2FullU J h
  let v := Real.exp (-(y ^ 2) - y)
  have hy : 0 < y := tfim2FullY_pos J β hJ hβ
  have hxy : y < x := tfim2FullY_lt_X J h β hJ hh hβ
  have ht : 0 < t := tfim2FullT_pos J h hJ
  have ht1 : t < 1 := tfim2FullT_lt_one J h hJ hh
  have hu : u ^ 2 + t ^ 2 = 1 := tfim2FullU_sq_add_T_sq J h hJ
  have hpair (tau : ℝ) (hτ : tau = 1 ∨ tau = -1) :
      (tfim2CohXYMinus x y t u tau + tfim2CohZ x t u tau v).PosDef :=
    (tfim2CohXYMinus_posDef x y t u tau hy hxy ht ht1 hu hτ).add
      (tfim2CohZ_posDef x t u tau v ht hτ (Real.exp_pos _).le)
  rw [tfim2CohMinusBlock_conjugate J h β hJ hh]
  exact (tfim2CohJoin_posDef (hpair 1 (Or.inl rfl)) (hpair (-1) (Or.inr rfl))).smul
    (Complex.zero_lt_real.mpr Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos)

/-- Both actual plus-character transpose blocks are positive definite,
with their physical positive `v_plus` diagonal contribution retained. -/
theorem tfim2CohPlusBlock_conjugate_posDef (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) :
    (tfim2CohTransposeBasisᴴ * tfim2CohPlusBlock J h β * tfim2CohTransposeBasis).PosDef := by
  let x := tfim2FullX J h β
  let y := tfim2FullY J β
  let t := tfim2FullT J h
  let u := tfim2FullU J h
  let v := Real.exp (-(y ^ 2) + y)
  have hy : 0 < y := tfim2FullY_pos J β hJ hβ
  have ht : 0 < t := tfim2FullT_pos J h hJ
  have ht1 : t < 1 := tfim2FullT_lt_one J h hJ hh
  have hu : u ^ 2 + t ^ 2 = 1 := tfim2FullU_sq_add_T_sq J h hJ
  have hpair (tau : ℝ) (hτ : tau = 1 ∨ tau = -1) :
      (tfim2CohXYPlus x y t u tau + tfim2CohZ x t u tau v).PosDef :=
    (tfim2CohXYPlus_posDef x y t u tau hy ht ht1 hu hτ).add
      (tfim2CohZ_posDef x t u tau v ht hτ (Real.exp_pos _).le)
  rw [tfim2CohPlusBlock_conjugate J h β hJ hh]
  exact (tfim2CohJoin_posDef (hpair 1 (Or.inl rfl)) (hpair (-1) (Or.inr rfl))).smul
    (Complex.zero_lt_real.mpr Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos)

/-- The complete four-dimensional `E01,E10,E13,E31` sector of the actual
comparison matrix is positive definite on every nonzero complex vector. -/
theorem tfim2CohMinusBlock_posDef (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) : (tfim2CohMinusBlock J h β).PosDef :=
  tfim2Coh_posDef_of_conjugate (tfim2CohMinusBlock_conjugate_posDef J h β hJ hh hβ)

/-- The complete four-dimensional `E02,E20,E23,E32` sector of the actual
comparison matrix is positive definite on every nonzero complex vector. -/
theorem tfim2CohPlusBlock_posDef (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) : (tfim2CohPlusBlock J h β).PosDef :=
  tfim2Coh_posDef_of_conjugate (tfim2CohPlusBlock_conjugate_posDef J h β hJ hh hβ)

/-- The first two transformed coordinates are transpose-even; the last two are transpose-odd. -/
def tfim2CohPairCoord (sigma : Fin 2) : Fin 2 → Fin 4 := ![![0, 1], ![2, 3]] sigma

theorem tfim2CohPairCoord_injective (sigma : Fin 2) :
    Function.Injective (tfim2CohPairCoord sigma) := by
  fin_cases sigma <;> decide

/-- An actual two-dimensional transpose block, selected from the actual
conjugated minus-character sector, is positive definite for either sign. -/
theorem tfim2CohMinusPair_posDef (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) (sigma : Fin 2) :
    ((tfim2CohTransposeBasisᴴ * tfim2CohMinusBlock J h β * tfim2CohTransposeBasis).submatrix
      (tfim2CohPairCoord sigma) (tfim2CohPairCoord sigma)).PosDef :=
  (tfim2CohMinusBlock_conjugate_posDef J h β hJ hh hβ).submatrix
    (tfim2CohPairCoord_injective sigma)

/-- The other two actual transpose blocks are positive definite as well. -/
theorem tfim2CohPlusPair_posDef (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) (sigma : Fin 2) :
    ((tfim2CohTransposeBasisᴴ * tfim2CohPlusBlock J h β * tfim2CohTransposeBasis).submatrix
      (tfim2CohPairCoord sigma) (tfim2CohPairCoord sigma)).PosDef :=
  (tfim2CohPlusBlock_conjugate_posDef J h β hJ hh hβ).submatrix
    (tfim2CohPairCoord_injective sigma)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
