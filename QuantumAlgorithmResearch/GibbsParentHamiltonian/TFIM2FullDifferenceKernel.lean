module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2FullDomination
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2PopulationActualKernel
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Exact full-space kernel of the physical comparison

The three strictly positive coherence sectors have zero kernel. The entire
six-dimensional remaining sector has the actual Gibbs line as its kernel.
The bijective sector coordinates transfer these statements to every complex
operator coordinate without imposing a reality or symmetry restriction.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

private theorem fullPosDef_mulVec_zero {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosDef) (z : n → ℂ) (hz : M *ᵥ z = 0) : z = 0 := by
  by_contra hn
  have hp := hM.dotProduct_mulVec_pos hn
  rw [hz, dotProduct_zero] at hp
  exact lt_irrefl 0 hp

/-- Reindexing all sixteen coordinates commutes with the actual matrix action. -/
theorem tfim2Sector_mulVec (M : Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) ℂ)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 → ℂ) :
    M.submatrix tfim2SectorCoord tfim2SectorCoord *ᵥ (z ∘ tfim2SectorCoord) =
      (M *ᵥ z) ∘ tfim2SectorCoord := by
  change M.submatrix tfim2SectorEquiv tfim2SectorEquiv *ᵥ (z ∘ tfim2SectorEquiv) =
    (M *ᵥ z) ∘ tfim2SectorEquiv
  rw [Matrix.submatrix_mulVec_equiv]
  have hc : (z ∘ tfim2SectorEquiv) ∘ tfim2SectorEquiv.symm = z := by
    funext p
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [hc]

/-- The actual full comparison matrix has precisely one complex Gibbs direction. -/
theorem tfim2FullDifferenceMatrix_kernel (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 → ℂ) :
    tfim2FullDifferenceMatrix J h β *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • tfim2FullGibbsVector J h β := by
  constructor
  · intro hz
    have hs := tfim2Sector_mulVec (tfim2FullDifferenceMatrix J h β) z
    rw [hz] at hs
    rw [tfim2Sector_submatrix_eq _ (tfim2FullDifferenceMatrix_off_sector J h β)] at hs
    have hp : tfim2PopulationDifferenceBlock J h β *ᵥ
        (fun i => z (tfim2PopulationCoord i)) = 0 := by
      funext i
      have hi := congrFun hs (Sum.inl i)
      simpa [tfim2PopulationDifferenceBlock, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks, tfim2SectorCoord, Function.comp_def] using hi
    have hm : tfim2CohMinusBlock J h β *ᵥ
        (fun i => z (tfim2CohMinusCoord i)) = 0 := by
      funext i
      have hi := congrFun hs (Sum.inr (Sum.inl i))
      simpa [tfim2CohMinusBlock, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks, tfim2SectorCoord, Function.comp_def] using hi
    have hc : tfim2CohPlusBlock J h β *ᵥ
        (fun i => z (tfim2CohPlusCoord i)) = 0 := by
      funext i
      have hi := congrFun hs (Sum.inr (Sum.inr (Sum.inl i)))
      simpa [tfim2CohPlusBlock, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks, tfim2SectorCoord, Function.comp_def] using hi
    have ho : tfim2OddDifferenceBlock J h β *ᵥ
        (fun i => z (tfim2OddCoord i)) = 0 := by
      funext i
      have hi := congrFun hs (Sum.inr (Sum.inr (Sum.inr i)))
      simpa [tfim2OddDifferenceBlock, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks, tfim2SectorCoord, Function.comp_def] using hi
    obtain ⟨c, hpop⟩ := (tfim2PopulationDifferenceBlock_kernel J h β hJ hh _).mp hp
    have hminus := fullPosDef_mulVec_zero (tfim2CohMinusBlock_posDef J h β hJ hh hβ) _ hm
    have hplus := fullPosDef_mulVec_zero (tfim2CohPlusBlock_posDef J h β hJ hh hβ) _ hc
    have hodd := fullPosDef_mulVec_zero (tfim2OddDifferenceBlock_posDef J h β hJ.ne') _ ho
    have hgminus (i : Fin 4) : tfim2FullGibbsVector J h β (tfim2CohMinusCoord i) = 0 := by
      fin_cases i <;> rfl
    have hgplus (i : Fin 4) : tfim2FullGibbsVector J h β (tfim2CohPlusCoord i) = 0 := by
      fin_cases i <;> rfl
    have hgodd (i : Fin 2) : tfim2FullGibbsVector J h β (tfim2OddCoord i) = 0 := by
      fin_cases i <;> rfl
    refine ⟨c, ?_⟩
    funext p
    obtain ⟨s, rfl⟩ := tfim2SectorCoord_bijective.2 p
    rcases s with i | i | i | i
    · exact congrFun hpop i
    · simpa only [tfim2SectorCoord, Pi.smul_apply, smul_eq_mul, hgminus,
        mul_zero] using! congrFun hminus i
    · simpa only [tfim2SectorCoord, Pi.smul_apply, smul_eq_mul, hgplus,
        mul_zero] using! congrFun hplus i
    · simpa only [tfim2SectorCoord, Pi.smul_apply, smul_eq_mul, hgodd,
        mul_zero] using! congrFun hodd i
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, (tfim2FullDifferenceMatrix_gibbs J h β).2, smul_zero]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
