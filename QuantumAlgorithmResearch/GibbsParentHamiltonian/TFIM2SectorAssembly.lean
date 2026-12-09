module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2PopulationModel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherenceModel
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Reassembly of all sixteen operator coordinates

The four sector coordinate lists are a bijection, not a compression. A
generic matrix with the proved sector support is their exact direct sum.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- The four complete symmetry sectors, retaining their original coordinates. -/
abbrev TFIM2SectorIndex := Fin 6 ⊕ (Fin 4 ⊕ (Fin 4 ⊕ Fin 2))

def tfim2SectorCoord : TFIM2SectorIndex → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4
  | .inl i => tfim2PopulationCoord i
  | .inr (.inl i) => tfim2CohMinusCoord i
  | .inr (.inr (.inl i)) => tfim2CohPlusCoord i
  | .inr (.inr (.inr i)) => tfim2OddCoord i

theorem tfim2SectorCoord_bijective : Function.Bijective tfim2SectorCoord := by
  decide

noncomputable def tfim2SectorEquiv : TFIM2SectorIndex ≃ Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 :=
  Equiv.ofBijective tfim2SectorCoord tfim2SectorCoord_bijective

@[simp] theorem tfim2FullSector_population (i : Fin 6) :
    tfim2FullSector (tfim2PopulationCoord i) = 0 := by
  fin_cases i <;> decide

@[simp] theorem tfim2FullSector_cohMinus (i : Fin 4) :
    tfim2FullSector (tfim2CohMinusCoord i) = 1 := by
  fin_cases i <;> decide

@[simp] theorem tfim2FullSector_cohPlus (i : Fin 4) :
    tfim2FullSector (tfim2CohPlusCoord i) = 2 := by
  fin_cases i <;> decide

@[simp] theorem tfim2FullSector_odd (i : Fin 2) :
    tfim2FullSector (tfim2OddCoord i) = 3 := by
  fin_cases i <;> decide

/-- Two positive semidefinite complex blocks remain positive semidefinite
on the entire direct-sum space. -/
theorem fullDirectSum_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  have hH : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    change (Matrix.fromBlocks A 0 0 B)ᴴ = Matrix.fromBlocks A 0 0 B
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.conjTranspose_apply, Matrix.fromBlocks,
        hA.isHermitian.apply, hB.isHermitian.apply]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH
  intro z
  have h₁ := hA.dotProduct_mulVec_nonneg (fun i => z (.inl i))
  have h₂ := hB.dotProduct_mulVec_nonneg (fun i => z (.inr i))
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks,
    Finset.mul_sum] using add_nonneg h₁ h₂

/-- Exact direct-sum identity from the actual sector-support property. -/
theorem tfim2Sector_submatrix_eq (M : Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) ℂ)
    (hzero : ∀ p q, tfim2FullSector p ≠ tfim2FullSector q → M p q = 0) :
    M.submatrix tfim2SectorCoord tfim2SectorCoord =
      Matrix.fromBlocks (M.submatrix tfim2PopulationCoord tfim2PopulationCoord) 0 0
        (Matrix.fromBlocks (M.submatrix tfim2CohMinusCoord tfim2CohMinusCoord) 0 0
          (Matrix.fromBlocks (M.submatrix tfim2CohPlusCoord tfim2CohPlusCoord) 0 0
            (M.submatrix tfim2OddCoord tfim2OddCoord))) := by
  ext p q
  rcases p with p | p | p | p <;> rcases q with q | q | q | q
  all_goals first | rfl | apply hzero
  all_goals simp [tfim2SectorCoord]

/-- Reassembling all four positive sectors certifies the whole complex
operator space, because the sector map is bijective. -/
theorem tfim2Full_posSemidef_of_sectors (M : Matrix (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) (Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) ℂ)
    (hzero : ∀ p q, tfim2FullSector p ≠ tfim2FullSector q → M p q = 0)
    (h₀ : (M.submatrix tfim2PopulationCoord tfim2PopulationCoord).PosSemidef)
    (h₁ : (M.submatrix tfim2CohMinusCoord tfim2CohMinusCoord).PosSemidef)
    (h₂ : (M.submatrix tfim2CohPlusCoord tfim2CohPlusCoord).PosSemidef)
    (h₃ : (M.submatrix tfim2OddCoord tfim2OddCoord).PosSemidef) : M.PosSemidef := by
  apply (Matrix.posSemidef_submatrix_equiv tfim2SectorEquiv).mp
  change (M.submatrix tfim2SectorCoord tfim2SectorCoord).PosSemidef
  rw [tfim2Sector_submatrix_eq M hzero]
  exact fullDirectSum_posSemidef h₀
    (fullDirectSum_posSemidef h₁ (fullDirectSum_posSemidef h₂ h₃))

end QuantumAlgorithmResearch.GibbsParentHamiltonian
