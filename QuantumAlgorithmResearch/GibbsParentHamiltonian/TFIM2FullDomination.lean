module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2SectorAssembly
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2PopulationEntries
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherencePositivity
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Complete two-site TFIM parent domination

All four actual symmetry sectors are reassembled on the original sixteen
complex matrix-unit coordinates. No positive-matrix premise or spectral
compression appears in the physical endpoint.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- The actual complete comparison `(3/2) H0 - Hg` is positive semidefinite
for the interacting two-site TFIM with all six equal-weight Pauli proposals. -/
theorem tfim2FullDifferenceMatrix_posSemidef (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) :
    (tfim2FullDifferenceMatrix J h β).PosSemidef := by
  apply tfim2Full_posSemidef_of_sectors
    (tfim2FullDifferenceMatrix J h β) (tfim2FullDifferenceMatrix_off_sector J h β)
  · exact tfim2PopulationDifferenceBlock_posSemidef J h β hJ hh
  · exact (tfim2CohMinusBlock_posDef J h β hJ hh hβ).posSemidef
  · exact (tfim2CohPlusBlock_posDef J h β hJ hh hβ).posSemidef
  · exact (tfim2OddDifferenceBlock_posDef J h β hJ.ne').posSemidef

/-- The full physical Rayleigh comparison holds for every complex
sixteen-coordinate vector, including population-coherence combinations. -/
theorem tfim2FullDampedMatrix_rayleigh_le (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 → ℂ) :
    (star z ⬝ᵥ (tfim2FullDampedMatrix J h β *ᵥ z)).re ≤
      (3 / 2 : ℝ) * (star z ⬝ᵥ (tfim2FullPlainMatrix J h β *ᵥ z)).re := by
  have hp := (tfim2FullDifferenceMatrix_posSemidef J h β hJ hh hβ).dotProduct_mulVec_nonneg z
  have hre : 0 ≤ (star z ⬝ᵥ (tfim2FullDifferenceMatrix J h β *ᵥ z)).re :=
    (Complex.nonneg_iff.mp hp).1
  have he : star z ⬝ᵥ (tfim2FullDifferenceMatrix J h β *ᵥ z) =
      (3 / 2 : ℂ) * (star z ⬝ᵥ (tfim2FullPlainMatrix J h β *ᵥ z)) -
        star z ⬝ᵥ (tfim2FullDampedMatrix J h β *ᵥ z) := by
    simp only [tfim2FullDifferenceMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [he] at hre
  norm_num [Complex.sub_re, Complex.mul_re, Complex.div_re, Complex.div_im] at hre
  linarith

end QuantumAlgorithmResearch.GibbsParentHamiltonian
