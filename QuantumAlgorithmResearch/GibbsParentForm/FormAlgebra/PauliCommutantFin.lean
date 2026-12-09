/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra.PauliCommutant
public import Qatlib.Concepts.GibbsSource.FormAlgebra.PauliCommutantFin

@[expose] public section

/-! Compatibility names for the finite-index Pauli commutant bridge now supplied by Public.
Keep the established entry and its three declaration names for existing consumers. -/

namespace QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra

noncomputable abbrev regIndexEquiv :=
  @Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv

/-- A finitely indexed matrix commuting with all reindexed single-site Pauli X and Z matrices is
a scalar multiple of the identity. -/
theorem singleSitePauli_commutant_scalar_fin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Matrix (Fin (Fintype.card (ι → ZMod 2))) (Fin (Fintype.card (ι → ZMod 2))) ℂ}
    (hX : ∀ i, Z * (Matrix.reindexAlgEquiv ℂ ℂ (regIndexEquiv ι))
        (Qatlib.Concepts.CodingDecoding.CssTesters.cssPauliX (Pi.single i 1))
        = (Matrix.reindexAlgEquiv ℂ ℂ (regIndexEquiv ι))
          (Qatlib.Concepts.CodingDecoding.CssTesters.cssPauliX (Pi.single i 1)) * Z)
    (hZ : ∀ i, Z * (Matrix.reindexAlgEquiv ℂ ℂ (regIndexEquiv ι))
        (Qatlib.Concepts.CodingDecoding.CssTesters.cssPauliZ (Pi.single i 1))
        = (Matrix.reindexAlgEquiv ℂ ℂ (regIndexEquiv ι))
          (Qatlib.Concepts.CodingDecoding.CssTesters.cssPauliZ (Pi.single i 1)) * Z) :
    ∃ c : ℂ, Z = c • (1 : Matrix (Fin (Fintype.card (ι → ZMod 2)))
      (Fin (Fintype.card (ι → ZMod 2))) ℂ) :=
  Qatlib.Concepts.GibbsSource.FormAlgebra.singleSitePauli_commutant_scalar_fin hX hZ

/-- The number of binary registers on `ι` is two to the power of the cardinality of `ι`. -/
theorem card_regIndexEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι :=
  Qatlib.Concepts.GibbsSource.FormAlgebra.card_regIndexEquiv ι

end QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra
