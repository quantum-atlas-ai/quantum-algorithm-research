import QuantumAlgorithmResearch.GibbsParentHamiltonian.BohrBareObstruction
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! A single unitary Pauli-string coefficient supplies a common unit HS
witness for the large bare form and all three actual clock identities,
even if the witness has Bohr frequency zero due to energy degeneracy. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (p : Fin n × Fin 3)
    (W : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hW : Wᴴ * W = 1) :
    ∃ i j : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n), i ≠ j ∧
      let X := physicalBohrUnit H hH i j
      let A := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n
      let B := sharp (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re = 1 ∧ Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      (Complex.normSq (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner W B / (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n : ℂ)) - 1)/(3*(n:ℝ)) ≤
        ‖frequencyHSVector (fun q => parentFactor (hermGibbs H hH β) (A q) X)‖^2 ∧
      physicalDllDampedEnergy H hH β A X = physicalDllPlainEnergy H hH β A X ∧
      physicalCkgDampedEnergy H hH β A X = physicalCkgPlainEnergy H hH β A X ∧
      physicalCkgPlainEnergy H hH β A X = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy H hH β A X := by
  obtain ⟨i,j,hij,hrow⟩ := exists_bohrUnit_large_normalized_bare_gradient hn H hH β p _
    (normalized_unitary_coefficient_le_HS W _ hW)
  have ⟨hunit, horth, hbohr⟩ := physicalBohrUnit_properties H hH β i j hij
  exact ⟨i,j,hij,hunit,horth,hrow,
    physicalDllDampedEnergy_eq_plain_of_bohr H hH hβ _ _ hbohr,
    physicalCkgDampedEnergy_eq_plain_of_bohr H hH hβ _ _ hbohr,
    physicalCkgPlainEnergy_eq_ckgC_mul_dll_of_bohr H hH β _ _ hbohr⟩

/-- An arbitrarily large off-diagonal coefficient cannot be canceled by *any*
right multiplier; this tests the direction of the chosen matrix unit. -/
example (s : ℂ) (C : Operator 2) :
    let X : Operator 2 := matUnit 1 0 1
    let T := matUnit 0 1 s * X - X * C
    Complex.normSq s ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner T T).re := by
  simpa [Fin.sum_univ_two, matUnit_apply] using
    bare_matUnit_row_energy_ge_column (matUnit 0 1 s) C 1 0
