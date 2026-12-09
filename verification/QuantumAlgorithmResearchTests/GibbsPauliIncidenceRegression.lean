import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductIncidence
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Literal consumers of actual physical Pauli words, incidence and the full source comparison. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsPauliIncidence

example (n : ℕ) : pauliWordSupport (0 : PauliBits n) 0 = ∅ := by
  ext i
  simp

example (n : ℕ) (a b : PauliBits n) (i : Fin n) :
    (∑ α : Fin 3, if pauliWordAffected a b (i, α) then (1 : ℝ) else 0) =
      if i ∈ pauliWordSupport a b then 2 else 0 :=
  sum_pauliWordAffected_axes a b i

example (n : ℕ) (a b : PauliBits n) :
    (∑ p : Fin n × Fin 3, if pauliWordAffected a b p then (1 : ℝ) else 0) =
      2 * (pauliWordSupport a b).card :=
  sum_pauliWordAffected a b

example (n : ℕ) (a b : PauliBits n) (p : Fin n × Fin 3) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * physicalPauliWord n a b * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
      if pauliWordAffected a b p then -(physicalPauliWord n a b)
      else physicalPauliWord n a b :=
  localPauliMatrix_conjugate_physicalPauliWord n a b p

example (n : ℕ) (a b : PauliBits n) : ‖physicalPauliWord n a b‖ ≤ 1 :=
  norm_physicalPauliWord_le_one n a b

example (n : ℕ) (q : Fin n × Fin 3) :
    physicalPauliWord n (pauliAxisXBits q) (pauliAxisZBits q) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q :=
  physicalPauliWord_axis q

example (n : ℕ) : pauliProduct ([] : List (Fin n × Fin 3)) = 1 := by
  simp [pauliProduct]

example (n : ℕ) (p : Fin n × Fin 3) :
    ¬ pauliProductAffected p ([] : List (Fin n × Fin 3)) := by
  simp [pauliProductAffected, pauliProductFlip]

example (n : ℕ) (L : List (Fin n × Fin 3)) :
    (∑ p : Fin n × Fin 3, if pauliProductAffected p L then (1 : ℝ) else 0) ≤
      2 * (L.length : ℝ) :=
  sum_pauliProductAffected_le L

example (β K : ℝ) : pauliProductIncidenceConstant β K 0 = 0 := by
  simp [pauliProductIncidenceConstant]

example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    (∑ p : Fin 0 × Fin 3, kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p) ^ 2) = 0 := by
  simp

section Interaction

variable {n : ℕ} {ι : Type*} [Fintype ι]

example (a b : ι → PauliBits n) (J : ι → ℝ) (K : ℝ)
    (hK : ∀ i, pauliLocalStrength a b J i ≤ K) (p : Fin n × Fin 3) :
    ‖incidentHamiltonian (pauliInteractionSum a b J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K :=
  norm_incidentHamiltonian_pauliInteractionSum_le a b J K hK p

example (a b : ι → PauliBits n) (J : ι → ℝ)
    (hpair : ∀ j k, Commute (physicalPauliWord n (a j) (b j))
      (physicalPauliWord n (a k) (b k))) (p : Fin n × Fin 3) :
    Commute (pauliInteractionSum a b J)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliInteractionSum a b J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) :=
  commute_pauliInteractionSum_conjugate a b J hpair p

example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (K : ℝ)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (p : Fin n × Fin 3) :
    ‖incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K :=
  norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK p

example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ k) ^ 4) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalPauliIncidentGradient_le_pauliProductHamiltonian w J hH β K hK0 k hk hpair hK Y

/-- Full physical DLL comparison: neither Fourier moments nor incidence are additional premises. -/
example (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      sechIncidentComparisonConstant β K (pauliProductIncidenceConstant β K k) *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalLocalPauliDll_comparison_of_incidence hn hβ (pauliProductHamiltonian w J) hH
    K (pauliProductIncidenceConstant β K k) (pauliProductIncidenceConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
    (physicalPauliIncidentGradient_le_pauliProductHamiltonian w J hH β K hK0 k hk hpair hK) X

/-- The same complete source bridge yields CKG with precisely the same comparison constant. -/
example (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      sechIncidentComparisonConstant β K (pauliProductIncidenceConstant β K k) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalLocalPauliCkg_comparison_of_incidence hn hβ (pauliProductHamiltonian w J) hH
    K (pauliProductIncidenceConstant β K k) (pauliProductIncidenceConstant_nonneg β K k)
    (commute_pauliProductHamiltonian_conjugate w J hpair)
    (norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK)
    (physicalPauliIncidentGradient_le_pauliProductHamiltonian w J hH β K hK0 k hk hpair hK) X

end Interaction

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.localPauliMatrix_conjugate_physicalPauliWord
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.norm_incidentHamiltonian_pauliInteractionSum_le
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.localPauliMatrix_conjugate_pauliProduct
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliIncidentGradient_le_pauliProductHamiltonian

end QuantumAlgorithmResearchTests.GibbsPauliIncidence
