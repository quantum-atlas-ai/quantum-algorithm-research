import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductIncidenceNodup
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily


/-! Literal consumers of the site-distinct physical incidence estimate. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsPauliIncidenceNodupRegression

variable {n : ℕ} {ι : Type*} [Fintype ι]

-- No positivity, Hermitian-input or commuting-input premise enters this counting step.
example (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (L : List (Fin n × Fin 3))
    (hnodup : (L.map Prod.fst).Nodup) :
    (∑ r ∈ Finset.range L.length,
      kmsNorm ρ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))[r]! * Y -
        Y * (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))[r]!) ^ 2) ≤
      ∑ i ∈ pauliProductSupport L, pauliSiteGradient ρ Y i :=
  pauliProduct_letterGradient_le_support_of_nodup ρ Y L hnodup

example {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (L : List (Fin n × Fin 3)) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (M : ℝ) (hM : 1 ≤ M) (k : ℕ) (hk : L.length ≤ k)
    (hnodup : (L.map Prod.fst).Nodup)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) ^ 2 ≤
      ((k : ℝ) * (M ^ (k - 1)) ^ 2) *
        ∑ i ∈ pauliProductSupport L, pauliSiteGradient ρ Y i :=
  kmsNorm_pauliProduct_commutator_sq_le_support_nodup hρ L Y M hM k hk hnodup hsharp hflat

-- The final coefficient is expanded; beta is any real number and n may be zero.
example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (2 * (k : ℝ) ^ 2 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  simpa only [pauliProductIncidenceNodupConstant] using
    physicalPauliIncidentGradient_le_pauliProductHamiltonian_nodup
      w J hH β K hK0 k hk hpair hK hnodup Y

example (β : ℝ) (k : ℕ) : pauliProductIncidenceNodupConstant β 0 k = 0 := by
  simp [pauliProductIncidenceNodupConstant]

example (β K : ℝ) : pauliProductIncidenceNodupConstant β K 0 = 0 := by
  simp [pauliProductIncidenceNodupConstant]

example (β K : ℝ) : pauliProductIncidenceNodupConstant β K 1 = 2 * K ^ 2 := by
  simp [pauliProductIncidenceNodupConstant]

example (β K : ℝ) (k : ℕ) :
    pauliProductIncidenceNodupConstant (-β) K k = pauliProductIncidenceNodupConstant β K k := by
  simp [pauliProductIncidenceNodupConstant]

example (p : Fin n × Fin 3) : (([p] : List (Fin n × Fin 3)).map Prod.fst).Nodup := by
  simp

example : (([] : List (Fin 0 × Fin 3)).map Prod.fst).Nodup := by
  decide

-- Distinct labels do not suffice: the required property is distinct sites.
example : ([(0, 0), (0, 1)] : List (Fin 1 × Fin 3)).Nodup := by
  decide

example : ¬ (([(0, 0), (0, 1)] : List (Fin 1 × Fin 3)).map Prod.fst).Nodup := by
  decide

-- Even a word which simplifies to identity does not acquire a false list premise.
example : ¬ (([(0, 0), (0, 0)] : List (Fin 1 × Fin 3)).map Prod.fst).Nodup := by
  decide

example : (([(0, 0), (1, 0)] : List (Fin 2 × Fin 3)).map Prod.fst).Nodup := by
  decide

#print axioms pauliProduct_letterGradient_le_support_of_nodup
#print axioms kmsNorm_pauliProduct_commutator_sq_le_support_nodup
#print axioms pauliProduct_incidentGradient_le_of_multipliers_nodup
#print axioms physicalPauliIncidentGradient_le_pauliProductHamiltonian_nodup

end QuantumAlgorithmResearchTests.GibbsPauliIncidenceNodupRegression
