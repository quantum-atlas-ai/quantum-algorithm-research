import QuantumAlgorithmResearch.GibbsParentHamiltonian.StaggeredModeAlgebra
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder

/-- Spectator eigenoperators need no spacing assumption. -/
example {d m : ℕ} (B : Subalgebra ℂ (Operator d)) (D : Operator d) (hD : D ∈ B)
    (X : Fin m → Operator d) (ω : Fin m → ℂ) (hω : Function.Injective ω)
    (hX : ∀ i, D*X i-X i*D=ω i • X i) (hrow : ∑ i, X i ∈ B) (i : Fin m) :
    X i ∈ B := staggered_modes_mem B D hD X ω hω hX hrow i

/-- The real last coefficient in the even-mode contraction can be negative. -/
example {u v g : ℝ} (hu : v ≤ u) (hv : 0 ≤ v) (hg : 0 < g) :
    0 < 1*g/2 + (1+3)*u/4 + (1-3)*v/4 :=
  staggered_even_witness (by norm_num) (by norm_num) hu hv hg

/-- Recovery of the physical bare Pauli axes from the true filtered algebra
is sufficient at zero or nonzero chemical potential; a gap is not an input. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (hgen : ∀ p, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p ∈ Algebra.adjoin ℂ
      (Set.range fun j => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n j)))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalDllPlainEnergy_eq_zero_iff_of_filteredAlgebra hn H hH β hgen X

#print axioms staggered_modes_mem
#print axioms secondSpin_car_contraction
#print axioms staggered_even_witness
#print axioms physicalDllPlainEnergy_eq_zero_iff_of_filteredAlgebra
