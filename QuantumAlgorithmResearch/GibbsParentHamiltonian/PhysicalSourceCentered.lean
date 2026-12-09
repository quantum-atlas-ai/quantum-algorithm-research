import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCkgNodeBounds
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Relative even-time deviations at any center of the physical DLL source

Time translation transports the input by the same Hamiltonian. Thus the
original all-input bound at zero gives the identical relative bound around
any center, with the energy at that center on its right-hand side.
-/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- A shift of the time argument acts on the input at the negative center time. -/
theorem physicalDllTimePlainEnergy_add_evolved_input {D : ℕ} [NeZero D]
    {P : Type*} [Fintype P] (H : Operator D) (hH : H.IsHermitian)
    (β s t : ℝ) (A : P → Operator D) (X : Operator D) :
    physicalDllTimePlainEnergy H hH β (s + t) A X =
      physicalDllTimePlainEnergy H hH β t A (physicalRealTimeEvolution H hH (-s) X) := by
  rw [physicalDllTimePlainEnergy_eq_evolved, physicalDllTimePlainEnergy_eq_evolved,
    physicalRealTimeEvolution_add, show -(s + t) = -t + -s by ring]

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Actual relative centered difference in dimensionless time; the hypotheses are
only those of the original noncommuting physical even-time comparison. -/
theorem physicalDllTimePlainEnergy_centered_deviation_scaled
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β : ℝ) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (u h : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |(physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β * (u + h))
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X +
        physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β * (u - h))
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) / 2 -
      physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β * u)
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      noncommutingEvenTimeError β (noncommutingPauliSharpRate β K k) (β * h) *
        physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β * u)
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0 : ℕ) < 1) (one_lt_localPauliDimension hn))
  let H := pauliProductHamiltonian w J
  let A := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n
  let Y := physicalRealTimeEvolution H hH (-(β * u)) X
  have hplus : physicalDllTimePlainEnergy H hH β (β * (u + h)) A X =
      physicalDllTimePlainEnergy H hH β (β * h) A Y := by
    rw [mul_add]
    exact physicalDllTimePlainEnergy_add_evolved_input H hH β (β * u) (β * h) A X
  have hminus : physicalDllTimePlainEnergy H hH β (β * (u - h)) A X =
      physicalDllTimePlainEnergy H hH β (-(β * h)) A Y := by
    rw [mul_sub, sub_eq_add_neg]
    exact physicalDllTimePlainEnergy_add_evolved_input H hH β (β * u) (-(β * h)) A X
  have hcenter : physicalDllTimePlainEnergy H hH β (β * u) A X =
      physicalDllPlainEnergy H hH β A Y :=
    physicalDllTimePlainEnergy_eq_evolved H hH β (β * u) A X
  rw [hplus, hminus, hcenter]
  exact physicalDllTimePlainEnergy_evenTime_deviation_le_noncommuting
    hn w J hH β K hK0 k hk1 hk hK hrad heta (β * h) Y

/-- Closed one-tenth window; neither the center nor the signed displacement is restricted. -/
theorem physicalDllTimePlainEnergy_centered_deviation_scaled_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 10 : ℝ))
    (u h : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |(physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β * (u + h))
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X +
        physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β * (u - h))
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) / 2 -
      physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β * u)
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      noncommutingEvenTimeError β (noncommutingPauliSharpRate β K k) (β * h) *
        physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β * u)
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  obtain ⟨hrad, heta, _⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k
    (show |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ) by linarith only [hsmall])
  exact physicalDllTimePlainEnergy_centered_deviation_scaled
    hn w J hH β K hK0 k hk1 hk hK hrad heta u h X

end QuantumAlgorithmResearch.GibbsParentHamiltonian
