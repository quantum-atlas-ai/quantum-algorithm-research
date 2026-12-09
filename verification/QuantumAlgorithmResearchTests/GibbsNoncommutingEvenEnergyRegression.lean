import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenEnergy
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict literal consumers for the filtered physical DLL even-time deviation
chain (file `NoncommutingEvenEnergy.lean`).

Section 1 restates every consumed endpoint with its full literal type under the
original premises only: total Hermiticity of the original word Hamiltonian,
`k > 0` input support bound, incident strength bound `K`, the smallness
premise `|beta| * k * K < 2`, and for the deviation statements the proved
centered window `etaCentered beta (noncommutingPauliSharpRate beta K k) < 1`.
No pairwise commutation, no supplied multiplier `M`, no external `hM` and no
desired comparison appears anywhere.

Section 2 checks the zero-time boundary of the exact even-energy identity for
the complete filtered family.

Section 3 prints the axiom closure of every consumed declaration, which must
stay within the whitelist `{propext, Classical.choice, Quot.sound}`. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
open scoped ComplexInnerProductSpace

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-! ## Section 1: full literal endpoints -/

example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    |(‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
            (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
              (physicalFilteredProposal (pauliProductHamiltonian w J) hH β
                (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ^ 2
        + ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
            (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t)
              (physicalFilteredProposal (pauliProductHamiltonian w J) hH β
                (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ^ 2) / 2
      - ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2| ≤
      (evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) ^ 2 *
            (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) ^ 2
          + 2 * Real.sqrt 2 *
            evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) *
            (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1
              - noncommutingPauliSharpRate β K k * |t|)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2 :=
  kmsCommutatorVector_filteredLocalPauli_evenTimeEnergy_deviation_le
    w J hH β K hK0 k hk1 hk hK hsmall heta Y t

example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |(physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β t
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
        + physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (-t)
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) / 2
      - physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) ^ 2 *
            (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) ^ 2
          + 2 * Real.sqrt 2 *
            evenTimeCoerciveBound β (noncommutingPauliSharpRate β K k) *
            (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1
              - noncommutingPauliSharpRate β K k * |t|)) *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalDllTimePlainEnergy_evenTime_deviation_le_noncommuting
    hn w J hH β K hK0 k hk1 hk hK hsmall heta t X

example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
          - physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      conservativeSignedGaussianBound β (noncommutingPauliSharpRate β K k) *
        (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ :=
  kmsCommutatorVector_filteredLocalPauli_firstIncrement_le
    w J hH β K hK0 k hk1 hk hK hsmall Y t

example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
          + physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t)
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
          - (2 : ℂ) • physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      2 * Real.sqrt 2 *
        conservativeSignedGaussianBound β (noncommutingPauliSharpRate β K k) *
        gaussianCenteredRemainder (noncommutingPauliSharpRate β K k) t *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ :=
  kmsCommutatorVector_filteredLocalPauli_centeredIncrement_le
    w J hH β K hK0 k hk1 hk hK hsmall Y t

/-! ## Section 2: zero-time boundary of the exact identity -/

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (‖kmsCommutatorVector (hermGibbs H hH β)
          (fun p => physicalRealTimeEvolution H hH (0 : ℝ)
            (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ^ 2
        + ‖kmsCommutatorVector (hermGibbs H hH β)
          (fun p => physicalRealTimeEvolution H hH (0 : ℝ)
            (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ^ 2) / 2
      - ‖kmsCommutatorVector (hermGibbs H hH β)
          (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2 = 0 := by
  have hq : (fun p => physicalRealTimeEvolution H hH (0 : ℝ)
      (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)))
      = (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) := by
    funext p
    exact physicalRealTimeEvolution_zero H hH _
  rw [hq]
  ring

/-! ## Section 3: axiom closure -/

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.hilbert_even_energy_identity
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.hilbert_even_energy_abs_le
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsCommutatorVector_filteredLocalPauli_evenEnergy_identity
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsCommutatorVector_localPauli_timeAverage_abs_growth_le
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsCommutatorVector_filteredLocalPauli_firstIncrement_le
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsCommutatorVector_filteredLocalPauli_centeredIncrement_le
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsCommutatorVector_filteredLocalPauli_evenTimeEnergy_deviation_le
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalDllTimePlainEnergy_evenTime_deviation_le_noncommuting
