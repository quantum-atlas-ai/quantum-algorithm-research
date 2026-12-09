module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgGapComparison
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianPhysicalCovariance
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentTimeComparison
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Positive finite time nodes for the complete physical CKG source

Every node is the actual phased Bohr source, proved equal to the original
plain source at the same-H evolved input. All local Pauli proposals, original
normalization, and repeated-frequency cross terms are retained. Any nonzero
nonnegative finite node rule has exactly the Gibbs zero-energy line; no zero
node or high-temperature assumption is needed. Probability weights inherit
the actual plain positive gap as a form lower bound, not a guessed gap.
Quantitative approximation of the continuous sech law is a separate obligation.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ}

theorem physicalRealTimeEvolution_one_nodes (H : Operator D) (hH : H.IsHermitian)
    (t : ℝ) : physicalRealTimeEvolution H hH t 1 = 1 := by
  have he : Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH 1 = 1 := by
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, Matrix.mul_one, hermUnitary_star_mul]
  have hb : bohrEvolution hH.eigenvalues t (1 : Operator D) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [bohrEvolution, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase]
    · simp [bohrEvolution, hij]
  rw [physicalRealTimeEvolution, he, hb]
  calc
    _ = Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH 1) :=
      congrArg (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH) he.symm
    _ = 1 := Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse H hH 1

theorem physicalRealTimeEvolution_smul_nodes (H : Operator D) (hH : H.IsHermitian)
    (t : ℝ) (c : ℂ) (X : Operator D) :
    physicalRealTimeEvolution H hH t (c • X) = c • physicalRealTimeEvolution H hH t X := by
  simp only [physicalRealTimeEvolution, hermEnergyCoordinates_smul,
    bohrEvolution_smul, hermPhysicalCoordinates_smul]

theorem physicalRealTimeEvolution_gibbsRoot_nodes (H : Operator D)
    (hH : H.IsHermitian) (β t : ℝ) :
    physicalRealTimeEvolution H hH t (CFC.sqrt (hermGibbs H hH β)) =
      CFC.sqrt (hermGibbs H hH β) := by
  have hroot : thermalSandwich (hermGibbs H hH β) 1 =
      CFC.sqrt (hermGibbs H hH β) := by
    simp only [thermalSandwich, Matrix.mul_one, fourthRoot_mul_self]
  have h := thermalSandwich_physicalRealTimeEvolution H hH β t 1
  rw [physicalRealTimeEvolution_one_nodes, hroot] at h
  exact h.symm

/-- The complete original CKG source at a single real-time node. -/
noncomputable def physicalCkgTimePlainEnergy {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : P → Operator D) (X : Operator D) : ℝ :=
  ∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
    (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) t
      (hermPhysicalBohrFamily H hH (A p))) X).re

theorem physicalCkgTimePlainEnergy_eq_evolved [NeZero D]
    {P : Type*} [Fintype P] (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : P → Operator D) (X : Operator D) :
    physicalCkgTimePlainEnergy H hH β t A X =
      physicalCkgPlainEnergy H hH β A (physicalRealTimeEvolution H hH (-t) X) := by
  unfold physicalCkgTimePlainEnergy physicalCkgPlainEnergy Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm
  simp_rw [wplainForm_phased_hermPhysicalBohrFamily]

theorem physicalLocalPauliCkgTimePlainEnergy_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  rw [physicalCkgTimePlainEnergy_eq_evolved,
    physicalLocalPauliCkgPlainEnergy_eq_zero_iff hn H hH hβ]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have he := congrArg (physicalRealTimeEvolution H hH t) hc
    rw [physicalRealTimeEvolution_smul_nodes,
      physicalRealTimeEvolution_gibbsRoot_nodes] at he
    simpa only [physicalRealTimeEvolution_neg_inverse_source] using he
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [physicalRealTimeEvolution_smul_nodes,
      physicalRealTimeEvolution_gibbsRoot_nodes]⟩

/-- A finite positive quadrature keeps the full source and its original half-time mass. -/
noncomputable def physicalCkgNodeEnergy {P ι : Type*} [Fintype P] [Fintype ι]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (weights times : ι → ℝ) (X : Operator D) : ℝ :=
  ∑ i, weights i * physicalCkgTimePlainEnergy H hH β (times i) A X

theorem physicalCkgNodeEnergy_nonneg [NeZero D] {P ι : Type*}
    [Fintype P] [Fintype ι] (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (A : P → Operator D) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (X : Operator D) :
    0 ≤ physicalCkgNodeEnergy H hH β A weights times X := by
  apply Finset.sum_nonneg
  intro i _
  rw [physicalCkgTimePlainEnergy_eq_evolved]
  exact mul_nonneg (hw i) (physicalCkgPlainEnergy_nonneg H hH hβ A _)

/-- Any nontrivial nonnegative finite node measure preserves the exact Gibbs line.
No node at time zero, high temperature, or locality assumption is required. -/
theorem physicalLocalPauliCkgNodeEnergy_eq_zero_iff {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  classical
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := hpos
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset ι)) => by
        rw [physicalCkgTimePlainEnergy_eq_evolved]
        exact mul_nonneg (hw j) (physicalCkgPlainEnergy_nonneg H hH hβ
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) _))).mp hz i (Finset.mem_univ i)
    have he := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hi)
    exact (physicalLocalPauliCkgTimePlainEnergy_eq_zero_iff hn H hH hβ (times i) X).mp he
  · intro hc
    apply Finset.sum_eq_zero
    intro i _
    rw [(physicalLocalPauliCkgTimePlainEnergy_eq_zero_iff hn H hH hβ (times i) X).mpr hc,
      mul_zero]

theorem physicalLocalPauliCkgNodeEnergy_pos_off_gibbs {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : ¬ ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β)) :
    0 < physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X := by
  have hz : physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X ≠ 0 :=
    fun h => hX ((physicalLocalPauliCkgNodeEnergy_eq_zero_iff hn H hH hβ
      weights times hw hpos X).mp h)
  exact lt_of_le_of_ne (physicalCkgNodeEnergy_nonneg H hH hβ
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times hw X) (Ne.symm hz)

theorem hsVar_physicalRealTimeEvolution_gibbs_nodes (H : Operator D)
    (hH : H.IsHermitian) (β t : ℝ) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) (physicalRealTimeEvolution H hH t X) =
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X := by
  have hc := hsInner_physicalRealTimeEvolution H hH t
    (CFC.sqrt (hermGibbs H hH β)) X
  rw [physicalRealTimeEvolution_gibbsRoot_nodes] at hc
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar, hsInner_physicalRealTimeEvolution, hc]

/-- The actual plain minimum positive spectrum supplies a lower form bound for
any probability-weighted finite time rule, without any new gap hypothesis. -/
theorem physicalLocalPauliCkgNodeEnergy_plainPositiveGap_lower {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliCkgPlainPositiveGap n H hH β) := by
  intro X
  have hi (i : ι) := physicalLocalPauliCkgPlainPositiveGap_formGap hn H hH hβ
    (physicalRealTimeEvolution H hH (-(times i)) X)
  simp only [hsVar_physicalRealTimeEvolution_gibbs_nodes] at hi
  unfold physicalCkgNodeEnergy
  simp_rw [physicalCkgTimePlainEnergy_eq_evolved]
  calc
    _ = ∑ i, weights i * (physicalLocalPauliCkgPlainPositiveGap n H hH β *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X) := by
      rw [← Finset.sum_mul, hmass, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw i))

end QuantumAlgorithmResearch.GibbsParentHamiltonian
