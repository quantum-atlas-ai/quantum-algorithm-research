import QuantumAlgorithmResearch.GibbsParentHamiltonian.CenteredCkgNodeSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingGradientPairing
import QuantumAlgorithmResearch.GibbsParentHamiltonian.LocalPauliNestedCommutator
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization


/-! Strict regression consumers for the centered, time-origin-invariant actual
node spectrum bounds. The rules below have distinct shifted times and
nonuniform weights, one rule keeps an irrelevant zero-weight node at a distant
arbitrary time, and the concrete one-site model is the genuinely noncommuting
`H = X + Z` at `k = 1`, `K = 2`. The exact common-time gap statements are
regressed separately from all estimates: only common-time rules have exact
equality with the plain gap, never a distinct-node rule. Nothing here asserts
a Loewner lower bound or that distinct-node gaps equal the plain gap. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsCenteredCkgNodeSpectrumRegression

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-! ## 1. Shifted nonzero two-node rule with nonuniform weights -/

example (hn : 0 < n) (v : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian v J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (v j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength v J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (a b c : ℝ) :
    physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian v J) hH β ≤
        physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian v J) hH β
          (fun i : Fin 2 => if i = 0 then (2 / 5 : ℝ) else 3 / 5)
          (fun i => if i = 0 then a + 5 else b - 3) ∧
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian v J) hH β
          (fun i : Fin 2 => if i = 0 then (2 / 5 : ℝ) else 3 / 5)
          (fun i => if i = 0 then a + 5 else b - 3) ≤
        ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
          ∑ i : Fin 2, (if i = 0 then (2 / 5 : ℝ) else 3 / 5) *
            Real.exp (2 * noncommutingPauliSharpRate β K k *
              |(if i = 0 then a + 5 else b - 3) - c|)) *
          physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian v J) hH β :=
  physicalLocalPauliCkgNodePositiveGap_two_sided_noncommuting_centered_at_center
    hn v J hH hβ K hK0 k hk1 hk hK hrad heta
    (fun i : Fin 2 => if i = 0 then (2 / 5 : ℝ) else 3 / 5)
    (fun i => if i = 0 then a + 5 else b - 3)
    (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two]) c

/-! ## 2. Nonunit total mass on the actual spectrum (mass 3, two nodes) -/

example (hn : 0 < n) (v : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian v J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (v j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength v J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (c : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian v J) hH β
        (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
        (fun i => if i = 0 then (2 : ℝ) else -3) ≤
      ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
        ∑ i : Fin 2, (if i = 0 then (1 : ℝ) else 2) *
          Real.exp (2 * noncommutingPauliSharpRate β K k *
            |(if i = 0 then (2 : ℝ) else -3) - c|)) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian v J) hH β :=
  physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_at_center
    hn v J hH hβ K hK0 k hk1 hk hK hrad heta
    (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
    (fun i => if i = 0 then (2 : ℝ) else -3)
    (fun i => by fin_cases i <;> norm_num) ⟨0, by norm_num⟩ c

example (hn : 0 < n) (v : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian v J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (v j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength v J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (c T : ℝ) (hT : 0 ≤ T)
    (hwin : ∀ i : Fin 2, 0 < (if i = 0 then (1 : ℝ) else 2) →
      |(if i = 0 then (2 : ℝ) else -3) - c| ≤ T) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian v J) hH β
        (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
        (fun i => if i = 0 then (2 : ℝ) else -3) ≤
      ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
        Real.exp (2 * noncommutingPauliSharpRate β K k * T) * 3) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian v J) hH β :=
  physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_window_mass
    hn v J hH hβ K hK0 k hk1 hk hK hrad heta
    (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
    (fun i => if i = 0 then (2 : ℝ) else -3)
    (fun i => by fin_cases i <;> norm_num) ⟨0, by norm_num⟩ 3
    (by norm_num [Fin.sum_univ_two]) c T hT
    (fun i hi => hwin i hi)

/-! ## 3. Irrelevant zero-weight node at a distant arbitrary time -/

example (hn : 0 < n) (v : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian v J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (v j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength v J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (c d : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian v J) hH β
        (fun i : Fin 3 => if i = 0 then (1 / 2 : ℝ) else if i = 1 then 1 / 2 else 0)
        (fun i => if i = 0 then c + 1 else if i = 1 then c + 2 else d) ≤
      ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
        Real.exp (2 * noncommutingPauliSharpRate β K k * 2)) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian v J) hH β := by
  refine physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_window
    hn v J hH hβ K hK0 k hk1 hk hK hrad heta
    (fun i : Fin 3 => if i = 0 then (1 / 2 : ℝ) else if i = 1 then 1 / 2 else 0)
    (fun i => if i = 0 then c + 1 else if i = 1 then c + 2 else d)
    (fun i => by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_three]; simp; norm_num) c 2
    (by norm_num) ?_
  intro i hi
  fin_cases i <;> simp at hi ⊢

example (hn : 0 < n) (v : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian v J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (v j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength v J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (c d : ℝ) :
    physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian v J) hH β ≤
        physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian v J) hH β
          (fun i : Fin 3 => if i = 0 then (1 / 2 : ℝ) else if i = 1 then 1 / 2 else 0)
          (fun i => if i = 0 then c + 1 else if i = 1 then c + 2 else d) ∧
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian v J) hH β
          (fun i : Fin 3 => if i = 0 then (1 / 2 : ℝ) else if i = 1 then 1 / 2 else 0)
          (fun i => if i = 0 then c + 1 else if i = 1 then c + 2 else d) ≤
        ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
          ∑ i : Fin 3, (if i = 0 then (1 / 2 : ℝ) else if i = 1 then 1 / 2 else 0) *
            Real.exp (2 * noncommutingPauliSharpRate β K k *
              |(if i = 0 then c + 1 else if i = 1 then c + 2 else d) - c|)) *
          physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian v J) hH β :=
  physicalLocalPauliCkgNodePositiveGap_two_sided_noncommuting_centered_at_center
    hn v J hH hβ K hK0 k hk1 hk hK hrad heta
    (fun i : Fin 3 => if i = 0 then (1 / 2 : ℝ) else if i = 1 then 1 / 2 else 0)
    (fun i => if i = 0 then c + 1 else if i = 1 then c + 2 else d)
    (fun i => by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_three]; simp; norm_num) c

/-! ## 4. One-site genuinely noncommuting model `H = X + Z` at `k = 1` -/

private def nodeWord : Fin 2 → List (Fin 1 × Fin 3) :=
  fun j => if j = 0 then [(0, 0)] else [(0, 2)]

private def nodeJ : Fin 2 → ℝ := fun _ => 1

private theorem nodeWord_zero : nodeWord 0 = [(0, 0)] := by
  simp [nodeWord]

private theorem nodeWord_one : nodeWord 1 = [(0, 2)] := by
  simp [nodeWord]

private theorem node_product_zero :
    pauliProduct (nodeWord 0) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := by
  rw [nodeWord_zero]
  simp [pauliProduct]

private theorem node_product_one :
    pauliProduct (nodeWord 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  rw [nodeWord_one]
  simp [pauliProduct]

private theorem node_hk : ∀ j : Fin 2, (pauliProductSupport (nodeWord j)).card ≤ 1 := by
  intro j
  fin_cases j <;> simp [nodeWord_zero, nodeWord_one, pauliProductSupport]

private theorem node_hK : ∀ i : Fin 1, pauliProductLocalStrength nodeWord nodeJ i ≤ 2 := by
  intro i
  have h1 : pauliProductLocalStrength nodeWord nodeJ i ≤ ∑ j : Fin 2, |nodeJ j| := by
    unfold pauliProductLocalStrength pauliProductIncidentTerms
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => abs_nonneg _)
  rw [Fin.sum_univ_two] at h1
  norm_num [nodeJ] at h1
  exact h1

theorem node_hamiltonian_matrix :
    pauliProductHamiltonian nodeWord nodeJ =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  simp [pauliProductHamiltonian, node_product_zero, node_product_one, Fin.sum_univ_two, nodeJ]

theorem node_hamiltonian_hermitian :
    (pauliProductHamiltonian nodeWord nodeJ).IsHermitian := by
  rw [node_hamiltonian_matrix]
  exact (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)).add (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2))

/-- The two interaction words genuinely fail to commute, so this is a
noncommuting local model, not a commuting surrogate. -/
theorem node_not_pairwiseCommute :
    ¬ (pauliProduct (nodeWord 0) * pauliProduct (nodeWord 1) =
        pauliProduct (nodeWord 1) * pauliProduct (nodeWord 0)) := by
  have hnorm : ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ = 1 := by
    have hnormX : ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)‖ = 1 :=
      opNorm_eq_one_of_hermitian_involution _
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 0))
    have hnormZ : ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ = 1 :=
      opNorm_eq_one_of_hermitian_involution _
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2)) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 2))
    have hle : ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ ≤ 1 := by
      calc ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ ≤
            ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)‖ * ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ :=
            norm_mul_le _ _
        _ = 1 * 1 := by rw [hnormX, hnormZ]
        _ = 1 := by ring
    have hunwrap : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)
        = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)
          * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
      rw [Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Matrix.mul_one]
    have hge : (1 : ℝ) ≤ ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ := by
      calc (1 : ℝ) = ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)‖ := hnormX.symm
        _ = ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)
              * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ :=
          congrArg (fun M : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1) => ‖M‖) hunwrap
        _ ≤ ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ *
              ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ := norm_mul_le _ _
        _ = ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ * 1 := by rw [hnormZ]
        _ = ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ := by ring
    exact le_antisymm hle hge
  intro h
  rw [node_product_zero, node_product_one] at h
  have hanti : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)
      = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
    simpa using Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X 1 0
  have hself : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)
      = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) :=
    h.trans hanti
  have hsum : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)
      + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 0 := by
    nth_rewrite 2 [hself]
    rw [add_neg_cancel]
  have hsmul : (2 : ℂ) •
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) = 0 := by
    rw [two_smul]
    exact hsum
  have h0 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 0 :=
    (smul_eq_zero.mp hsmul).resolve_left two_ne_zero
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-- Both actual spectrum directions on `H = X + Z` at `k = 1`, `K = 2`,
`β = 1 / 32`, with distinct times and nonuniform weights. The original model
conditions `x < 2`, `η < 1` are derived concretely, not supplied. -/
example (a b c : ℝ) :
    physicalLocalPauliCkgPlainPositiveGap 1 (pauliProductHamiltonian nodeWord nodeJ)
        node_hamiltonian_hermitian (1 / 32) ≤
        physicalLocalPauliCkgNodePositiveGap 1 (pauliProductHamiltonian nodeWord nodeJ)
          node_hamiltonian_hermitian (1 / 32)
          (fun i : Fin 2 => if i = 0 then (2 / 5 : ℝ) else 3 / 5)
          (fun i => if i = 0 then a else b) ∧
      physicalLocalPauliCkgNodePositiveGap 1 (pauliProductHamiltonian nodeWord nodeJ)
          node_hamiltonian_hermitian (1 / 32)
          (fun i : Fin 2 => if i = 0 then (2 / 5 : ℝ) else 3 / 5)
          (fun i => if i = 0 then a else b) ≤
        ((((1 + etaCentered (1 / 32) (noncommutingPauliSharpRate (1 / 32) 2 1)) /
          (1 - etaCentered (1 / 32) (noncommutingPauliSharpRate (1 / 32) 2 1))) ^ 2) *
          ∑ i : Fin 2, (if i = 0 then (2 / 5 : ℝ) else 3 / 5) *
            Real.exp (2 * noncommutingPauliSharpRate (1 / 32) 2 1 *
              |(if i = 0 then a else b) - c|)) *
          physicalLocalPauliCkgPlainPositiveGap 1 (pauliProductHamiltonian nodeWord nodeJ)
            node_hamiltonian_hermitian (1 / 32) := by
  have hβ : (0 : ℝ) < 1 / 32 := by norm_num
  have hK0 : (0 : ℝ) ≤ 2 := by norm_num
  have hk1 : (0 : ℕ) < 1 := by norm_num
  have hsmall : |(1 / 32 : ℝ)| * ((1 : ℕ) : ℝ) * 2 ≤ (1 / 8 : ℝ) := by norm_num
  have hrad : |(1 / 32 : ℝ)| * ((1 : ℕ) : ℝ) * 2 < 2 := by norm_num
  have heta : etaCentered (1 / 32) (noncommutingPauliSharpRate (1 / 32) 2 1) < 1 := by
    have h := etaCentered_noncommuting_le_one_eighteenth (1 / 32) 2 hK0 1 hsmall
    linarith
  exact physicalLocalPauliCkgNodePositiveGap_two_sided_noncommuting_centered_at_center
    (hn := by norm_num) nodeWord nodeJ node_hamiltonian_hermitian hβ 2 hK0 1 hk1
    node_hk node_hK hrad heta
    (fun i : Fin 2 => if i = 0 then (2 / 5 : ℝ) else 3 / 5)
    (fun i => if i = 0 then a else b)
    (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two]) c

/-- The explicit one-eighth endpoint at the same `H = X + Z` model, centered
at an arbitrary real `c`, with coefficient `(19 / 17)²`. -/
example (a b c : ℝ) :
    physicalLocalPauliCkgNodePositiveGap 1 (pauliProductHamiltonian nodeWord nodeJ)
        node_hamiltonian_hermitian (1 / 32)
        (fun i : Fin 2 => if i = 0 then (2 / 5 : ℝ) else 3 / 5)
        (fun i => if i = 0 then a else b) ≤
      (((19 / 17 : ℝ) ^ 2) *
        ∑ i : Fin 2, (if i = 0 then (2 / 5 : ℝ) else 3 / 5) *
          Real.exp (2 * noncommutingPauliSharpRate (1 / 32) 2 1 *
            |(if i = 0 then a else b) - c|)) *
        physicalLocalPauliCkgPlainPositiveGap 1 (pauliProductHamiltonian nodeWord nodeJ)
          node_hamiltonian_hermitian (1 / 32) := by
  have hβ : (0 : ℝ) < 1 / 32 := by norm_num
  have hK0 : (0 : ℝ) ≤ 2 := by norm_num
  have hk1 : (0 : ℕ) < 1 := by norm_num
  have hsmall : |(1 / 32 : ℝ)| * ((1 : ℕ) : ℝ) * 2 ≤ (1 / 8 : ℝ) := by norm_num
  exact physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_at_center_oneEighth
    (hn := by norm_num) nodeWord nodeJ node_hamiltonian_hermitian hβ 2 hK0 1 hk1
    node_hk node_hK hsmall
    (fun i : Fin 2 => if i = 0 then (2 / 5 : ℝ) else 3 / 5)
    (fun i => if i = 0 then a else b)
    (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two]) c

/-- One-eighth windowed enclosure at the same model: only positive-weight
nodes must satisfy `|t i - c| ≤ T`. -/
example (a b c T : ℝ) (hT : 0 ≤ T)
    (hwin : ∀ i : Fin 2, 0 < (if i = 0 then (2 / 5 : ℝ) else 3 / 5) →
      |(if i = 0 then a else b) - c| ≤ T) :
    physicalLocalPauliCkgNodePositiveGap 1 (pauliProductHamiltonian nodeWord nodeJ)
        node_hamiltonian_hermitian (1 / 32)
        (fun i : Fin 2 => if i = 0 then (2 / 5 : ℝ) else 3 / 5)
        (fun i => if i = 0 then a else b) ≤
      (((19 / 17 : ℝ) ^ 2) * Real.exp (2 * noncommutingPauliSharpRate (1 / 32) 2 1 * T)) *
        physicalLocalPauliCkgPlainPositiveGap 1 (pauliProductHamiltonian nodeWord nodeJ)
          node_hamiltonian_hermitian (1 / 32) := by
  have hβ : (0 : ℝ) < 1 / 32 := by norm_num
  have hK0 : (0 : ℝ) ≤ 2 := by norm_num
  have hk1 : (0 : ℕ) < 1 := by norm_num
  have hsmall : |(1 / 32 : ℝ)| * ((1 : ℕ) : ℝ) * 2 ≤ (1 / 8 : ℝ) := by norm_num
  exact physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_window_oneEighth
    (hn := by norm_num) nodeWord nodeJ node_hamiltonian_hermitian hβ 2 hK0 1 hk1
    node_hk node_hK hsmall
    (fun i : Fin 2 => if i = 0 then (2 / 5 : ℝ) else 3 / 5)
    (fun i => if i = 0 then a else b)
    (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two]) c T hT
    (fun i hi => hwin i hi)

/-! ## 5. Exact common-time gap, separately from all estimates -/

/-- A probability rule at one common time has exactly the original attained
plain positive gap. This is an equality, not an estimate. -/
example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hH β
        (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => t) =
      physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgNodePositiveGap_constant_time hn H hH hβ _
    (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two]) t

/-- A single unit-mass node preserves the actual plain gap exactly even at a
nonzero time; the time need not be zero. -/
example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    physicalLocalPauliCkgNodePositiveGap n H hH β
        (fun _ : Unit => (1 : ℝ)) (fun _ => (37 : ℝ)) =
      physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgNodePositiveGap_singleton hn H hH hβ (37 : ℝ)

#print axioms sum_weighted_exp_window_le
#print axioms physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_at_center
#print axioms physicalLocalPauliCkgNodePositiveGap_two_sided_noncommuting_centered_at_center
#print axioms physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_window
#print axioms physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_window_mass
#print axioms physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_at_center_oneEighth
#print axioms physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_window_oneEighth

end QuantumAlgorithmResearchTests.GibbsCenteredCkgNodeSpectrumRegression
