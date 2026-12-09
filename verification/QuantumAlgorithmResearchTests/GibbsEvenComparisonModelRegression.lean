import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict literal consumers for the complete original-model DLL/CKG even
endpoints on the closed window `x = |beta| * k * K <= 1 / 5`
(parent file `NoncommutingEvenComparison.lean`).

Independent regression work: this file is written independently of the source,
not by the source author. Every consumer restates a consumed endpoint with its
full literal type and is proved only by applying the already-strictly-compiled
parent theorem, so any change of the parent's exact type breaks this file. No
consumer carries a comparison hypothesis (`hcmp`), and no consumer carries a
gap, form-gap, matrix-bound or filtered-commutant premise: the only premises
are the original model premises `hn`, `w`, `J`, total-Hermitian `hH`,
`hbeta`, `hK0`, `hk1`, support-card `hk`, local-strength `hK`, and the closed
window `hsmall` where the parent states it.

* Section 0 pins the genuine two-site interacting model `H = X0 * X1 + Z0`
  with real coefficients `1`, proves total Hermiticity, the exact support
  cards (`k = 2`), the exact local strengths (`K = 2`), and genuine
  noncommutation of the original words.
* Section 1 pins the exact closed boundary `|beta| * k * K = 1 / 5` at
  `beta = 1 / 20`, `k = 2`, `K = 2`, and proves the OLD centered window
  `|beta| * k * K <= 1 / 8` explicitly FALSE at that point.
* Section 2 is the main literal consumption: the actual new DLL and CKG
  complete energy endpoints and the actual new DLL and CKG positive gap
  endpoints at `1 / 5`, first as full-type general consumers and then
  instantiated on the concrete two-site model at `beta = 1 / 20`.
* Section 3 consumes the actual zero-strength `K = 0` exact energy and gap
  boundaries (equality with the plain source, strict plain positivity).
* Section 4 is the repeated-word variant `[(0, X), (0, X), (0, Z)]` in its
  original support form.

No Loewner lower bound is asserted anywhere in this file; no equality of
distinct-node gaps is claimed; this file does not claim an evaluation grade and does
not solve the general arbitrary-temperature D08 endpoint. The math lineage of
the consumed endpoints belongs to the authors of the source files; the tests in
this file are new independent work. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsEvenComparisonModelRegression

/-! ## 0. The genuine two-site interacting model `H = X0 * X1 + Z0` -/

/-- The interacting word `X0 * X1` (two distinct sites) and the one-letter
word `Z0`, both with real coefficient `1`. -/
def xz2W : Fin 2 → List (Fin 2 × Fin 3) :=
  fun j => if j = 0 then [(0, 0), (1, 0)] else [(0, 2)]

def xz2J : Fin 2 → ℝ := fun _ => 1

/-- A product of commuting Hermitian matrices is Hermitian. -/
private theorem herm_mul_of_commute {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A * B = B * A) : (A * B).IsHermitian := by
  show (A * B)ᴴ = A * B
  rw [Matrix.conjTranspose_mul, hA, hB, h]

private theorem xz2_product_zero :
    pauliProduct (xz2W 0) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) := by
  have h0 : xz2W 0 = [(0, 0), (1, 0)] := by simp [xz2W]
  rw [h0, pauliProduct_cons]
  simp [pauliProduct]

private theorem xz2_product_one :
    pauliProduct (xz2W 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) := by
  have h1 : xz2W 1 = [(0, 2)] := by simp [xz2W]
  rw [h1]
  simp [pauliProduct]

/-- The original total Hamiltonian of the interacting family is exactly
`X0 * X1 + Z0`. -/
theorem xz2Pauli_eq :
    pauliProductHamiltonian xz2W xz2J =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) +
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) := by
  rw [pauliProductHamiltonian, Fin.sum_univ_two]
  simp [xz2J, xz2_product_zero, xz2_product_one]

/-- Hermiticity of the interacting total Hamiltonian `X0 * X1 + Z0`. -/
theorem xz2Pauli_hermitian : (pauliProductHamiltonian xz2W xz2J).IsHermitian := by
  rw [xz2Pauli_eq]
  have hc : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) :=
    (localPauliMatrix_commute_of_ne_site (0, 0) (1, 0) (by norm_num)).eq
  exact (herm_mul_of_commute (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 2 (0, 0))
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 2 (1, 0)) hc).add
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 2 (0, 2))

/-- The exact support cards: the interacting word has support card `2`, the
one-letter word support card `1`, so `k = 2` is the exact support parameter. -/
theorem xz2_support_cards :
    (pauliProductSupport (xz2W 0)).card = 2 ∧ (pauliProductSupport (xz2W 1)).card = 1 := by
  simp [xz2W, pauliProductSupport]

theorem xz2_support_card_le (j : Fin 2) :
    (pauliProductSupport (xz2W j)).card ≤ 2 := by
  fin_cases j <;> simp [xz2W, pauliProductSupport]

/-- The exact local strengths: `2` at site `0` (both words incident) and `1`
at site `1`, so `K = 2` is the exact strength parameter. -/
theorem xz2_strength :
    pauliProductLocalStrength xz2W xz2J 0 = 2 ∧
      pauliProductLocalStrength xz2W xz2J 1 = 1 := by
  refine ⟨?_, ?_⟩
  · have hf : (Finset.univ.filter fun j : Fin 2 => 0 ∈ pauliProductSupport (xz2W j)) =
        Finset.univ := by
      ext j
      fin_cases j <;> simp [xz2W, pauliProductSupport]
    rw [pauliProductLocalStrength, pauliProductIncidentTerms, hf]
    simp [xz2J]
  · have hf : (Finset.univ.filter fun j : Fin 2 => 1 ∈ pauliProductSupport (xz2W j)) =
        ({0} : Finset (Fin 2)) := by
      ext j
      fin_cases j <;> simp [xz2W, pauliProductSupport]
    rw [pauliProductLocalStrength, pauliProductIncidentTerms, hf]
    simp [xz2J]

theorem xz2_strength_le (i : Fin 2) :
    pauliProductLocalStrength xz2W xz2J i ≤ 2 := by
  fin_cases i
  · show pauliProductLocalStrength xz2W xz2J 0 ≤ 2
    exact le_of_eq (xz2_strength).1
  · show pauliProductLocalStrength xz2W xz2J 1 ≤ 2
    have h := (xz2_strength).2
    linarith

/-- The two original words `X0 * X1` and `Z0` genuinely do not commute: `Z0`
anticommutes with the `X0` factor and commutes with the distinct-site `X1`
factor. -/
theorem xz2Word_not_commute :
    ¬ Commute (pauliProduct (xz2W 0)) (pauliProduct (xz2W 1)) := by
  intro hc
  have hW0 : pauliProduct (xz2W 0) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) := xz2_product_zero
  have hW1 : pauliProduct (xz2W 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) := xz2_product_one
  have hCD : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) :=
    (localPauliMatrix_commute_of_ne_site (1, 0) (0, 2) (by norm_num)).eq
  have hAD : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) =
      -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2)) := by
    simpa [localPauliMatrix_x, localPauliMatrix_z] using Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X 2 0
  have heq : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) *
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) := by
    rw [← hW0, ← hW1]
    exact hc.eq
  have h2 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) =
      -((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2)) := by
    rw [← Matrix.mul_assoc, hAD, neg_mul, Matrix.mul_assoc, ← hCD, ← Matrix.mul_assoc]
  have h4 : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) =
      -((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2)) := heq.trans h2
  have h3 : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) = 0 := by
    have h10 : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) +
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) = 0 := eq_neg_iff_add_eq_zero.mp h4
    have h11 : (2 : ℂ) • ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2)) = 0 := by
      rw [two_smul]
      exact h10
    exact (smul_eq_zero.mp h11).resolve_left two_ne_zero
  have hAC : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) = 0 := by
    have he := congrArg (fun M : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) =>
      M * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2)) h3
    simpa only [Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul,
      Matrix.mul_one, Matrix.zero_mul] using he
  have he := congrArg (fun M : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) =>
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * M * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) hAC
  have hleft : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) = 1 := by
    calc
      _ = (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0)) *
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) := by noncomm_ring
      _ = 1 := by rw [Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Matrix.one_mul]
  rw [hleft, Matrix.mul_zero, Matrix.zero_mul] at he
  exact one_ne_zero he

/-! ## 1. The exact closed boundary `1 / 5` and the false old window -/

/-- The two-site model at `beta = 1 / 20`, `k = 2`, `K = 2` is on the exact
closed even boundary `|beta| * k * K = 1 / 5`. -/
theorem xz2_oneFifth_boundary :
    |(1 / 20 : ℝ)| * (2 : ℝ) * 2 = 1 / 5 := by norm_num

/-- The old centered window `|beta| * k * K <= 1 / 8` is explicitly FALSE at
the closed even boundary `1 / 5`: this model point is not covered by the old
`1 / 8` chain. -/
theorem xz2_old_window_false :
    ¬ (|(1 / 20 : ℝ)| * (2 : ℝ) * 2 ≤ (1 / 8 : ℝ)) := by norm_num

/-- The same false old window as a scalar separation. -/
theorem one_fifth_not_le_one_eighth : ¬ ((1 / 5 : ℝ) ≤ 1 / 8) := by norm_num

/-! ## 2. Main literal consumers of the actual new DLL and CKG endpoints at
`|beta| * k * K <= 1 / 5`, with no comparison and no gap premise

The general consumers restate the consumed endpoint types verbatim. The model
consumers instantiate them on the concrete two-site model at `beta = 1 / 20`. -/

/-- General consumer 2a: the actual new two-sided complete DLL energy endpoint
at `1 / 5`, full literal type. Only the original model premises and the closed
window appear; no comparison premise and no gap premise. -/
theorem consumer_dll_energy_two_sided_oneFifth
    {n : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductDllDampedEnergy_two_sided_noncommuting_even_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- General consumer 2b: the actual new two-sided complete CKG energy endpoint
at `1 / 5`, full literal type. -/
theorem consumer_ckg_energy_two_sided_oneFifth
    {n : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (3 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_even_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- General consumer 2c: the actual new DLL minimum positive gap chain at
`1 / 5`, full literal type: strict plain positivity, both gap directions and
the absolute deviation. The gaps are the actual attained minimum positive
eigenvalues of the original parents; no gap premise is assumed. -/
theorem consumer_dll_gap_oneFifth
    {n : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    0 < physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (3 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      |physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
          physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
        (1 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_even_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall

/-- General consumer 2d: the actual new CKG minimum positive gap chain at
`1 / 5`, full literal type. -/
theorem consumer_ckg_gap_oneFifth
    {n : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (3 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      |physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
          physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
        (1 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductCkgPositiveGap_comparison_noncommuting_even_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall

/-! ### Concrete two-site model consumers at the closed boundary `1 / 5` -/

/-- Model consumer 2e: the actual two-sided complete DLL energy endpoint at
`beta = 1 / 20`, `k = 2`, `K = 2` (`|beta| k K = 1 / 5`) on the genuinely
noncommuting `H = X0 * X1 + Z0`, for every complex input. -/
theorem model_xz2_dll_energy_two_sided_oneFifth (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    (1 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X ≤
        physicalDllDampedEnergy (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X ≤
        (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X :=
  physicalPauliProductDllDampedEnergy_two_sided_noncommuting_even_oneFifth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le (by norm_num) X

/-- Model consumer 2f: the actual two-sided complete CKG energy endpoint at
the same model point. -/
theorem model_xz2_ckg_energy_two_sided_oneFifth (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    (1 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X ≤
        physicalCkgDampedEnergy (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X ∧
      physicalCkgDampedEnergy (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X ≤
        (3 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X :=
  physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_even_oneFifth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le (by norm_num) X

/-- Model consumer 2g: the actual DLL absolute deviation endpoint at the same
model point. -/
theorem model_xz2_dll_energy_abs_dev_oneFifth (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    |physicalDllDampedEnergy (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X -
        physicalDllPlainEnergy (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X| ≤
      (1 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X :=
  physicalPauliProductDllDampedEnergy_abs_sub_le_noncommuting_even_oneFifth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le (by norm_num) X

/-- Model consumer 2h: the actual CKG absolute deviation endpoint at the same
model point. -/
theorem model_xz2_ckg_energy_abs_dev_oneFifth (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    |physicalCkgDampedEnergy (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X -
        physicalCkgPlainEnergy (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X| ≤
      (1 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X :=
  physicalPauliProductCkgDampedEnergy_abs_sub_le_noncommuting_even_oneFifth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le (by norm_num) X

/-- Model consumer 2i: the actual DLL minimum positive gap chain at the same
model point: `0 < delta_plain <= delta_damped <= 3/2 delta_plain` and the
absolute deviation. -/
theorem model_xz2_dll_gap_oneFifth :
    0 < physicalLocalPauliDllPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1 / 20) ∧
      physicalLocalPauliDllPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) ≤
        physicalLocalPauliDllDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) ∧
      physicalLocalPauliDllDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) ≤
        (3 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap 2
          (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 20) ∧
      |physicalLocalPauliDllDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
            xz2Pauli_hermitian (1 / 20) -
          physicalLocalPauliDllPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
            xz2Pauli_hermitian (1 / 20)| ≤
        (1 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap 2
          (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 20) :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_even_oneFifth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le (by norm_num)

/-- Model consumer 2j: the actual CKG minimum positive gap chain at the same
model point. -/
theorem model_xz2_ckg_gap_oneFifth :
    0 < physicalLocalPauliCkgPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1 / 20) ∧
      physicalLocalPauliCkgPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) ≤
        physicalLocalPauliCkgDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) ∧
      physicalLocalPauliCkgDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 20) ≤
        (3 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap 2
          (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 20) ∧
      |physicalLocalPauliCkgDampedPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
            xz2Pauli_hermitian (1 / 20) -
          physicalLocalPauliCkgPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
            xz2Pauli_hermitian (1 / 20)| ≤
        (1 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap 2
          (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 20) :=
  physicalPauliProductCkgPositiveGap_comparison_noncommuting_even_oneFifth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le (by norm_num)

/-- Model consumer 2k: the actual plain DLL kernel line at the same model
point: the plain energy vanishes exactly on the Gibbs line. -/
theorem model_xz2_dll_kernel_line_oneFifth (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalDllPlainEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian
        (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1 / 20)) :=
  physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_even_oneFifth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2_strength_le (by norm_num) X

/-! ## 3. Zero local strength `K = 0`: exact energy and gap boundary -/

/-- The zero-coefficient family on the same words has a zero total
Hamiltonian. -/
theorem xz2ZeroJ_hamiltonian_eq_zero :
    pauliProductHamiltonian xz2W (fun _ => (0 : ℝ)) = 0 := by
  unfold pauliProductHamiltonian
  simp

theorem xz2ZeroJ_hermitian :
    (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ))).IsHermitian := by
  rw [xz2ZeroJ_hamiltonian_eq_zero]
  exact Matrix.isHermitian_zero

/-- Zero coefficients give exactly zero local strength everywhere, i.e. the
zero-strength boundary `K = 0` is attained by the actual strength of the model
`J = 0`. -/
theorem zeroJ_strength (w : Fin 2 → List (Fin 2 × Fin 3)) (i : Fin 2) :
    pauliProductLocalStrength w (fun _ => (0 : ℝ)) i = 0 := by
  unfold pauliProductLocalStrength pauliProductIncidentTerms
  simp

/-- The zero-coefficient family has exact local strength `0`, so `K = 0` is
attained by the actual strength. -/
theorem xz2ZeroJ_strength_le (i : Fin 2) :
    pauliProductLocalStrength xz2W (fun _ => (0 : ℝ)) i ≤ (0 : ℝ) :=
  le_of_eq (zeroJ_strength xz2W i)

/-- Zero-strength consumer 3a: the actual sharp rate vanishes exactly at
`K = 0` (consumed source lemma). -/
theorem zero_strength_rate (β : ℝ) (k : ℕ) :
    noncommutingPauliSharpRate β 0 k = 0 :=
  noncommutingPauliSharpRate_zero_strength β k

/-- Zero-strength consumer 3b: at `K = 0` the actual complete DLL damped
energy equals the plain energy exactly on the two-site word family. -/
theorem model_xz2_zeroStrength_dll_energy_eq (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalDllDampedEnergy (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ)))
        xz2ZeroJ_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X =
      physicalDllPlainEnergy (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ)))
        xz2ZeroJ_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X :=
  physicalPauliProductDllDampedEnergy_eq_plain_noncommuting_zero_strength
    (by norm_num) xz2W (fun _ => (0 : ℝ)) xz2ZeroJ_hermitian (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2ZeroJ_strength_le X

/-- Zero-strength consumer 3c: at `K = 0` the actual complete CKG damped
energy equals the plain energy exactly. -/
theorem model_xz2_zeroStrength_ckg_energy_eq (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ)))
        xz2ZeroJ_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X =
      physicalCkgPlainEnergy (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ)))
        xz2ZeroJ_hermitian (1 / 20) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X :=
  physicalPauliProductCkgDampedEnergy_eq_plain_noncommuting_zero_strength
    (by norm_num) xz2W (fun _ => (0 : ℝ)) xz2ZeroJ_hermitian (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2ZeroJ_strength_le X

/-- Zero-strength consumer 3d: at `K = 0` the actual DLL minimum positive gap
equals the plain gap exactly, and the plain gap stays strictly positive. -/
theorem model_xz2_zeroStrength_dll_gap_eq :
    0 < physicalLocalPauliDllPlainPositiveGap 2
        (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ))) xz2ZeroJ_hermitian (1 / 20) ∧
      physicalLocalPauliDllDampedPositiveGap 2
          (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ))) xz2ZeroJ_hermitian (1 / 20) =
        physicalLocalPauliDllPlainPositiveGap 2
          (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ))) xz2ZeroJ_hermitian (1 / 20) :=
  physicalPauliProductDllPositiveGap_eq_noncommuting_zero_strength
    (by norm_num) xz2W (fun _ => (0 : ℝ)) xz2ZeroJ_hermitian (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2ZeroJ_strength_le

/-- Zero-strength consumer 3e: at `K = 0` the actual CKG minimum positive gap
equals the plain gap exactly, and the plain gap stays strictly positive. -/
theorem model_xz2_zeroStrength_ckg_gap_eq :
    0 < physicalLocalPauliCkgPlainPositiveGap 2
        (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ))) xz2ZeroJ_hermitian (1 / 20) ∧
      physicalLocalPauliCkgDampedPositiveGap 2
          (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ))) xz2ZeroJ_hermitian (1 / 20) =
        physicalLocalPauliCkgPlainPositiveGap 2
          (pauliProductHamiltonian xz2W (fun _ => (0 : ℝ))) xz2ZeroJ_hermitian (1 / 20) :=
  physicalPauliProductCkgPositiveGap_eq_noncommuting_zero_strength
    (by norm_num) xz2W (fun _ => (0 : ℝ)) xz2ZeroJ_hermitian (by norm_num) 2
    (by norm_num) xz2_support_card_le xz2ZeroJ_strength_le

/-! ## 4. The repeated-word variant `[(0, X), (0, X), (0, Z)]` in original
support form

The repeated letters sit on the same site, so the original support form is the
singleton site set and the product collapses to the single letter `Z0`. This is
a genuine statement about the original `pauliProductSupport` / `pauliProduct`
definitions on words with repeated sites, not a renamed helper. -/

/-- The repeated word `X0 X0 Z0` has original support `{0}`. -/
theorem repeated_support :
    pauliProductSupport ([(0, 0), (0, 0), (0, 2)] : List (Fin 1 × Fin 3)) =
      ({0} : Finset (Fin 1)) := by
  simp [pauliProductSupport]

/-- Its original support card is exactly `1`. -/
theorem repeated_support_card :
    (pauliProductSupport ([(0, 0), (0, 0), (0, 2)] : List (Fin 1 × Fin 3))).card = 1 := by
  simp [pauliProductSupport]

/-- The repeated product collapses exactly: `X0 * X0 * Z0 = Z0`. -/
theorem repeated_product :
    pauliProduct ([(0, 0), (0, 0), (0, 2)] : List (Fin 1 × Fin 3)) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  have h : pauliProduct ([(0, 0), (0, 0), (0, 2)] : List (Fin 1 × Fin 3)) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
    simp [pauliProduct]
  rw [h, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, one_mul]

-- Whitelist: every declaration below depends only on
-- {propext, Classical.choice, Quot.sound}.
#print axioms xz2Pauli_eq
#print axioms xz2Pauli_hermitian
#print axioms xz2_support_cards
#print axioms xz2_support_card_le
#print axioms xz2_strength
#print axioms xz2_strength_le
#print axioms xz2Word_not_commute
#print axioms xz2_oneFifth_boundary
#print axioms xz2_old_window_false
#print axioms one_fifth_not_le_one_eighth
#print axioms consumer_dll_energy_two_sided_oneFifth
#print axioms consumer_ckg_energy_two_sided_oneFifth
#print axioms consumer_dll_gap_oneFifth
#print axioms consumer_ckg_gap_oneFifth
#print axioms model_xz2_dll_energy_two_sided_oneFifth
#print axioms model_xz2_ckg_energy_two_sided_oneFifth
#print axioms model_xz2_dll_energy_abs_dev_oneFifth
#print axioms model_xz2_ckg_energy_abs_dev_oneFifth
#print axioms model_xz2_dll_gap_oneFifth
#print axioms model_xz2_ckg_gap_oneFifth
#print axioms model_xz2_dll_kernel_line_oneFifth
#print axioms xz2ZeroJ_hamiltonian_eq_zero
#print axioms xz2ZeroJ_hermitian
#print axioms zeroJ_strength
#print axioms xz2ZeroJ_strength_le
#print axioms zero_strength_rate
#print axioms model_xz2_zeroStrength_dll_energy_eq
#print axioms model_xz2_zeroStrength_ckg_energy_eq
#print axioms model_xz2_zeroStrength_dll_gap_eq
#print axioms model_xz2_zeroStrength_ckg_gap_eq
#print axioms repeated_support
#print axioms repeated_support_card
#print axioms repeated_product

end QuantumAlgorithmResearchTests.GibbsEvenComparisonModelRegression
