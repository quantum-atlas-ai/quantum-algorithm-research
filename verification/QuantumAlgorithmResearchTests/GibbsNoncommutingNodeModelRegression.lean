import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCkgNodeBounds
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict literal consumers for the noncommuting finite-node upper comparison
(parent file `NoncommutingCkgNodeBounds.lean`).

This file closes the gap that no literal strict consumer
directly applied `NoncommutingCkgNodeBounds`. Every consumer restates a consumed
endpoint with its full literal type and is proved only by applying the
already-strictly-compiled parent theorem, so any change of the parent's exact
type breaks this file. No consumer carries an `hcmp` comparison hypothesis and
no consumer carries a gap, form-gap, matrix-bound or filtered-commutant premise.

* Section 0 pins the original proposal family literally to `P / sqrt(3n)`:
  `normalizedLocalPauli n p = localPauliScale n • localPauliMatrix n p` with
  `localPauliScale n = (sqrt (3 * n))⁻¹` and the `3n` label count.
* Section 1 is the five required literal original-model consumers of the
  complete noncommuting node chain: the time/plain, complete node energy and
  actual node gap endpoints with source-level `hrad` / `heta` in their
  parameter forms, and the explicit oneEighth complete node energy and actual
  node gap endpoints carrying only the original locality (`hk`, `hK`), the
  original centered window `hsmall` and positive / probability weights
  (`hw`, `hmass`). All statements keep the full original `normalizedLocalPauli`
  proposals, the original word Hamiltonian and the original weights/times.
* Section 2 instantiates the chain for the original two-term noncommuting
  models `H = X + Z` (one qubit, words `[(0, 0)]`, `[(0, 2)]`) and
  `H = X0 * X1 + Z0` (two sites, words `[(0, 0), (1, 0)]`, `[(0, 2)]`), with
  literal noncommutation proofs, the closed window boundary `1/8`, and a
  nonuniform real positive weight rule `1/6, 1/3, 1/2` at the distinct nonzero
  times `-1, 1/7, 3`, plus a zero-weight far-away node at time `100`.
  No `CenteredCkgNodeSpectrum` consumer is attempted here (that family is
  covered by its own separate regression, and this file does not depend on
  it), so no spectrum claim is made for the zero-weight node; it only
  exercises the actual weight rule of the consumed node endpoints.
* Section 3 is the no-false-Loewner guard: a literal signed / zero-mass
  separation (the signed rule `2, -1` violates nonnegativity, the all-zero rule
  violates mass one and has no positive weight, and its node energy is
  identically zero, hence admits no positive form / Loewner lower bound). No
  invented counterexample is used, and no lower Loewner bound is asserted
  anywhere in this file.

The math lineage of the recovered centered chain belongs to the previous
authors of the source files; the tests in this file are new independent work. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsNoncommutingNodeModelRegression

/-! ## 0. The original proposals are literally `P / sqrt(3n)` -/

/-- The original proposal family is exactly the normalized local Pauli matrix
`localPauliScale n • localPauliMatrix n p`. -/
theorem normalizedLocalPauli_eq_scaled (n : ℕ) (p : Fin n × Fin 3) :
    Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p = Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p := rfl

/-- The normalization scalar is literally `(sqrt (3 * n))⁻¹`, i.e. the
proposals are `P / sqrt(3n)`. -/
theorem localPauliScale_eq_inv_sqrt (n : ℕ) :
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n = ((Real.sqrt (3 * (n : ℝ)))⁻¹ : ℝ) := rfl

/-- The original proposal index set has exactly `3n` labels. -/
theorem localPauli_labels_card (n : ℕ) : Fintype.card (Fin n × Fin 3) = 3 * n :=
  Qatlib.Concepts.GibbsSource.SourceForms.card_localPauliLabels n

/-- The square of the normalization scalar is exactly `1 / (3n)`. -/
theorem localPauliScale_mul_self_le {n : ℕ} (hn : 0 < n) :
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n * Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n = (((3 * (n : ℝ))⁻¹ : ℝ) : ℂ) :=
  Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale_mul_self hn

/-! ## 1. The five literal original-model consumers, with no `hcmp` and no gap
premise

The general endpoints keep the source-level `hrad` / `heta` parameter forms
only; the explicit oneEighth endpoints carry only the original locality
premises `hk`, `hK`, the original window `hsmall` and the positive /
probability weight premises `hw`, `hmass`. -/

/-- Consumer 1a: the complete CKG time/plain comparison on the original word
model, full literal type. The centered ratio and the rate factor are the
source expressions; `hrad` and `heta` are the source-level parameter forms. -/
theorem consumer_timePlain_le_noncommuting_centered
    {n : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgTimePlainEnergy (pauliProductHamiltonian w J) hH β t
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
          Real.exp (2 * noncommutingPauliSharpRate β K k * |t|)) ) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalCkgTimePlainEnergy_le_noncommuting_centered
    hn w J hH β K hK0 k hk1 hk hK hrad heta t X

/-- Consumer 1b: the complete finite node energy upper comparison on the
original word model, full literal type, summing the actual nonnegative finite
node weights. -/
theorem consumer_nodeEnergy_le_noncommuting_centered
    {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        weights times X ≤
      (∑ i, weights i *
        ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
            Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|)))) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalCkgNodeEnergy_le_noncommuting_centered
    hn w J hH β K hK0 k hk1 hk hK hrad heta weights times hw X

/-- Consumer 1c: the actual minimum positive node gap of a probability
nonnegative rule on the original word model, full literal type. No gap premise
is assumed; the gap is the actual source spectrum gap. -/
theorem consumer_nodeGap_le_noncommuting_centered
    {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (hmass : ∑ i, weights i = 1) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights times ≤
      (∑ i, weights i *
        ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
            Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|)))) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta weights times hw hmass

/-- Consumer 1d: the explicit oneEighth complete node energy comparison on the
original word model, full literal type. Only the original locality, the
original window `x <= 1/8` and nonnegative weights are assumed; `hrad` and
`heta` are derived inside the parent theorem. -/
theorem consumer_nodeEnergy_le_noncommuting_centered_oneEighth
    {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ))
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        weights times X ≤
      (((19 / 17 : ℝ) ^ 2) *
        ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|)) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalCkgNodeEnergy_le_noncommuting_centered_oneEighth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall weights times hw X

/-- Consumer 1e: the explicit oneEighth actual node gap comparison on the
original word model, full literal type, for probability nonnegative weights.
Only the original locality, the original window `x <= 1/8`, nonnegative
weights and mass one are assumed; no gap premise appears. -/
theorem consumer_nodeGap_le_noncommuting_centered_oneEighth
    {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ))
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (hmass : ∑ i, weights i = 1) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights times ≤
      (((19 / 17 : ℝ) ^ 2) *
        ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|)) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_oneEighth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall weights times hw hmass

/-! ## 2. The original two-term noncommuting models -/

/-- The two original one-letter words: `X` at site `0` and `Z` at site `0`. -/
private def xzW : Fin 2 → List (Fin 1 × Fin 3) :=
  fun j => if j = 0 then [(0, 0)] else [(0, 2)]

private def xzJ : Fin 2 → ℝ := fun _ => 1

/-- A square-zero-degenerate involution is impossible on a nonempty matrix
space: `M * M = 1` and `M = 0` force `1 = 0` entrywise. -/
private theorem involution_ne_zero' {D : ℕ} [Nonempty (Fin D)] {M : Operator D}
    (hM : M * M = 1) (h0 : M = 0) : False := by
  obtain ⟨i⟩ := ‹Nonempty (Fin D)›
  have h1 : (1 : Operator D) = 0 := by rw [← hM, h0, zero_mul]
  have h2 := congrArg (fun N : Operator D => N i i) h1
  simp at h2

private theorem xz_pauliProduct_singleton (p : Fin 1 × Fin 3) :
    pauliProduct [p] = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p := by simp [pauliProduct]

/-- The original total Hamiltonian of the two one-letter words with unit
coefficients is exactly `X + Z`. -/
theorem xzPauli_eq :
    pauliProductHamiltonian xzW xzJ =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  rw [pauliProductHamiltonian, Fin.sum_univ_two]
  simp [xzW, xzJ, xz_pauliProduct_singleton]

/-- The total Hamiltonian `X + Z` is Hermitian, derived from the public
Hermiticity of the local Pauli matrices. -/
theorem xzPauli_hermitian : (pauliProductHamiltonian xzW xzJ).IsHermitian := by
  rw [xzPauli_eq]
  exact (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)).add (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2))

private theorem xzW_support_card (j : Fin 2) :
    (pauliProductSupport (xzW j)).card = 1 := by
  fin_cases j <;> simp [xzW, pauliProductSupport]

private theorem xz_strength :
    pauliProductLocalStrength xzW xzJ 0 = 2 := by
  have hf : (Finset.univ.filter fun j => 0 ∈ pauliProductSupport (xzW j)) =
      Finset.univ := by
    ext j
    fin_cases j <;> simp [xzW, pauliProductSupport]
  rw [pauliProductLocalStrength, pauliProductIncidentTerms, hf]
  simp [xzJ]

private theorem xz_strength_le (i : Fin 1) :
    pauliProductLocalStrength xzW xzJ i ≤ 2 := by
  fin_cases i
  show pauliProductLocalStrength xzW xzJ 0 ≤ 2
  rw [xz_strength]

/-- The original two words `X` and `Z` genuinely do not commute; only the
public Pauli sign and involution lemmas are used. -/
theorem xzWord_not_commute :
    ¬ Commute (pauliProduct (xzW 0)) (pauliProduct (xzW 1)) := by
  intro hc
  have hx : pauliProduct (xzW 0) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := by
    simp [xzW, xz_pauliProduct_singleton]
  have hz : pauliProduct (xzW 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
    simp [xzW, xz_pauliProduct_singleton]
  have hX2 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) = 1 :=
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 0)
  have hZ2 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 1 :=
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 2)
  have hzx : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) =
      -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
    simpa [localPauliMatrix_x, localPauliMatrix_z] using Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X 1 0
  have h := hc.eq
  rw [hx, hz] at h
  rw [hzx] at h
  have h7 := congrArg (fun M => Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * M) h
  rw [← Matrix.mul_assoc, hX2, Matrix.one_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc, hX2, Matrix.one_mul] at h7
  have h10 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 0 :=
    eq_neg_iff_add_eq_zero.mp h7
  have h11 : (2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 0 := by
    rw [two_smul]
    exact h10
  exact involution_ne_zero' hZ2
    ((smul_eq_zero.mp h11).resolve_left two_ne_zero)

/-- The centered closed boundary for `H = X + Z`: `|1/16| * 1 * 2 = 1/8`
exactly, so the explicit oneEighth endpoints apply with no slack. -/
theorem xz_centered_boundary :
    |(1 / 16 : ℝ)| * (1 : ℝ) * 2 = 1 / 8 := by norm_num

/-! ### The nonuniform real positive weight rule at distinct nonzero times -/

/-- The actual nonuniform positive weight rule `1/6, 1/3, 1/2`, with a
zero-weight far-away node at label `3`. -/
noncomputable def mdlWeights : Fin 4 → ℝ :=
  fun i => if i = 0 then (1 / 6 : ℝ) else if i = 1 then (1 / 3 : ℝ) else
    if i = 2 then (1 / 2 : ℝ) else 0

/-- The actual distinct nonzero node times `-1, 1/7, 3`; the far-away zero
node sits at time `100`. -/
noncomputable def mdlTimes : Fin 4 → ℝ :=
  fun i => if i = 0 then (-1 : ℝ) else if i = 1 then (1 / 7 : ℝ) else
    if i = 2 then 3 else 100

theorem mdlWeights_nonneg : ∀ i : Fin 4, 0 ≤ mdlWeights i := by
  intro i
  fin_cases i <;> simp [mdlWeights]

theorem mdlWeights_pos_three : 0 < mdlWeights 0 ∧ 0 < mdlWeights 1 ∧ 0 < mdlWeights 2 := by
  simp [mdlWeights]

theorem mdlWeights_far_zero : mdlWeights 3 = 0 := by simp [mdlWeights]

theorem mdlWeights_sum : ∑ i : Fin 4, mdlWeights i = 1 := by
  rw [Fin.sum_univ_four]
  simp [mdlWeights]
  norm_num

theorem mdlTimes_values :
    mdlTimes 0 = (-1 : ℝ) ∧ mdlTimes 1 = (1 / 7 : ℝ) ∧ mdlTimes 2 = (3 : ℝ) ∧
      mdlTimes 3 = (100 : ℝ) := by
  simp [mdlTimes]

theorem mdlTimes_pairwise_distinct : ∀ i j : Fin 4, i ≠ j → mdlTimes i ≠ mdlTimes j := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [mdlTimes] <;> norm_num

theorem mdlTimes_all_nonzero : ∀ i : Fin 4, mdlTimes i ≠ 0 := by
  intro i
  fin_cases i <;> simp [mdlTimes]

/-! ### The literal node model consumers at `H = X + Z` -/

/-- Consumer 2a: the complete node energy oneEighth comparison for the
genuinely noncommuting `H = X + Z` at the closed window boundary
`beta = 1/16`, on the nonuniform positive weight rule at distinct nonzero
times with its zero-weight far-away node, for every complex input. -/
theorem model_xz_nodeEnergy_oneEighth (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalCkgNodeEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16)
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) mdlWeights mdlTimes X ≤
      (((19 / 17 : ℝ) ^ 2) *
        ∑ i, mdlWeights i * Real.exp (2 * noncommutingPauliSharpRate (1 / 16) 2 1 * |mdlTimes i|)) *
        physicalCkgPlainEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16)
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalCkgNodeEnergy_le_noncommuting_centered_oneEighth
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) mdlWeights mdlTimes mdlWeights_nonneg X

/-- Consumer 2b: the actual node gap oneEighth comparison for the same
noncommuting model and the same probability weight rule (mass one). -/
theorem model_xz_nodeGap_oneEighth :
    physicalLocalPauliCkgNodePositiveGap 1 (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian
        (1 / 16) mdlWeights mdlTimes ≤
      (((19 / 17 : ℝ) ^ 2) *
        ∑ i, mdlWeights i * Real.exp (2 * noncommutingPauliSharpRate (1 / 16) 2 1 * |mdlTimes i|)) *
        physicalLocalPauliCkgPlainPositiveGap 1 (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 16) :=
  physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_oneEighth
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) mdlWeights mdlTimes mdlWeights_nonneg mdlWeights_sum

/-- Consumer 2c: the general time/plain endpoint with source-level `hrad` and
derived `heta`, at the same noncommuting model and window boundary, at the
literal nonzero node time `1/7`. -/
theorem model_xz_timePlain_centered (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalCkgTimePlainEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16)
        (1 / 7) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
      ((((1 + etaCentered (1 / 16) (noncommutingPauliSharpRate (1 / 16) 2 1)) /
        (1 - etaCentered (1 / 16) (noncommutingPauliSharpRate (1 / 16) 2 1))) ^ 2 *
          Real.exp (2 * noncommutingPauliSharpRate (1 / 16) 2 1 * |(1 / 7 : ℝ)|)) ) *
        physicalCkgPlainEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16)
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalCkgTimePlainEnergy_le_noncommuting_centered
    (by norm_num) xzW xzJ xzPauli_hermitian (1 / 16) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) (by
      have h := etaCentered_noncommuting_le_one_eighteenth (1 / 16) 2
        (by norm_num) 1 (by norm_num)
      linarith) (1 / 7) X

/-- Consumer 2d: the general complete node energy endpoint with source-level
`hrad` and derived `heta` for the same noncommuting model and rule. -/
theorem model_xz_nodeEnergy_centered (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalCkgNodeEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16)
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) mdlWeights mdlTimes X ≤
      (∑ i, mdlWeights i *
        ((((1 + etaCentered (1 / 16) (noncommutingPauliSharpRate (1 / 16) 2 1)) /
          (1 - etaCentered (1 / 16) (noncommutingPauliSharpRate (1 / 16) 2 1))) ^ 2 *
            Real.exp (2 * noncommutingPauliSharpRate (1 / 16) 2 1 * |mdlTimes i|)))) *
        physicalCkgPlainEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16)
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalCkgNodeEnergy_le_noncommuting_centered
    (by norm_num) xzW xzJ xzPauli_hermitian (1 / 16) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) (by
      have h := etaCentered_noncommuting_le_one_eighteenth (1 / 16) 2
        (by norm_num) 1 (by norm_num)
      linarith) mdlWeights mdlTimes mdlWeights_nonneg X

/-- Consumer 2e: the general actual node gap endpoint with source-level `hrad`
and derived `heta` for the same noncommuting model and probability rule. -/
theorem model_xz_nodeGap_centered :
    physicalLocalPauliCkgNodePositiveGap 1 (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian
        (1 / 16) mdlWeights mdlTimes ≤
      (∑ i, mdlWeights i *
        ((((1 + etaCentered (1 / 16) (noncommutingPauliSharpRate (1 / 16) 2 1)) /
          (1 - etaCentered (1 / 16) (noncommutingPauliSharpRate (1 / 16) 2 1))) ^ 2 *
            Real.exp (2 * noncommutingPauliSharpRate (1 / 16) 2 1 * |mdlTimes i|)))) *
        physicalLocalPauliCkgPlainPositiveGap 1 (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 16) :=
  physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) (by
      have h := etaCentered_noncommuting_le_one_eighteenth (1 / 16) 2
        (by norm_num) 1 (by norm_num)
      linarith) mdlWeights mdlTimes mdlWeights_nonneg mdlWeights_sum

/-! ### The genuinely interacting two-site model `H = X0 * X1 + Z0` -/

/-- The interacting word `X0X1` (two distinct sites) and the one-letter word
`Z0`. -/
private def xz2W : Fin 2 → List (Fin 2 × Fin 3) :=
  fun j => if j = 0 then [(0, 0), (1, 0)] else [(0, 2)]

private def xz2J : Fin 2 → ℝ := fun _ => 1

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

private theorem xz2W_support_card_le (j : Fin 2) :
    (pauliProductSupport (xz2W j)).card ≤ 2 := by
  fin_cases j <;> simp [xz2W, pauliProductSupport]

private theorem xz2_strength_le (i : Fin 2) :
    pauliProductLocalStrength xz2W xz2J i ≤ 2 := by
  have h1 : pauliProductLocalStrength xz2W xz2J i ≤ ∑ j : Fin 2, |xz2J j| := by
    unfold pauliProductLocalStrength pauliProductIncidentTerms
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => abs_nonneg _)
  rw [Fin.sum_univ_two] at h1
  norm_num [xz2J] at h1
  exact h1

/-- The two original words `X0X1` and `Z0` genuinely do not commute: `Z0`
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

/-- The centered closed boundary for the interacting model:
`|1/32| * 2 * 2 = 1/8` exactly. -/
theorem xz2_centered_boundary :
    |(1 / 32 : ℝ)| * (2 : ℝ) * 2 = 1 / 8 := by norm_num

/-- Consumer 2f: the complete node energy oneEighth comparison for the
genuinely interacting `H = X0 * X1 + Z0` at its closed boundary
`beta = 1/32`, `k = 2`, `K = 2`, on the same nonuniform positive weight rule
at distinct nonzero times with its zero-weight far-away node. -/
theorem model_xz2_nodeEnergy_oneEighth (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalCkgNodeEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 32)
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) mdlWeights mdlTimes X ≤
      (((19 / 17 : ℝ) ^ 2) *
        ∑ i, mdlWeights i * Real.exp (2 * noncommutingPauliSharpRate (1 / 32) 2 2 * |mdlTimes i|)) *
        physicalCkgPlainEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 32)
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X :=
  physicalCkgNodeEnergy_le_noncommuting_centered_oneEighth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2W_support_card_le
    xz2_strength_le (by norm_num) mdlWeights mdlTimes mdlWeights_nonneg X

/-- Consumer 2g: the actual node gap oneEighth comparison for the interacting
model and the same probability rule. -/
theorem model_xz2_nodeGap_oneEighth :
    physicalLocalPauliCkgNodePositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1 / 32) mdlWeights mdlTimes ≤
      (((19 / 17 : ℝ) ^ 2) *
        ∑ i, mdlWeights i * Real.exp (2 * noncommutingPauliSharpRate (1 / 32) 2 2 * |mdlTimes i|)) *
        physicalLocalPauliCkgPlainPositiveGap 2 (pauliProductHamiltonian xz2W xz2J)
          xz2Pauli_hermitian (1 / 32) :=
  physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_oneEighth
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2W_support_card_le
    xz2_strength_le (by norm_num) mdlWeights mdlTimes mdlWeights_nonneg mdlWeights_sum

/-- Consumer 2h: the general complete node energy endpoint with source-level
`hrad` and derived `heta` for the interacting model at its closed boundary. -/
theorem model_xz2_nodeEnergy_centered (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalCkgNodeEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 32)
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) mdlWeights mdlTimes X ≤
      (∑ i, mdlWeights i *
        ((((1 + etaCentered (1 / 32) (noncommutingPauliSharpRate (1 / 32) 2 2)) /
          (1 - etaCentered (1 / 32) (noncommutingPauliSharpRate (1 / 32) 2 2))) ^ 2 *
            Real.exp (2 * noncommutingPauliSharpRate (1 / 32) 2 2 * |mdlTimes i|)))) *
        physicalCkgPlainEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 32)
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X :=
  physicalCkgNodeEnergy_le_noncommuting_centered
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (1 / 32) 2 (by norm_num) 2
    (by norm_num) xz2W_support_card_le
    xz2_strength_le (by norm_num) (by
      have h := etaCentered_noncommuting_le_one_eighteenth (1 / 32) 2
        (by norm_num) 2 (by norm_num)
      linarith) mdlWeights mdlTimes mdlWeights_nonneg X

/-! ## 3. No-false-Loewner guard: literal signed / zero-mass separation

These guards pin the exact `hw` / `hpos` / `hmass` premises of the consumed
transfer chain on the actual signed and zero-mass rules; they are literal
separations of the same kind as
`QuantumAlgorithmResearchTests.GibbsPositiveTimeCkgUpperRegression` section 3, and no
invented counterexample is used. No lower Loewner bound `E_nodes >= E0` is
asserted anywhere; the empty-mass node energy is identically zero, so no
positive form lower bound can hold for it. -/

/-- The empty-mass rule: every node weight is zero. -/
noncomputable def w0 : Fin 2 → ℝ := fun _ => (0 : ℝ)

/-- A signed rule with one negative weight. -/
noncomputable def ws : Fin 2 → ℝ := fun i => if i = 0 then (2 : ℝ) else (-1 : ℝ)

/-- Negative (signed) guard: the signed rule `2, -1` violates the nonnegativity
premise `hw`, so the consumed transfer chain cannot be instantiated on signed
rules. -/
theorem guard_signed_rule_not_nonnegative : ¬ ∀ i : Fin 2, 0 ≤ ws i := by
  intro h
  have h1 : (0 : ℝ) ≤ ws 1 := h 1
  simp [ws] at h1
  exact absurd h1 (by norm_num)

/-- Zero-mass (empty) guard: the all-zero rule has total mass zero, so the
mass-one premise `hmass` is false and no positive weight exists. -/
theorem guard_zero_mass_rule_degenerate :
    ∑ i : Fin 2, w0 i = (0 : ℝ) ∧ ∑ i : Fin 2, w0 i ≠ 1 ∧ ¬ ∃ i : Fin 2, 0 < w0 i := by
  refine ⟨?_, ?_, ?_⟩
  · simp [w0]
  · simp [w0]
  · rintro ⟨i, hi⟩
    simp [w0] at hi

/-- No false Loewner lower bound (empty-mass), literal separation: the
empty-mass node energy is identically zero on every input. -/
theorem guard_empty_mass_energy_identically_zero
    {n : ℕ} {ι : Type*} [Fintype ι]
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (weights times : ι → ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hzero : ∀ i, weights i = (0 : ℝ)) :
    physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X = 0 := by
  have hsum : physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X =
      ∑ i : ι, weights i * physicalCkgTimePlainEnergy H hH β (times i)
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := rfl
  rw [hsum]
  exact Finset.sum_eq_zero (fun i _ => by rw [hzero i, zero_mul])

/-- No false Loewner lower bound (empty-mass), negated form: the empty-mass
node energy admits no strict positive lower bound, hence no positive form /
Loewner lower bound can hold for it. -/
theorem guard_empty_mass_no_positive_lower
    {n : ℕ} {ι : Type*} [Fintype ι]
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (times : ι → ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ¬ (0 < physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (fun _ => (0 : ℝ)) times X) := by
  have h := guard_empty_mass_energy_identically_zero H hH β (fun _ => (0 : ℝ)) times X
    (fun _ => rfl)
  rw [h]
  exact lt_irrefl _

/-- No false Loewner lower bound (empty-mass), literal separation against the
plain energy: the empty-mass node energy is exactly zero while the original
complete plain energy is nonnegative, so no positive plain-energy lower bound
`0 < E_plain <= E_nodes` can hold. -/
theorem guard_empty_mass_separates_plain
    {n : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (times : ι → ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (fun _ => (0 : ℝ)) times X = 0 ∧
      0 ≤ physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
        ¬ (0 < physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
            physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
              physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (fun _ => (0 : ℝ)) times X) := by
  have hdim : 1 < Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n := one_lt_localPauliDimension hn
  have : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ) < 1) hdim)
  refine ⟨?_, ?_, ?_⟩
  · exact guard_empty_mass_energy_identically_zero H hH β (fun _ => (0 : ℝ)) times X
      (fun _ => rfl)
  · exact physicalCkgPlainEnergy_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  · rintro ⟨hpos, hle⟩
    have hz := guard_empty_mass_energy_identically_zero H hH β (fun _ => (0 : ℝ)) times X
      (fun _ => rfl)
    rw [hz] at hle
    exact absurd hpos (not_lt.mpr hle)

-- Whitelist: every declaration below depends only on
-- {propext, Classical.choice, Quot.sound}.
#print axioms normalizedLocalPauli_eq_scaled
#print axioms localPauliScale_eq_inv_sqrt
#print axioms localPauli_labels_card
#print axioms localPauliScale_mul_self_le
#print axioms consumer_timePlain_le_noncommuting_centered
#print axioms consumer_nodeEnergy_le_noncommuting_centered
#print axioms consumer_nodeGap_le_noncommuting_centered
#print axioms consumer_nodeEnergy_le_noncommuting_centered_oneEighth
#print axioms consumer_nodeGap_le_noncommuting_centered_oneEighth
#print axioms xzPauli_eq
#print axioms xzPauli_hermitian
#print axioms xzWord_not_commute
#print axioms xz_centered_boundary
#print axioms mdlWeights_nonneg
#print axioms mdlWeights_pos_three
#print axioms mdlWeights_far_zero
#print axioms mdlWeights_sum
#print axioms mdlTimes_values
#print axioms mdlTimes_pairwise_distinct
#print axioms mdlTimes_all_nonzero
#print axioms model_xz_nodeEnergy_oneEighth
#print axioms model_xz_nodeGap_oneEighth
#print axioms model_xz_timePlain_centered
#print axioms model_xz_nodeEnergy_centered
#print axioms model_xz_nodeGap_centered
#print axioms xz2Pauli_eq
#print axioms xz2Pauli_hermitian
#print axioms xz2Word_not_commute
#print axioms xz2_centered_boundary
#print axioms model_xz2_nodeEnergy_oneEighth
#print axioms model_xz2_nodeGap_oneEighth
#print axioms model_xz2_nodeEnergy_centered
#print axioms guard_signed_rule_not_nonnegative
#print axioms guard_zero_mass_rule_degenerate
#print axioms guard_empty_mass_energy_identically_zero
#print axioms guard_empty_mass_no_positive_lower
#print axioms guard_empty_mass_separates_plain

end QuantumAlgorithmResearchTests.GibbsNoncommutingNodeModelRegression
