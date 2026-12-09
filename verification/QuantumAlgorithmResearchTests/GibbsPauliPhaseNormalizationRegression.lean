import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductPhaseNormalization
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductNormalizedIncidence
import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingPauliNormalizedComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductNormalizedHighTemperature
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Independent consumers of the phase-normalized Pauli-word modules

Concrete regression suite for `PauliProductPhaseNormalization`,
`PauliProductNormalizedIncidence`, `CommutingPauliNormalizedComparison` and
`PauliProductNormalizedHighTemperature`.

Everything below reuses the original real operators (`localPauliMatrix`,
`pauliProduct`, `pauliProductHamiltonian`, `hermGibbs`); no toy replacements
are introduced and no assumption implying the target theorems is added.
The suite covers:

- explicit and derived phase normalization for `XY`, `YX`, `XX`, `XXZ`
  and the empty word, with support and length control;
- the zero-site regime (`n = 0`, where every word is the empty word);
- repeated-letter words and distinct labels at the same site, whose
  site-lists are provably *not* `Nodup`, so the old nodup premise is
  genuinely unavailable while the normalized theorems still apply;
- a two-term model of anti-Hermitian words `XY` and `YX` with real equal
  coefficients whose total Hamiltonian is exactly zero, and a nonzero
  repeated-letter `XXZ` model, both driven through the unchanged-`H`
  full DLL/CKG energy and attained-positive-gap consumers, including the
  temperature endpoint `|β| * K * k = 1/4`.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsPauliPhaseNormalizationRegression

variable {n : ℕ}

/-! ## Concrete word algebra, computed independently of the new modules -/

theorem pauliProduct_empty : pauliProduct ([] : List (Fin n × Fin 3)) = 1 := by
  simp [pauliProduct]

/-- The repeated-word product `X_i X_i` is exactly the identity. -/
theorem pauliProduct_XX (i : Fin n) :
    pauliProduct [(i, 0), (i, 0)] = (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) := by
  simp only [pauliProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  exact Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n (i, 0)

/-- `X_i Y_i = i Z_i` as an ordered physical word product. -/
theorem pauliProduct_XY (i : Fin n) :
    pauliProduct [(i, 0), (i, 1)] = Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i := by
  simp only [pauliProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, localPauliMatrix_x, localPauliMatrix_y]
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY, Matrix.mul_smul, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliX_self_mul, one_mul]

/-- `Y_i X_i = -i Z_i` as an ordered physical word product. -/
theorem pauliProduct_YX (i : Fin n) :
    pauliProduct [(i, 1), (i, 0)] = -Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i := by
  simp only [pauliProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, localPauliMatrix_x, localPauliMatrix_y]
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY, Matrix.smul_mul, Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X,
    mul_neg, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliX_self_mul, one_mul, smul_neg, neg_smul]

/-- The repeated-letter nonzero word `X_i X_i Z_i` equals `Z_i`. -/
theorem pauliProduct_XXZ (i : Fin n) :
    pauliProduct [(i, 0), (i, 0), (i, 2)] = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i := by
  simp only [pauliProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, localPauliMatrix_z]
  rw [← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, one_mul]

/-- The `XY` phase identity against the site-distinct word `[(i, 2)]`. -/
theorem pauliProduct_XY_word (i : Fin n) :
    pauliProduct [(i, 0), (i, 1)] = Complex.I • pauliProduct [(i, 2)] := by
  rw [pauliProduct_XY]
  simp [pauliProduct]

/-- The `YX` phase identity against the site-distinct word `[(i, 2)]`. -/
theorem pauliProduct_YX_word (i : Fin n) :
    pauliProduct [(i, 1), (i, 0)] = -Complex.I • pauliProduct [(i, 2)] := by
  rw [pauliProduct_YX]
  simp [pauliProduct]

/-- Support computation for the two-letter same-site words. -/
theorem pauliProductSupport_XY (i : Fin n) :
    pauliProductSupport [(i, 0), (i, 1)] = ({i} : Finset (Fin n)) := by
  simp [pauliProductSupport]

/-- Both orderings of two distinct letters at one site are anti-Hermitian:
unit phases `± i` in front of the Hermitian `Z_i`. -/
example (i : Fin n) :
    (pauliProduct [(i, 0), (i, 1)])ᴴ = -(pauliProduct [(i, 0), (i, 1)]) := by
  rw [pauliProduct_XY, Matrix.conjTranspose_smul, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_isHermitian n i]
  simp [Complex.conj_I]

example (i : Fin n) :
    (pauliProduct [(i, 1), (i, 0)])ᴴ = -(pauliProduct [(i, 1), (i, 0)]) := by
  rw [pauliProduct_YX, Matrix.conjTranspose_smul, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_isHermitian n i]
  simp [Complex.conj_I]

/-! ## Words with repeated sites are genuinely not `Nodup` -/

/-- Distinct labels at the *same* site: the site list is `[i, i]`, not `Nodup`,
so the site-distinct premise of the old nodup theorems is unavailable here. -/
example (i : Fin n) :
    ¬ (([(i, 0), (i, 1)] : List (Fin n × Fin 3)).map Prod.fst).Nodup := by
  intro h
  rcases List.nodup_cons.mp h with ⟨h1, _⟩
  exact h1 (by simp)

/-- The repeated-letter word `XXZ` also fails site-distinctness. -/
example (i : Fin n) :
    ¬ (([(i, 0), (i, 0), (i, 2)] : List (Fin n × Fin 3)).map Prod.fst).Nodup := by
  intro h
  rcases List.nodup_cons.mp h with ⟨h1, _⟩
  exact h1 (by simp)

/-! ## Phase normalization: explicit witnesses and derived consequences -/

/-- The full conclusion of `pauliProduct_exists_phase_normalization` for `XY`
holds with the expected explicit witnesses: phase `i`, word `[(i, 2)]`,
no length increase and no new site. -/
example (i : Fin n) :
    ‖(Complex.I : ℂ)‖ = 1 ∧
      (([(i, 2)] : List (Fin n × Fin 3)).map Prod.fst).Nodup ∧
      [(i, 2)].length ≤ [(i, 0), (i, 1)].length ∧
      pauliProductSupport [(i, 2)] ⊆ pauliProductSupport [(i, 0), (i, 1)] ∧
      pauliProduct [(i, 0), (i, 1)] = Complex.I • pauliProduct [(i, 2)] := by
  exact ⟨by simp, by simp, by simp, by simp [pauliProductSupport], pauliProduct_XY_word i⟩

/-- Derived from the module's own existential at the non-`Nodup` word `XY`:
a unit phase, a site-distinct representative of length at most two with
support inside `{i}`, whose product is the phase times `Z_i`. -/
example (i : Fin n) :
    ∃ (z : ℂ) (R : List (Fin n × Fin 3)),
      ‖z‖ = 1 ∧ (R.map Prod.fst).Nodup ∧ R.length ≤ 2 ∧
      pauliProductSupport R ⊆ ({i} : Finset (Fin n)) ∧
      pauliProduct [(i, 0), (i, 1)] = z • pauliProduct R ∧
      z • pauliProduct R = Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i := by
  obtain ⟨z, R, hz, hR, hlen, hsupp, hprod⟩ :=
    pauliProduct_exists_phase_normalization [(i, 0), (i, 1)]
  rw [pauliProductSupport_XY] at hsupp
  exact ⟨z, R, hz, hR, hlen, hsupp, hprod, by rw [← hprod, pauliProduct_XY]⟩

/-- Derived at the repeated word `XX`: the representative collapses the word
to a phase times a word with `z • pauliProduct R = 1`. -/
example (i : Fin n) :
    ∃ (z : ℂ) (R : List (Fin n × Fin 3)),
      ‖z‖ = 1 ∧ R.length ≤ 2 ∧
      pauliProduct [(i, 0), (i, 0)] = z • pauliProduct R ∧ z • pauliProduct R = 1 := by
  obtain ⟨z, R, hz, _, hlen, _, hprod⟩ :=
    pauliProduct_exists_phase_normalization [(i, 0), (i, 0)]
  exact ⟨z, R, hz, hlen, hprod, by rw [← hprod, pauliProduct_XX]⟩

/-- Empty word: the normalization existential holds with empty support. -/
example :
    ∃ (z : ℂ) (R : List (Fin n × Fin 3)),
      ‖z‖ = 1 ∧ R.length ≤ 0 ∧
      pauliProductSupport R ⊆ (∅ : Finset (Fin n)) ∧
      pauliProduct ([] : List (Fin n × Fin 3)) = z • pauliProduct R := by
  obtain ⟨z, R, hz, _, hlen, hsupp, hprod⟩ :=
    pauliProduct_exists_phase_normalization []
  exact ⟨z, R, hz, hlen, hsupp.trans (by simp [pauliProductSupport]), hprod⟩

/-! ## The zero-site regime -/

/-- With zero sites every word is the empty word, so the normalized
representative is empty as well. -/
example (L : List (Fin 0 × Fin 3)) :
    ∃ (z : ℂ) (R : List (Fin 0 × Fin 3)),
      ‖z‖ = 1 ∧ R = [] ∧ pauliProduct L = z • pauliProduct R := by
  have hL : L = [] := by
    cases L with
    | nil => rfl
    | cons p _ => exact Fin.elim0 p.1
  obtain ⟨z, R, hz, _, hlen, _, hprod⟩ := pauliProduct_exists_phase_normalization L
  rw [hL, List.length_nil] at hlen
  exact ⟨z, R, hz, List.eq_nil_of_length_eq_zero (by omega), hprod⟩

/-! ## The commutator-norm phase invariance at a concrete word -/

/-- Scaling the `XY` word by the unit phase `i` leaves the actual KMS
commutator norm unchanged, for every state and every observable. -/
example (i : Fin n) (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    kmsNorm ρ (pauliProduct [(i, 0), (i, 1)] * Y - Y * pauliProduct [(i, 0), (i, 1)]) =
      kmsNorm ρ (pauliProduct [(i, 2)] * Y - Y * pauliProduct [(i, 2)]) :=
  kmsNorm_pauliProduct_commutator_eq_of_unit_phase ρ Y _ _ Complex.I
    (by simp) (pauliProduct_XY_word i)

/-! ## Model 1: anti-Hermitian `XY`/`YX` words with real equal coefficients
whose total Hamiltonian is exactly zero.

Nothing about the model is replaced: `w`, `J`, `H = pauliProductHamiltonian w J`
and `hermGibbs` are the original definitions, and each word is individually
anti-Hermitian while `H` is Hermitian because it is zero. -/

section ZeroTotal

private def wXY (i : Fin n) : Bool → List (Fin n × Fin 3) :=
  fun b => if b then [(i, 0), (i, 1)] else [(i, 1), (i, 0)]

private def JXY : Bool → ℝ := fun _ => 1

/-- Every word of the model is a complex scalar multiple of the same
involutive `Z_i`. -/
private theorem wXY_eq_smul (i : Fin n) (b : Bool) :
    ∃ c : ℂ, pauliProduct (wXY i b) = c • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n (i, 2) := by
  refine ⟨if b then Complex.I else -Complex.I, ?_⟩
  cases b <;> simp [wXY, pauliProduct_XY, pauliProduct_YX]

/-- The total Hamiltonian of the two anti-Hermitian words with equal real
coefficients is exactly the zero matrix. -/
private theorem pauliProductHamiltonian_wXY_eq_zero (i : Fin n) :
    pauliProductHamiltonian (wXY i) JXY = 0 := by
  rw [pauliProductHamiltonian, Fintype.sum_bool]
  simp [JXY, wXY, pauliProduct_XY, pauliProduct_YX]

private theorem wXY_herm (i : Fin n) :
    (pauliProductHamiltonian (wXY i) JXY).IsHermitian := by
  rw [pauliProductHamiltonian_wXY_eq_zero]
  simp [Matrix.IsHermitian]

/-- The commuting structure of the model. -/
private theorem wXY_pair (i : Fin n) :
    ∀ j l : Bool, Commute (pauliProduct (wXY i j)) (pauliProduct (wXY i l)) := by
  intro j l
  obtain ⟨c, hc⟩ := wXY_eq_smul i j
  obtain ⟨d, hd⟩ := wXY_eq_smul i l
  show pauliProduct (wXY i j) * pauliProduct (wXY i l) =
    pauliProduct (wXY i l) * pauliProduct (wXY i j)
  rw [hc, hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, smul_smul, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul,
    ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
  exact congrArg (algebraMap ℂ (Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (mul_comm d c)

private theorem wXY_strength_le (i : Fin n) :
    ∀ i' : Fin n, pauliProductLocalStrength (wXY i) JXY i' ≤ 2 := by
  intro i'
  have h1 : pauliProductLocalStrength (wXY i) JXY i' ≤ ∑ j : Bool, |JXY j| := by
    unfold pauliProductLocalStrength pauliProductIncidentTerms
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)
  have h2 : ∑ j : Bool, |JXY j| = 2 := by
    rw [Fintype.sum_bool]
    simp [JXY]
    norm_num
  exact h1.trans (le_of_eq h2)

private theorem wXY_length_le (i : Fin n) (b : Bool) : (wXY i b).length ≤ 2 := by
  cases b <;> simp [wXY]

/-- The full k² incidence estimate for the unchanged model, with no
site-distinctness available anywhere. -/
example (i : Fin n) {β : ℝ}
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian (wXY i) JXY) (wXY_herm i) β)
        (incidentHamiltonian (pauliProductHamiltonian (wXY i) JXY)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian (pauliProductHamiltonian (wXY i) JXY)
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      pauliProductIncidenceNodupConstant β 2 2 *
        ∑ p : Fin n × Fin 3, kmsNorm
          (hermGibbs (pauliProductHamiltonian (wXY i) JXY) (wXY_herm i) β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian_normalized
    (wXY i) JXY (wXY_herm i) β 2 (by norm_num) 2 (wXY_length_le i) (wXY_pair i)
    (wXY_strength_le i) Y

/-- DLL damped-versus-plain energy comparison for the zero-total-Hamiltonian
model, with the original Gibbs state of the (unchanged) Hamiltonian. -/
example (i : Fin n) (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian (wXY i) JXY)
        (wXY_herm i) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      pauliProductNodupParentEvenComparisonConstant β 2 2 *
        physicalDllPlainEnergy (pauliProductHamiltonian (wXY i) JXY)
          (wXY_herm i) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductDll_comparison_even_normalized hn hβ (wXY i) JXY (wXY_herm i)
    2 (by norm_num) 2 (wXY_length_le i) (wXY_pair i) (wXY_strength_le i) X

/-- The same comparison for the CKG energy. -/
example (i : Fin n) (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian (wXY i) JXY)
        (wXY_herm i) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      pauliProductNodupParentEvenComparisonConstant β 2 2 *
        physicalCkgPlainEnergy (pauliProductHamiltonian (wXY i) JXY)
          (wXY_herm i) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkg_comparison_even_normalized hn hβ (wXY i) JXY (wXY_herm i)
    2 (by norm_num) 2 (wXY_length_le i) (wXY_pair i) (wXY_strength_le i) X

/-- Attained DLL positive-gap comparison: the actual minimum positive damped
spectral value divided by the comparison constant is at most the actual
minimum positive plain spectral value. -/
example (i : Fin n) (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian (wXY i) JXY)
        (wXY_herm i) β / pauliProductNodupParentEvenComparisonConstant β 2 2 ≤
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian (wXY i) JXY)
        (wXY_herm i) β :=
  physicalPauliProductDllPositiveGap_comparison_even_normalized hn hβ (wXY i) JXY
    (wXY_herm i) 2 (by norm_num) 2 (wXY_length_le i) (wXY_pair i) (wXY_strength_le i)

/-- Attained CKG positive-gap comparison for the same model. -/
example (i : Fin n) (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian (wXY i) JXY)
        (wXY_herm i) β / pauliProductNodupParentEvenComparisonConstant β 2 2 ≤
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian (wXY i) JXY)
        (wXY_herm i) β :=
  physicalPauliProductCkgPositiveGap_comparison_even_normalized hn hβ (wXY i) JXY
    (wXY_herm i) 2 (by norm_num) 2 (wXY_length_le i) (wXY_pair i) (wXY_strength_le i)

/-- Temperature endpoint `|β| * K * k = 1/4` at `K = 2`, `k = 2`, i.e.
`β = 1/16`: the fixed `5/8`–`11/8` window holds for the DLL energy. -/
example (i : Fin n) (hn : 0 < n) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (5 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian (wXY i) JXY)
        (wXY_herm i) (1 / 16) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalDllDampedEnergy (pauliProductHamiltonian (wXY i) JXY)
        (wXY_herm i) (1 / 16) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian (wXY i) JXY)
        (wXY_herm i) (1 / 16) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (11 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian (wXY i) JXY)
        (wXY_herm i) (1 / 16) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductDll_comparison_five_eighths_eleven_eighths_normalized
    hn (by norm_num : (0 : ℝ) < 1 / 16) (wXY i) JXY (wXY_herm i)
    2 (by norm_num) 2 (wXY_length_le i) (wXY_pair i) (wXY_strength_le i)
    (by norm_num) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; norm_num) X

/-- The same endpoint window for the attained DLL positive gap. -/
example (i : Fin n) (hn : 0 < n) :
    (5 / 8 : ℝ) * physicalLocalPauliDllPlainPositiveGap n
        (pauliProductHamiltonian (wXY i) JXY) (wXY_herm i) (1 / 16) ≤
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian (wXY i) JXY)
        (wXY_herm i) (1 / 16) ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian (wXY i) JXY)
        (wXY_herm i) (1 / 16) ≤
      (11 / 8 : ℝ) * physicalLocalPauliDllPlainPositiveGap n
        (pauliProductHamiltonian (wXY i) JXY) (wXY_herm i) (1 / 16) := by
  exact physicalPauliProductDllPositiveGap_comparison_five_eighths_eleven_eighths_normalized
    hn (by norm_num : (0 : ℝ) < 1 / 16) (wXY i) JXY (wXY_herm i)
    2 (by norm_num) 2 (wXY_length_le i) (wXY_pair i) (wXY_strength_le i)
    (by norm_num) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; norm_num)

end ZeroTotal

/-! ## Model 2: the nonzero repeated-letter word `XXZ` -/

section RepeatedLetter

private def wXXZ (i : Fin n) : Unit → List (Fin n × Fin 3) :=
  fun _ => [(i, 0), (i, 0), (i, 2)]

private def JUnit : Unit → ℝ := fun _ => 1

private theorem pauliProductHamiltonian_wXXZ (i : Fin n) :
    pauliProductHamiltonian (wXXZ i) JUnit = (1 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i := by
  rw [pauliProductHamiltonian, Fintype.univ_unit, Finset.sum_singleton]
  simp [wXXZ, JUnit, pauliProduct_XXZ]

private theorem wXXZ_herm (i : Fin n) :
    (pauliProductHamiltonian (wXXZ i) JUnit).IsHermitian := by
  rw [pauliProductHamiltonian_wXXZ, one_smul]
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_isHermitian n i

private theorem wXXZ_pair (i : Fin n) :
    ∀ j l : Unit, Commute (pauliProduct (wXXZ i j)) (pauliProduct (wXXZ i l)) :=
  fun _ _ => Commute.refl _

private theorem wXXZ_strength_le (i : Fin n) :
    ∀ i' : Fin n, pauliProductLocalStrength (wXXZ i) JUnit i' ≤ 1 := by
  intro i'
  have h1 : pauliProductLocalStrength (wXXZ i) JUnit i' ≤ ∑ j : Unit, |JUnit j| := by
    unfold pauliProductLocalStrength pauliProductIncidentTerms
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)
  have h2 : ∑ j : Unit, |JUnit j| = 1 := by
    rw [Fintype.univ_unit, Finset.sum_singleton]
    simp [JUnit]
  exact h1.trans (le_of_eq h2)

private theorem wXXZ_length_le (i : Fin n) (j : Unit) : (wXXZ i j).length ≤ 3 := by
  simp [wXXZ]

/-- The k² incidence estimate for the repeated-letter model; the word has
length 3 and three equal sites, and no `Nodup` premise is required. -/
example (i : Fin n) {β : ℝ}
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian (wXXZ i) JUnit) (wXXZ_herm i) β)
        (incidentHamiltonian (pauliProductHamiltonian (wXXZ i) JUnit)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian (pauliProductHamiltonian (wXXZ i) JUnit)
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      pauliProductIncidenceNodupConstant β 1 3 *
        ∑ p : Fin n × Fin 3, kmsNorm
          (hermGibbs (pauliProductHamiltonian (wXXZ i) JUnit) (wXXZ_herm i) β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  exact physicalPauliIncidentGradient_le_pauliProductHamiltonian_normalized
    (wXXZ i) JUnit (wXXZ_herm i) β 1 (by norm_num) 3 (wXXZ_length_le i)
    (wXXZ_pair i) (wXXZ_strength_le i) Y

/-- DLL energy comparison at the nonzero repeated-letter model. -/
example (i : Fin n) (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian (wXXZ i) JUnit)
        (wXXZ_herm i) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      pauliProductNodupParentEvenComparisonConstant β 1 3 *
        physicalDllPlainEnergy (pauliProductHamiltonian (wXXZ i) JUnit)
          (wXXZ_herm i) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductDll_comparison_even_normalized hn hβ (wXXZ i) JUnit
    (wXXZ_herm i) 1 (by norm_num) 3 (wXXZ_length_le i) (wXXZ_pair i)
    (wXXZ_strength_le i) X

/-- CKG energy comparison at the same model. -/
example (i : Fin n) (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian (wXXZ i) JUnit)
        (wXXZ_herm i) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      pauliProductNodupParentEvenComparisonConstant β 1 3 *
        physicalCkgPlainEnergy (pauliProductHamiltonian (wXXZ i) JUnit)
          (wXXZ_herm i) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkg_comparison_even_normalized hn hβ (wXXZ i) JUnit
    (wXXZ_herm i) 1 (by norm_num) 3 (wXXZ_length_le i) (wXXZ_pair i)
    (wXXZ_strength_le i) X

/-- The attained plain and damped positive gaps of the `XXZ` model are
genuinely positive, so the gap comparisons bound actual attained spectral
values rather than vacuous zeros. -/
example (i : Fin n) (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian (wXXZ i) JUnit)
      (wXXZ_herm i) β ∧
    0 < physicalLocalPauliDllDampedPositiveGap n
      (pauliProductHamiltonian (wXXZ i) JUnit) (wXXZ_herm i) β ∧
    0 < physicalLocalPauliCkgPlainPositiveGap n
      (pauliProductHamiltonian (wXXZ i) JUnit) (wXXZ_herm i) β := by
  refine ⟨physicalLocalPauliDllPlainPositiveGap_pos_of_commuting hn _ (wXXZ_herm i) β
      (commute_pauliProductHamiltonian_conjugate _ _ (wXXZ_pair i)),
    physicalLocalPauliDllDampedPositiveGap_pos_of_commuting hn _ (wXXZ_herm i) hβ
      (commute_pauliProductHamiltonian_conjugate _ _ (wXXZ_pair i)),
    physicalLocalPauliCkgPlainPositiveGap_pos hn _ (wXXZ_herm i) hβ⟩

/-- Attained DLL positive-gap comparison at the repeated-letter model. -/
example (i : Fin n) (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian (wXXZ i) JUnit)
        (wXXZ_herm i) β / pauliProductNodupParentEvenComparisonConstant β 1 3 ≤
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian (wXXZ i) JUnit)
        (wXXZ_herm i) β :=
  physicalPauliProductDllPositiveGap_comparison_even_normalized hn hβ (wXXZ i) JUnit
    (wXXZ_herm i) 1 (by norm_num) 3 (wXXZ_length_le i) (wXXZ_pair i)
    (wXXZ_strength_le i)

/-- Attained CKG positive-gap comparison at the repeated-letter model. -/
example (i : Fin n) (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian (wXXZ i) JUnit)
        (wXXZ_herm i) β / pauliProductNodupParentEvenComparisonConstant β 1 3 ≤
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian (wXXZ i) JUnit)
        (wXXZ_herm i) β :=
  physicalPauliProductCkgPositiveGap_comparison_even_normalized hn hβ (wXXZ i) JUnit
    (wXXZ_herm i) 1 (by norm_num) 3 (wXXZ_length_le i) (wXXZ_pair i)
    (wXXZ_strength_le i)

/-- Temperature endpoint `|β| * K * k = 1/4` at `K = 1`, `k = 3`, i.e.
`β = 1/12`: the `5/8`–`11/8` DLL energy window for the nonzero model. -/
example (i : Fin n) (hn : 0 < n) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (5 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian (wXXZ i) JUnit)
        (wXXZ_herm i) (1 / 12) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalDllDampedEnergy (pauliProductHamiltonian (wXXZ i) JUnit)
        (wXXZ_herm i) (1 / 12) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian (wXXZ i) JUnit)
        (wXXZ_herm i) (1 / 12) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (11 / 8 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian (wXXZ i) JUnit)
        (wXXZ_herm i) (1 / 12) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  exact physicalPauliProductDll_comparison_five_eighths_eleven_eighths_normalized
    hn (by norm_num : (0 : ℝ) < 1 / 12) (wXXZ i) JUnit (wXXZ_herm i)
    1 (by norm_num) 3 (wXXZ_length_le i) (wXXZ_pair i) (wXXZ_strength_le i)
    (by norm_num) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]; norm_num) X

/-- Endpoint `5/8`–`11/8` window for the attained CKG positive gap of the
nonzero repeated-letter model. -/
example (i : Fin n) (hn : 0 < n) :
    (5 / 8 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n
        (pauliProductHamiltonian (wXXZ i) JUnit) (wXXZ_herm i) (1 / 12) ≤
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian (wXXZ i) JUnit)
        (wXXZ_herm i) (1 / 12) ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian (wXXZ i) JUnit)
        (wXXZ_herm i) (1 / 12) ≤
      (11 / 8 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n
        (pauliProductHamiltonian (wXXZ i) JUnit) (wXXZ_herm i) (1 / 12) := by
  exact physicalPauliProductCkgPositiveGap_comparison_five_eighths_eleven_eighths_normalized
    hn (by norm_num : (0 : ℝ) < 1 / 12) (wXXZ i) JUnit (wXXZ_herm i)
    1 (by norm_num) 3 (wXXZ_length_le i) (wXXZ_pair i) (wXXZ_strength_le i)
    (by norm_num) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]; norm_num)

end RepeatedLetter

/-! ## Degenerate coupling: zero strength forces damped = plain -/

section ZeroStrength

private def JZero : Bool → ℝ := fun _ => 0

private theorem pauliProductHamiltonian_wXY_zero (i : Fin n) :
    pauliProductHamiltonian (wXY i) JZero = 0 := by
  rw [pauliProductHamiltonian, Fintype.sum_bool]
  simp [JZero]

private theorem wXY_zero_herm (i : Fin n) :
    (pauliProductHamiltonian (wXY i) JZero).IsHermitian := by
  rw [pauliProductHamiltonian_wXY_zero]
  simp [Matrix.IsHermitian]

private theorem wXY_zero_strength_le (i : Fin n) :
    ∀ i' : Fin n, pauliProductLocalStrength (wXY i) JZero i' ≤ 0 := by
  intro i'
  have h1 : pauliProductLocalStrength (wXY i) JZero i' ≤ ∑ j : Bool, |JZero j| := by
    unfold pauliProductLocalStrength pauliProductIncidentTerms
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)
  have h2 : ∑ j : Bool, |JZero j| = 0 := by
    rw [Fintype.sum_bool]
    simp [JZero]
  exact h1.trans (le_of_eq h2)

/-- With zero coupling the damped and plain DLL energies coincide exactly,
with the original (zero) Hamiltonian and Gibbs state. -/
example (i : Fin n) (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian (wXY i) JZero)
        (wXY_zero_herm i) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalDllPlainEnergy (pauliProductHamiltonian (wXY i) JZero)
        (wXY_zero_herm i) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductDll_energy_eq_of_zero_strength_or_length_normalized
    hn hβ (wXY i) JZero (wXY_zero_herm i) 0 (by norm_num) 2 (wXY_length_le i)
    (wXY_pair i) (wXY_zero_strength_le i) (Or.inl rfl) X

/-- Zero coupling also makes the attained DLL positive gaps coincide. -/
example (i : Fin n) (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian (wXY i) JZero)
      (wXY_zero_herm i) β =
    physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian (wXY i) JZero)
      (wXY_zero_herm i) β :=
  physicalPauliProductDllPositiveGap_eq_of_zero_strength_or_length_normalized
    hn hβ (wXY i) JZero (wXY_zero_herm i) 0 (by norm_num) 2 (wXY_length_le i)
    (wXY_pair i) (wXY_zero_strength_le i) (Or.inl rfl)

end ZeroStrength

#print axioms pauliProduct_exists_phase_normalization
#print axioms kmsNorm_pauliProduct_commutator_eq_of_unit_phase
#print axioms kmsNorm_pauliProduct_commutator_sq_le_support_normalized
#print axioms physicalPauliIncidentGradient_le_pauliProductHamiltonian_normalized
#print axioms physicalPauliProductDll_comparison_even_normalized
#print axioms physicalPauliProductCkg_comparison_even_normalized
#print axioms physicalPauliProductDllPositiveGap_comparison_even_normalized
#print axioms physicalPauliProductCkgPositiveGap_comparison_even_normalized
#print axioms physicalPauliProductDll_comparison_five_eighths_eleven_eighths_normalized
#print axioms physicalPauliProductDllPositiveGap_comparison_five_eighths_eleven_eighths_normalized
#print axioms physicalPauliProductCkgPositiveGap_comparison_five_eighths_eleven_eighths_normalized

end QuantumAlgorithmResearchTests.GibbsPauliPhaseNormalizationRegression
