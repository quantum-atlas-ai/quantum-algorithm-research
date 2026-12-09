import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingHighTemperatureComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict literal consumers for the first formal complete noncommuting
DLL/CKG high-temperature source/gap chain (file
`NoncommutingHighTemperatureComparison.lean`).

Section 1 restates every consumed endpoint with its full literal type under
the original premises only: total Hermiticity of the original word
Hamiltonian, `k > 0` input support bound, incident strength bound `K`, and
the conservative formal window `|beta| * k * K <= 1/100`. No pairwise
commutation `hpair`, no supplied multiplier `M`, no `hinc`, no `hcmp`, no
`hgap` and no filtered-commutant premise appears anywhere.

Section 2 instantiates the closed boundary `beta * k * K = 1/100` exactly:
the genuinely noncommuting one-qubit Hamiltonian `H = X + Z` with the
original words `[(0, 0)]` and `[(0, 2)]`, `J = 1`, `k = 1`, `K = 2`,
`beta = 1/200`. The original word pair is proved noncommuting from the
public Pauli sign lemmas alone, and both the full physical energy
comparisons and both actual positive gap chains are consumed for that same
total Hermitian Hamiltonian. There is no separate `H0`.

Section 3 uses a repeated-input family with a raw word list of length 3 on
one site (`XXZ` and `X`), whose input support has card 1, so the window is
checked with `k = 1`, not 3. A degenerate all-zero-coefficient instance at
`K = 0` consumes the comparison theorem itself instead of claiming the
source energy is zero, and the empty `n = 0` core is exhibited as the reason
every positive endpoint needs `0 < n`. -/

open MeasureTheory Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearchTests.GibbsNoncommutingHighTemperatureRegression

variable {D n : ℕ} {ι : Type*} [Fintype ι]

/-! ## 1. The literal model-only chain endpoints -/

/-- Check 1a: the complete final all-input DLL energy comparison, stated
literally with the original premises only. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductDll_comparison_noncommuting_formal_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 1b: the complete final all-input CKG energy comparison, same
original premises. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (3 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkg_comparison_noncommuting_formal_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 1c: the actual positive DLL minimum gaps `0 < delta_0`,
`delta_0 <= delta_g` and `delta_g <= (3/2) delta_0`, all three literal. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    0 < physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (3 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap n
          (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_formal_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall

/-- Check 1d: the same three literal gap statements for the complete CKG
family. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (3 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n
          (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductCkgPositiveGap_comparison_noncommuting_formal_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall

/-- Check 1e: under exactly the same premises the plain DLL energy of the
actual input `X` vanishes exactly on the Gibbs square-root line. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian w J) hH β) :=
  physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_formal_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 1f: the Gibbs square root itself, the actual kernel witness, has
exactly zero plain DLL energy in the same regime. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (CFC.sqrt (hermGibbs (pauliProductHamiltonian w J) hH β)) = 0 :=
  (physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_formal_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall _).mpr ⟨1, (one_smul ℂ _).symm⟩

/-- Check 1g: the explicit relative coercivity of the actual complete
filtered family on the formal window, with no rate or multiplier premise. -/
example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ))
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (29 / 30 : ℝ) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ∧
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      (31 / 30 : ℝ) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ :=
  kmsCommutatorVector_filteredLocalPauli_formal_window
    w J hH β K hK0 k hk1 hk hK hsmall Y

/-- Check 1h: the Duhamel vector transport bound for the actual filtered
family along the actual bare real-time evolution. -/
example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ))
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
        (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y)‖ ≤
      (31 / 29 : ℝ) * Real.exp (noncommutingPauliSharpRate β K k * |t|) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ :=
  kmsCommutatorVector_filteredLocalPauli_time_le_formal_window
    w J hH β K hK0 k hk1 hk hK hsmall Y t

/-- Check 1i: the actual normalized source sech exponential moment scalar
on the formal window. -/
example {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    (∫ t : ℝ, 2 * sechTimeDensity β t *
        Real.exp (2 * noncommutingPauliSharpRate β K k * |t|)) ≤ (128 / 99 : ℝ) :=
  integral_sechTime_noncommuting_formal_window_le hβ K hK0 k hsmall

/-- Check 1j: the actual first-order Gaussian relative error scalar is at
most `1/30` on the same window. -/
example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    noncommutingPauliGaussianRelativeError β K k ≤ (1 / 30 : ℝ) :=
  noncommutingPauliGaussianRelativeError_le_one_thirtieth β K hK0 k hsmall

/-! ## 2. The closed boundary instance `H = X + Z` at `beta = 1/200` -/

/-- The two original one-letter words: `X` at site `0` and `Z` at site `0`. -/
private def xzW : Fin 2 → List (Fin 1 × Fin 3) :=
  fun j => if j = 0 then [(0, 0)] else [(0, 2)]

private def xzJ : Fin 2 → ℝ := fun _ => 1

/-- A square-zero-degenerate involution is impossible on a nonempty matrix
space: `M * M = 1` and `M = 0` force `1 = 0` entrywise. -/
private theorem involution_ne_zero' [Nonempty (Fin D)] {M : Operator D}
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

/-- The total Hamiltonian is Hermitian, derived from the public Hermiticity
of the local Pauli matrices. -/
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

/-- The closed boundary window value: `|1/200| * 1 * 2 = 1/100` exactly. -/
theorem xz_boundary :
    |(1 / 200 : ℝ)| * (1 : ℝ) * 2 = 1 / 100 := by norm_num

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

/-- Check 2a: the complete DLL energy comparison consumed exactly at the
closed boundary `beta * k * K = 1/100` for the genuinely noncommuting
`H = X + Z`, on every complex input `X`. -/
example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllDampedEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian
        (1 / 200) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
      (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian xzW xzJ)
        xzPauli_hermitian (1 / 200) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalPauliProductDll_comparison_noncommuting_formal_highTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) X

/-- Check 2b: the complete CKG energy comparison for the same genuinely
noncommuting total Hamiltonian at the same closed boundary. -/
example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian
        (1 / 200) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
      (3 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian xzW xzJ)
        xzPauli_hermitian (1 / 200) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalPauliProductCkg_comparison_noncommuting_formal_highTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) X

/-- Check 2c: the actual positive DLL gap chain for the genuinely
noncommuting `H = X + Z` at the closed boundary. -/
example :
    0 < physicalLocalPauliDllPlainPositiveGap 1
        (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 200) ∧
      physicalLocalPauliDllPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 200) ≤
        physicalLocalPauliDllDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 200) ∧
      physicalLocalPauliDllDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 200) ≤
        (3 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 200) :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_formal_highTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num)

/-- Check 2d: the actual positive CKG gap chain for the same Hamiltonian. -/
example :
    0 < physicalLocalPauliCkgPlainPositiveGap 1
        (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 200) ∧
      physicalLocalPauliCkgPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 200) ≤
        physicalLocalPauliCkgDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 200) ∧
      physicalLocalPauliCkgDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 200) ≤
        (3 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 200) :=
  physicalPauliProductCkgPositiveGap_comparison_noncommuting_formal_highTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num)

/-- Check 2e: the plain DLL Gibbs kernel equivalence for the genuinely
noncommuting total Hamiltonian at the closed boundary. -/
example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllPlainEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian
        (1 / 200) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) Y = 0 ↔
      ∃ c : ℂ, Y = c • CFC.sqrt
        (hermGibbs (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 200)) :=
  physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_formal_highTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) Y

/-! ## 3. A repeated-input family: raw length 3, support card 1 -/

/-- The word `XXZ` (raw list length 3) and the single letter `X`, both
supported on site `0` only. -/
private def xxzW : Fin 2 → List (Fin 1 × Fin 3) :=
  fun j => if j = 0 then [(0, 0), (0, 0), (0, 2)] else [(0, 0)]

private def xxzJ : Fin 2 → ℝ := fun _ => 1

/-- The raw first word really has length 3, strictly more than 1, so the
single-site support is a genuine collapse of a longer representation. -/
theorem xxz_first_length : (xxzW 0).length = 3 := rfl

theorem xxz_length_gt_one : 1 < (xxzW 0).length := by
  rw [xxz_first_length]; norm_num

private theorem pauliProduct_xxz :
    pauliProduct [(0, 0), (0, 0), (0, 2)] = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  have h1 : pauliProduct [(0, 0), (0, 0), (0, 2)] =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) *
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
    simp [pauliProduct]
  rw [h1, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Matrix.one_mul]

/-- The total Hamiltonian of the repeated-input family is exactly `Z + X`. -/
theorem xxzPauli_eq :
    pauliProductHamiltonian xxzW xxzJ =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := by
  rw [pauliProductHamiltonian, Fin.sum_univ_two]
  simp [xxzW, xxzJ, pauliProduct_xxz, xz_pauliProduct_singleton]

theorem xxzPauli_hermitian : (pauliProductHamiltonian xxzW xxzJ).IsHermitian := by
  rw [xxzPauli_eq]
  exact (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2)).add (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0))

/-- Both words are supported on the single site `0`: the support card is 1,
so the window is verified with `k = 1` and not the raw length 3. -/
private theorem xxzW_support_card (j : Fin 2) :
    (pauliProductSupport (xxzW j)).card = 1 := by
  fin_cases j <;> simp [xxzW, pauliProductSupport]

private theorem xxz_strength :
    pauliProductLocalStrength xxzW xxzJ 0 = 2 := by
  have hf : (Finset.univ.filter fun j => 0 ∈ pauliProductSupport (xxzW j)) =
      Finset.univ := by
    ext j
    fin_cases j <;> simp [xxzW, pauliProductSupport]
  rw [pauliProductLocalStrength, pauliProductIncidentTerms, hf]
  simp [xxzJ]

private theorem xxz_strength_le (i : Fin 1) :
    pauliProductLocalStrength xxzW xxzJ i ≤ 2 := by
  fin_cases i
  show pauliProductLocalStrength xxzW xxzJ 0 ≤ 2
  rw [xxz_strength]

/-- The same closed boundary value `|1/200| * 1 * 2 = 1/100` holds for the
repeated-input family, with `k = 1`. -/
example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllDampedEnergy (pauliProductHamiltonian xxzW xxzJ) xxzPauli_hermitian
        (1 / 200) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
      (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian xxzW xxzJ)
        xxzPauli_hermitian (1 / 200) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalPauliProductDll_comparison_noncommuting_formal_highTemperature
    (by norm_num) xxzW xxzJ xxzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xxzW_support_card j])
    xxz_strength_le (by norm_num) X

/-- The actual positive DLL gap chain for the repeated-input family. -/
example :
    0 < physicalLocalPauliDllPlainPositiveGap 1
        (pauliProductHamiltonian xxzW xxzJ) xxzPauli_hermitian (1 / 200) ∧
      physicalLocalPauliDllPlainPositiveGap 1
          (pauliProductHamiltonian xxzW xxzJ) xxzPauli_hermitian (1 / 200) ≤
        physicalLocalPauliDllDampedPositiveGap 1
          (pauliProductHamiltonian xxzW xxzJ) xxzPauli_hermitian (1 / 200) ∧
      physicalLocalPauliDllDampedPositiveGap 1
          (pauliProductHamiltonian xxzW xxzJ) xxzPauli_hermitian (1 / 200) ≤
        (3 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap 1
          (pauliProductHamiltonian xxzW xxzJ) xxzPauli_hermitian (1 / 200) :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_formal_highTemperature
    (by norm_num) xxzW xxzJ xxzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xxzW_support_card j])
    xxz_strength_le (by norm_num)

/-! ### The degenerate `K = 0` coefficient-zero instance -/

/-- With all coefficients zero the incident strength is exactly zero, for
any word family on any site. -/
private theorem zero_strength (w : Fin 2 → List (Fin 1 × Fin 3)) (i : Fin 1) :
    pauliProductLocalStrength w (fun _ => (0 : ℝ)) i = 0 := by
  unfold pauliProductLocalStrength pauliProductIncidentTerms
  exact Finset.sum_eq_zero fun j _ => abs_zero

theorem zeroJ_hermitian (w : Fin 2 → List (Fin 1 × Fin 3)) :
    (pauliProductHamiltonian w (fun _ => (0 : ℝ))).IsHermitian := by
  have h0 : pauliProductHamiltonian w (fun _ => (0 : ℝ)) = 0 := by
    unfold pauliProductHamiltonian
    exact Finset.sum_eq_zero fun j _ => zero_smul ℂ _
  rw [h0]
  exact Matrix.isHermitian_zero

/-- Check 3-degenerate: at `K = 0` with all coefficients zero and positive
`beta`, the comparison theorem itself is consumed at its degenerate window
value `0`; no claim that the source energy is zero is made or needed. -/
example {β : ℝ} (hβ : 0 < β) (w : Fin 2 → List (Fin 1 × Fin 3))
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ 1)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w (fun _ => (0 : ℝ)))
        (zeroJ_hermitian w) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
      (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w (fun _ => (0 : ℝ)))
        (zeroJ_hermitian w) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalPauliProductDll_comparison_noncommuting_formal_highTemperature
    (by norm_num) w (fun _ => (0 : ℝ)) (zeroJ_hermitian w) hβ 0 (by norm_num) 1
    (by norm_num) hk
    (fun i => by rw [zero_strength w i]) (by norm_num) X

/-! ### The empty `n = 0` core -/

/-- Check 3-empty: at `n = 0` the complete local-Pauli family itself is
empty, so the plain DLL energy is identically zero for every `X`; this is
why every positive endpoint above genuinely requires `0 < n`, and no fake
positive statement is asserted at zero sites. -/
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian) (β : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0) X = 0 := by
  simp [physicalDllPlainEnergy]

#print axioms physicalPauliProductDll_comparison_noncommuting_formal_highTemperature
#print axioms physicalPauliProductCkg_comparison_noncommuting_formal_highTemperature
#print axioms physicalPauliProductDllPositiveGap_comparison_noncommuting_formal_highTemperature
#print axioms physicalPauliProductCkgPositiveGap_comparison_noncommuting_formal_highTemperature
#print axioms physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_formal_highTemperature
#print axioms kmsCommutatorVector_filteredLocalPauli_formal_window
#print axioms kmsCommutatorVector_filteredLocalPauli_time_le_formal_window
#print axioms integral_sechTime_noncommuting_formal_window_le
#print axioms noncommutingPauliGaussianRelativeError_le_one_thirtieth
#print axioms xzPauli_hermitian
#print axioms xzWord_not_commute
#print axioms xxzPauli_hermitian
#print axioms xxz_length_gt_one

end QuantumAlgorithmResearchTests.GibbsNoncommutingHighTemperatureRegression
