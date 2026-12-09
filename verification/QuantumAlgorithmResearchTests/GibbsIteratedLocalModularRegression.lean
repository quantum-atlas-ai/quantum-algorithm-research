import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingLocalModular
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization


/-! Strict independent consumers for the genuinely new noncommuting locality
bridge (files `HermitianCommutatorSeries.lean`,
`PauliIteratedLocalControl.lean`, `NoncommutingLocalModular.lean`).

Every statement below restates the delivered theorem with its full literal
type before consuming it:

- the generic **all-order** universal-word bound for every order `m`, with the
  **original input support** `pauliProductSupport` and the original
  `pauliProductLocalStrength` premises (no pairwise commutation, no global
  Hamiltonian norm, no dense-word substitution);
- the actual complex **exp-conjugation local radius** `(1 - 2kK‖z‖)⁻¹`;
- the complete **no-M growth and reverse** endpoints for arbitrary complex
  `Y`, where the modular multiplier is derived, never a premise;
- the concrete genuinely noncommuting one-site Hamiltonian `H = X + Z` at
  `k = 1`, `K = 2`, `β = 1/4`, whose derived local constant is exactly
  `M = 4/3`, together with a proof that the two interaction words do NOT
  commute;
- the repeated three-letter word `XXZ` on its original one-site support
  consuming the all-order bound;
- the `m = 0`, `n = 0`, empty-word, `K = 0` algebra and scalar `M` endpoints,
  and the strict exclusion of the radius boundary value `2kK‖z‖ = 1`.

No sharper joint-prefix bound, collective second-source relative estimate,
filtered coercivity, full parent comparison, or centered high-temperature
quantitative source theorem is asserted. The X+Z model below is derived
independently in this file from public stable definitions only. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsIteratedLocalModularRegression

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-! ## 1. Literal generic all-order theorem, every order `m` -/

/-- Check 1a: the full literal all-order universal-word bound with original
input support, for arbitrary order `m`, support bound `ell` and word `L`.
The induction hypothesis is only ever applied to actual concatenated words. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (m ell : ℕ) (L : List (Fin n × Fin 3))
    (hL : (pauliProductSupport L).card ≤ ell) :
    ‖hamiltonianCommutatorIterate (pauliProductHamiltonian w J) m (pauliProduct L)‖ ≤
      (2 * K) ^ m * ∏ t ∈ Finset.range m, ((ell + t * k : ℕ) : ℝ) :=
  norm_hamiltonianCommutatorIterate_pauliProduct_le_of_support w J K hK0 k hk hK
    m ell L hL

/-- Check 1b: the canonical input-support instance of the all-order bound. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (m : ℕ) (L : List (Fin n × Fin 3)) :
    ‖hamiltonianCommutatorIterate (pauliProductHamiltonian w J) m (pauliProduct L)‖ ≤
      (2 * K) ^ m * ∏ t ∈ Finset.range m,
        (((pauliProductSupport L).card + t * k : ℕ) : ℝ) :=
  norm_hamiltonianCommutatorIterate_pauliProduct_le w J K hK0 k hk hK m L

/-- Check 1c: the factorial majorant for words on at most `k` original sites. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (L : List (Fin n × Fin 3)) (hL : (pauliProductSupport L).card ≤ k) (m : ℕ) :
    ‖hamiltonianCommutatorIterate (pauliProductHamiltonian w J) m (pauliProduct L)‖ ≤
      (2 * (k : ℝ) * K) ^ m * (m.factorial : ℝ) :=
  norm_pauliProduct_iteratedCommutator_le_factorial w J K hK0 k hk hK L hL m

/-- Check 1d (`m = 0` endpoint): the zeroth iterate is the word itself, whose
induced norm is at most one, and the empty product in the bound is `1`. -/
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (A : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    hamiltonianCommutatorIterate H 0 A = A := rfl

example (L : List (Fin n × Fin 3)) :
    (2 * (0 : ℝ)) ^ 0 * ∏ t ∈ Finset.range 0,
        (((pauliProductSupport L).card + t * 0 : ℕ) : ℝ) = 1 := by simp

/-- For every positive order the `K = 0` bound is exactly zero (see also
Check 6c below for the corresponding exact algebraic vanishing). -/
example (L : List (Fin n × Fin 3)) (m : ℕ) :
    (2 * (0 : ℝ)) ^ (m + 1) * ∏ t ∈ Finset.range (m + 1),
        (((pauliProductSupport L).card + t * 0 : ℕ) : ℝ) = 0 := by
  simp

/-! ## 2. Actual complex exp-conjugation with local radius -/

/-- Check 2a: the literal local-radius exp-conjugation bound for an arbitrary
complex time `z`, using the actual Hermitian Pauli Hamiltonian. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (L : List (Fin n × Fin 3)) (hL : (pauliProductSupport L).card ≤ k)
    (z : ℂ) (hz : 2 * (k : ℝ) * K * ‖z‖ < 1) :
    ‖NormedSpace.exp (z • pauliProductHamiltonian w J) * pauliProduct L *
        NormedSpace.exp ((-z) • pauliProductHamiltonian w J)‖ ≤
      (1 - 2 * (k : ℝ) * K * ‖z‖)⁻¹ :=
  norm_matrixExp_conj_pauliProduct_le_localRadius w J hH K hK0 k hk hK L hL z hz

/-- The Hadamard series itself: the iterated-commutator exponential series
sums to the actual conjugation for every Hermitian `H` and complex `z`. -/
example (H : Operator 2) (hH : H.IsHermitian) (A : Operator 2) (z : ℂ) :
    HasSum (fun m : ℕ => (z ^ m / (m.factorial : ℂ)) • hamiltonianCommutatorIterate H m A)
      (NormedSpace.exp (z • H) * A * NormedSpace.exp ((-z) • H)) :=
  hasSum_hamiltonianCommutatorIterate H hH A z

/-- Check 2b (strict radius boundary, `x = 2` on the `|β|·k·K` scale): at
`k = 1`, `K = 2` and quarter time `z = -1/4` (i.e. `β = 1`, so `|β|·k·K = 2`),
the radius quantity is exactly `2kK‖z‖ = 1`, so the strict hypothesis FAILS at
the boundary; the theorem cannot be applied there. -/
example : ¬ (2 * ((1 : ℕ) : ℝ) * 2 * ‖(((-1 / 4 : ℝ) : ℂ))‖ < 1) := by
  norm_num

/-- The interior point `β = 1/4` of the same instance is strictly inside the
radius: at `z = -β/4 = -1/16` one has `2kK‖z‖ = 1/4 < 1`, equivalently
`|β|·k·K = 1/2 < 2`. -/
example : 2 * ((1 : ℕ) : ℝ) * 2 * ‖(((-1 / 16 : ℝ) : ℂ))‖ < 1 := by
  norm_num

example : |(1 / 4 : ℝ)| * ((1 : ℕ) : ℝ) * 2 < 2 := by norm_num

/-! ## 3. Complete no-M growth and reverse for arbitrary complex `Y` -/

/-- Check 3a: the full literal no-M double-commutator gradient bound; the
modular multiplier is the derived constant, not a premise. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (8 * (k : ℝ) ^ 2 * K ^ 2 *
        (noncommutingPauliLocalModularConstant β K k ^ (k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalPauliDoubleCommutatorGradient_le_of_local_strength w J hH β K hK0 k hk1 hk hK
    hsmall Y

/-- Check 3b: the full literal no-M forward real-time growth for an arbitrary
complex `Y` (the matrix entries of `Y` are arbitrary complex numbers). -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y -
        physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2) ≤
      Real.exp ((2 * Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        (noncommutingPauliLocalModularConstant β K k ^ (k - 1)) ^ 2)) * |t|) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalNoncommutingPauliGradientSq_growth_of_local_strength w J hH β K hK0 k hk1 hk hK
    hsmall Y t

/-- Check 3c: the reverse-time orientation with the same derived rate. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2) ≤
      Real.exp ((2 * Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        (noncommutingPauliLocalModularConstant β K k ^ (k - 1)) ^ 2)) * |t|) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y -
            physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalNoncommutingPauliGradientSq_reverse_growth_of_local_strength w J hH β K hK0 k hk1 hk
    hK hsmall Y t

/-! ## 4. Genuinely noncommuting `H = X + Z` at `k = 1`, `K = 2`, `β = 1/4` -/

/-- The one-site genuinely noncommuting interaction, derived independently
here from public definitions only. -/
private def xzWord : Fin 2 → List (Fin 1 × Fin 3) :=
  fun j => if j = 0 then [(0, 0)] else [(0, 2)]

private def xzJ : Fin 2 → ℝ := fun _ => 1

private theorem xzWord_zero : xzWord 0 = [(0, 0)] := by simp [xzWord]

private theorem xzWord_one : xzWord 1 = [(0, 2)] := by simp [xzWord]

private theorem xz_product_zero :
    pauliProduct (xzWord 0) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := by
  rw [xzWord_zero]; simp [pauliProduct]

private theorem xz_product_one :
    pauliProduct (xzWord 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  rw [xzWord_one]; simp [pauliProduct]

theorem xz_hamiltonian_matrix :
    pauliProductHamiltonian xzWord xzJ =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  simp [pauliProductHamiltonian, xz_product_zero, xz_product_one, Fin.sum_univ_two, xzJ]

theorem xz_hamiltonian_hermitian :
    (pauliProductHamiltonian xzWord xzJ).IsHermitian := by
  rw [xz_hamiltonian_matrix]
  exact (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)).add (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2))

private theorem xz_hk : ∀ j : Fin 2, (pauliProductSupport (xzWord j)).card ≤ 1 := by
  intro j
  fin_cases j <;> simp [xzWord_zero, xzWord_one, pauliProductSupport]

private theorem xz_hK : ∀ i : Fin 1, pauliProductLocalStrength xzWord xzJ i ≤ 2 := by
  intro i
  have h1 : pauliProductLocalStrength xzWord xzJ i ≤ ∑ j : Fin 2, |xzJ j| := by
    unfold pauliProductLocalStrength pauliProductIncidentTerms
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => abs_nonneg _)
  rw [Fin.sum_univ_two] at h1
  norm_num [xzJ] at h1
  exact h1

/-- Check 4a (genuine noncommutation): the two interaction words of `H = X + Z`
do not commute, so no pairwise-commutation premise is available here. -/
theorem xz_not_pairwiseCommute :
    ¬ (pauliProduct (xzWord 0) * pauliProduct (xzWord 1) =
        pauliProduct (xzWord 1) * pauliProduct (xzWord 0)) := by
  intro h
  rw [xz_product_zero, xz_product_one] at h
  have hanti : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)
      = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) :=
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X 1 0
  have hself : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)
      = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := h.trans hanti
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
  have hnorm : ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ = 1 := by
    have hx : ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)‖ = 1 :=
      opNorm_eq_one_of_hermitian_involution _
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 0))
    have hz : ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ = 1 :=
      opNorm_eq_one_of_hermitian_involution _
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2)) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 2))
    have hunwrap : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)
        = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)
          * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
      rw [Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Matrix.mul_one]
    have hle : ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ ≤ 1 := by
      calc ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖
          ≤ ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)‖ * ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ := norm_mul_le _ _
        _ = 1 * 1 := by rw [hx, hz]
        _ = 1 := by ring
    have hge : (1 : ℝ) ≤ ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ := by
      calc (1 : ℝ) = ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)‖ := hx.symm
        _ = ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)
              * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ :=
              congrArg (fun M : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1) => ‖M‖) hunwrap
        _ ≤ ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ *
              ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ := norm_mul_le _ _
        _ = ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ * 1 := by rw [hz]
        _ = ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ := by ring
    exact le_antisymm hle hge
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-- Check 4b (derived local constant `M = 4/3`): at `β = 1/4`, `K = 2`,
`k = 1` the derived modular constant is exactly `4/3`. -/
theorem xz_localModularConstant :
    noncommutingPauliLocalModularConstant (1 / 4 : ℝ) 2 1 = 4 / 3 := by
  norm_num [noncommutingPauliLocalModularConstant]

theorem xz_hsmall : |(1 / 4 : ℝ)| * ((1 : ℕ) : ℝ) * 2 < 2 := by norm_num

/-- Check 4c (sharp endpoint consumed): the actual quarter-Gibbs sharp norm of
the local `X` proposal is at most the derived `M = 4/3`; no external `M`. -/
theorem xz_sharp_le :
    ‖sharp (hermGibbs (pauliProductHamiltonian xzWord xzJ) xz_hamiltonian_hermitian (1 / 4))
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0))‖ ≤ 4 / 3 := by
  have h := norm_sharp_localPauli_le_noncommuting_localRadius xzWord xzJ
    xz_hamiltonian_hermitian (1 / 4) 2 (by norm_num : (0 : ℝ) ≤ 2) 1 (le_refl 1) xz_hk xz_hK xz_hsmall
    (0, 0)
  rwa [xz_localModularConstant] at h

/-- Check 4d (flat endpoint consumed): the same bound for the opposite
quarter-state conjugate. -/
theorem xz_flat_le :
    ‖flat (hermGibbs (pauliProductHamiltonian xzWord xzJ) xz_hamiltonian_hermitian (1 / 4))
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0))‖ ≤ 4 / 3 := by
  have h := norm_flat_localPauli_le_noncommuting_localRadius xzWord xzJ
    xz_hamiltonian_hermitian (1 / 4) 2 (by norm_num : (0 : ℝ) ≤ 2) 1 (le_refl 1) xz_hk xz_hK xz_hsmall
    (0, 0)
  rwa [xz_localModularConstant] at h

/-- Check 4e (no-M flow consumed): the complete real-time growth bound for the
genuinely noncommuting `H = X + Z` at `β = 1/4`, with the derived `M = 4/3`
inside the rate and an arbitrary complex `Y`. -/
example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) (t : ℝ) :
    (∑ p : Fin 1 × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian xzWord xzJ) xz_hamiltonian_hermitian (1 / 4))
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p *
          physicalRealTimeEvolution (pauliProductHamiltonian xzWord xzJ)
            xz_hamiltonian_hermitian t Y -
          physicalRealTimeEvolution (pauliProductHamiltonian xzWord xzJ)
            xz_hamiltonian_hermitian t Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2) ≤
      Real.exp ((2 * Real.sqrt (8 * ((1 : ℕ) : ℝ) ^ 2 * 2 ^ 2 *
        ((4 / 3 : ℝ) ^ ((1 : ℕ) - 1)) ^ 2)) * |t|) *
        ∑ p : Fin 1 × Fin 3,
          kmsNorm (hermGibbs (pauliProductHamiltonian xzWord xzJ)
            xz_hamiltonian_hermitian (1 / 4))
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2 := by
  have h := physicalNoncommutingPauliGradientSq_growth_of_local_strength xzWord xzJ
    xz_hamiltonian_hermitian (1 / 4) 2 (by norm_num : (0 : ℝ) ≤ 2) 1 (le_refl 1) xz_hk xz_hK xz_hsmall Y t
  rwa [xz_localModularConstant] at h

/-! ## 5. Repeated `XXZ` word on the original one-site support -/

/-- The three-letter word `[X, X, Z]` has length three but its original input
support is the single site `0`; it collapses to the actual matrix `Z`. -/
theorem xxz_product :
    pauliProduct [((0, 0) : Fin 1 × Fin 3), (0, 0), (0, 2)]
      = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  show Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) *
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * 1)) = _
  rw [Matrix.mul_one, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Matrix.one_mul]

theorem xxz_length : [((0, 0) : Fin 1 × Fin 3), (0, 0), (0, 2)].length = 3 := rfl

theorem xxz_support_card :
    (pauliProductSupport [((0, 0) : Fin 1 × Fin 3), (0, 0), (0, 2)]).card = 1 := by
  simp [pauliProductSupport]

/-- Check 5a: the all-order bound consumed on the repeated `XXZ` word with its
original one-site support inside the genuinely noncommuting `H = X + Z`. -/
example (m : ℕ) :
    ‖hamiltonianCommutatorIterate (pauliProductHamiltonian xzWord xzJ) m
        (pauliProduct [((0, 0) : Fin 1 × Fin 3), (0, 0), (0, 2)])‖ ≤
      (2 * (2 : ℝ)) ^ m * ∏ t ∈ Finset.range m, (((1 : ℕ) + t * 1 : ℕ) : ℝ) := by
  have h := norm_hamiltonianCommutatorIterate_pauliProduct_le xzWord xzJ 2
    (by norm_num : (0 : ℝ) ≤ 2) 1 xz_hk xz_hK m [((0, 0) : Fin 1 × Fin 3), (0, 0), (0, 2)]
  rw [xxz_support_card] at h
  exact h

/-- Check 5b: the same consumption through the factorial majorant. -/
example (m : ℕ) :
    ‖hamiltonianCommutatorIterate (pauliProductHamiltonian xzWord xzJ) m
        (pauliProduct [((0, 0) : Fin 1 × Fin 3), (0, 0), (0, 2)])‖ ≤
      (2 * ((1 : ℕ) : ℝ) * 2) ^ m * (m.factorial : ℝ) :=
  norm_pauliProduct_iteratedCommutator_le_factorial xzWord xzJ 2 (by norm_num : (0 : ℝ) ≤ 2) 1 xz_hk xz_hK
    [((0, 0) : Fin 1 × Fin 3), (0, 0), (0, 2)] (by rw [xxz_support_card]) m

/-! ## 6. Degenerate endpoints: `n = 0`, empty word, `K = 0`, scalar `M` -/

/-- Check 6a (`n = 0`): with no site at all the all-order bound holds vacuously
at `k = 0`, `K = 0`. -/
example (w : Unit → List (Fin 0 × Fin 3)) (J : Unit → ℝ)
    (m : ℕ) (L : List (Fin 0 × Fin 3)) :
    ‖hamiltonianCommutatorIterate (pauliProductHamiltonian w J) m (pauliProduct L)‖ ≤
      (2 * (0 : ℝ)) ^ m * ∏ t ∈ Finset.range m,
        (((pauliProductSupport L).card + t * 0 : ℕ) : ℝ) :=
  norm_hamiltonianCommutatorIterate_pauliProduct_le w J 0 (le_refl 0) 0
    (fun j => (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp))
    (fun i => i.elim0) m L

/-- Check 6b (empty word): the empty word is the identity with empty support,
and its first commutator with any Hamiltonian vanishes identically. -/
example : pauliProduct ([] : List (Fin 1 × Fin 3)) = 1 := by simp [pauliProduct]

example : (pauliProductSupport ([] : List (Fin 1 × Fin 3))).card = 0 := by
  simp [pauliProductSupport]

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    hamiltonianCommutatorIterate H 1 1 = 0 := by
  simp [hamiltonianCommutatorIterate]

/-- Check 6c (`K = 0` algebra): zero couplings give the zero Hamiltonian, so
every positive-order iterate vanishes exactly, not just boundedly. -/
example :
    pauliProductHamiltonian (fun _ : Unit => ([] : List (Fin 1 × Fin 3)))
        (fun _ => (0 : ℝ)) = 0 := by
  simp [pauliProductHamiltonian]

example (w : Unit → List (Fin 1 × Fin 3)) (L : List (Fin 1 × Fin 3)) :
    hamiltonianCommutatorIterate (pauliProductHamiltonian w (fun _ => (0 : ℝ))) 1
      (pauliProduct L) = 0 := by
  have hH : pauliProductHamiltonian w (fun _ => (0 : ℝ)) = 0 := by
    simp [pauliProductHamiltonian]
  rw [hH]
  simp [hamiltonianCommutatorIterate]

/-- Check 6d (`k = 0` support algebra): the `t = 0` factor of the rising
product is the word's own support size, and with `k = 0` the rising product
stays constant in `t`. -/
example (ell : ℕ) (m : ℕ) :
    ∏ t ∈ Finset.range (m + 1), ((ell + t * 0 : ℕ) : ℝ) = ((ell : ℕ) : ℝ) ^ (m + 1) := by
  simp

/-- Check 6e (scalar `M` endpoints): zero temperature and zero strength both
give the scalar modular constant `M = 1`. -/
example (K : ℝ) (k : ℕ) :
    noncommutingPauliLocalModularConstant 0 K k = 1 :=
  noncommutingPauliLocalModularConstant_zero_temperature K k

example (β : ℝ) (k : ℕ) :
    noncommutingPauliLocalModularConstant β 0 k = 1 :=
  noncommutingPauliLocalModularConstant_zero_strength β k

/-! ## 7. Axiom audit of the headline proofs and the actual model -/

#print axioms hasSum_hamiltonianCommutatorIterate
#print axioms norm_matrixExp_conj_le_of_commutatorIterate_bound
#print axioms norm_hamiltonianCommutatorIterate_pauliProduct_le_of_support
#print axioms norm_hamiltonianCommutatorIterate_pauliProduct_le
#print axioms norm_pauliProduct_iteratedCommutator_le_factorial
#print axioms norm_matrixExp_conj_pauliProduct_le_localRadius
#print axioms norm_sharp_localPauli_le_noncommuting_localRadius
#print axioms norm_flat_localPauli_le_noncommuting_localRadius
#print axioms physicalPauliDoubleCommutatorGradient_le_of_local_strength
#print axioms physicalNoncommutingPauliGradientSq_growth_of_local_strength
#print axioms physicalNoncommutingPauliGradientSq_reverse_growth_of_local_strength
#print axioms xz_hamiltonian_matrix
#print axioms xz_hamiltonian_hermitian
#print axioms xz_not_pairwiseCommute
#print axioms xz_localModularConstant
#print axioms xz_sharp_le
#print axioms xz_flat_le

end QuantumAlgorithmResearchTests.GibbsIteratedLocalModularRegression
