import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingSecondSource
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization


/-! Strict independent consumer for the delivered collective second-source
module (file `NoncommutingSecondSource.lean`).

Every statement below restates the delivered theorem with its full literal
type before consuming it: the collective second-source estimate at the
analytic sufficient coefficient
`128 * k ^ 4 * K ^ 4 * M ^ 4 = 2 * (2 * √2 * k * K * M) ^ 4` with
`M = noncommutingPauliLocalModularConstant β K k`, for the *actual*
interaction Hamiltonian `pauliProductHamiltonian w J`, the original Gibbs
state `hermGibbs`, the original `3n` proposals `localPauliMatrix n p`
summed over all `Fin n × Fin 3` axes, and an arbitrary complex input `Y`.
Arbitrary (possibly repeated or empty) interaction words are used with the
original `pauliProductSupport` and `pauliProductLocalStrength` premises. No
pairwise-commutation (`hpair`), `‖H‖`, or H/proposal-conjugate hypothesis
occurs, and none is fabricated: the genuinely noncommuting one-site
Hamiltonian `H = X + Z` below proves its two interaction words actually
fail to commute, and the full endpoint is consumed there at `k = 1`,
`K = 2`, `β = 1 / 2` (inside the local radius `|β| * k * K < 2`). An exact
saturation control at `H = Z` proves `[H, [H, P]] = 4 • P` for `P ∈ {X, Y}`
and evaluates both sides of the collective estimate exactly (`LHS = 256`,
`RHS = 16` at the probe `Y = Z`, `ρ = 1`), so the instance-optimal
collective coefficient is exactly `16`: any smaller constant (in particular
one dropping a factor `2` or more) is FALSE at that instance. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsNoncommutingSecondSourceRegression

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-! ## 1. Full literal statements of the delivered module -/

/-- Check 1a: the second commutator source `secondSourceOperator` is the
written-out original-coordinates nested commutator, by `rfl`. -/
example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (p : Fin n × Fin 3) :
    secondSourceOperator w J p =
      pauliProductHamiltonian w J *
        (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
      (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) *
        pauliProductHamiltonian w J :=
  secondSourceOperator_eq w J p

/-- Check 1b: the exact two-pair expansion of the second commutator source,
with the original coefficients `2 * J j * J l`, all axes, and the two
concatenated words `p :: (w j ++ w l)` and `w l ++ p :: w j`. -/
example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (p : Fin n × Fin 3) :
    pauliProductHamiltonian w J *
        (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
      (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) *
        pauliProductHamiltonian w J =
      ∑ j ∈ pauliProductAffectedTerms w p,
        ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
          ((2 * J j * J l : ℝ) : ℂ) •
            (pauliProduct (p :: (w j ++ w l)) - pauliProduct (w l ++ p :: w j)) :=
  secondSourceCommutator_pauliProductHamiltonian w J p

/-- Check 1c: the exact `Y`-gradient expansion of the second source, with an
arbitrary complex `Y` and no commutation premise. -/
example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (p : Fin n × Fin 3) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    secondSourceOperator w J p * Y - Y * secondSourceOperator w J p =
      ∑ j ∈ pauliProductAffectedTerms w p,
        ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
          ((2 * J j * J l : ℝ) : ℂ) •
            ((pauliProduct (p :: (w j ++ w l)) * Y -
                Y * pauliProduct (p :: (w j ++ w l))) -
              (pauliProduct (w l ++ p :: w j) * Y -
                Y * pauliProduct (w l ++ p :: w j))) :=
  secondSourceGradient_pauliProductHamiltonian_eq w J p Y

/-- Check 1d: the per-axis weighted-Cauchy bound, full literal statement
with original support and local-strength premises and arbitrary complex
`Y`; no `hpair` and no H/Y commutation premise. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (p : Fin n × Fin 3) :
    kmsNorm ρ (secondSourceOperator w J p * Y - Y * secondSourceOperator w J p) ^ 2 ≤
      (4 * (k : ℝ) * K ^ 2) *
        ∑ j ∈ pauliProductAffectedTerms w p,
          ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
            2 * |J j| * |J l| *
              (kmsNorm ρ (pauliProduct (p :: (w j ++ w l)) * Y -
                  Y * pauliProduct (p :: (w j ++ w l))) ^ 2 +
                kmsNorm ρ (pauliProduct (w l ++ p :: w j) * Y -
                  Y * pauliProduct (w l ++ p :: w j)) ^ 2) :=
  kmsNorm_secondSourceGradient_sq_le w J ρ Y K hK0 hK k hk p

/-! ## 2. The literal generic collective theorem -/

/-- Check 2a: the genuinely noncommuting collective second-source estimate
for an *actual* product Hamiltonian at an arbitrary positive-definite
state, arbitrary complex `Y`, arbitrary (possibly repeated) interaction
words, original support/local-strength premises, and *explicit* sharp/flat
`M` premises. The constant involves neither the site number `n` nor `‖H‖`,
and no pairwise commutation or H/conjugate commutation premise occurs. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K M : ℝ) (hK0 : 0 ≤ K) (hM : 1 ≤ M)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    (∑ p : Fin n × Fin 3,
      kmsNorm ρ (secondSourceOperator w J p * Y - Y * secondSourceOperator w J p) ^ 2) ≤
      (128 * (k : ℝ) ^ 4 * K ^ 4 * (M ^ (2 * k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm ρ
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  noncommutingPauliProduct_secondSourceGradient_le w J hρ Y K M hK0 hM k hk hK
    hsharp hflat

/-! ## 3. The sharp Gibbs endpoint at the analytic sufficient coefficient -/

/-- Check 3a: the collective endpoint with the *original* Gibbs state
`hermGibbs (pauliProductHamiltonian w J) hH β`, all `3n` original
proposals, an arbitrary complex `Y`, and the constant
`128 * k ^ 4 * K ^ 4 * noncommutingPauliLocalModularConstant β K k ^ 4`
obtained from original local strength alone inside the local radius
`|β| * k * K < 2`. Full literal statement; no `hpair`, no `‖H‖`, no
H/proposal commutation premise. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
        (secondSourceOperator w J p * Y - Y * secondSourceOperator w J p) ^ 2) ≤
      (128 * (k : ℝ) ^ 4 * K ^ 4 *
        noncommutingPauliLocalModularConstant β K k ^ 4) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalPauliSecondSourceGradient_le_of_sharp_local_strength w J hH β K hK0 k hk1
    hk hK hsmall Y

/-- Check 3b: the endpoint restated with the second commutator written out
in the original coordinates, full literal statement. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      ((pauliProductHamiltonian w J *
          (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
        (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) *
          pauliProductHamiltonian w J) * Y -
        Y * (pauliProductHamiltonian w J *
          (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
        (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) *
          pauliProductHamiltonian w J)) ^ 2) ≤
      (128 * (k : ℝ) ^ 4 * K ^ 4 *
        noncommutingPauliLocalModularConstant β K k ^ 4) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalPauliSecondSourceGradient_le_of_sharp_local_strength' w J hH β K hK0 k hk1
    hk hK hsmall Y

/-- Check 3c: the collective coefficient equals twice the fourth power of
the analytic sufficient bare rate `2 * √2 * k * K * M`, i.e.
`128 k⁴K⁴M⁴ = 2 κ⁴` with `κ = 2√2 k K M`. -/
example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hsmall : |β| * (k : ℝ) * K < 2) :
    128 * (k : ℝ) ^ 4 * K ^ 4 * noncommutingPauliLocalModularConstant β K k ^ 4 =
      2 * (2 * Real.sqrt 2 * (k : ℝ) * K *
        noncommutingPauliLocalModularConstant β K k) ^ 4 :=
  noncommutingSecondSourceSharpCoefficient_eq β K hK0 k hsmall

/-- Check 3d: the single-site word cost at locality `2 * k - 1` is at most
the fourth power of the full local modular constant. -/
example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hsmall : |β| * (k : ℝ) * K < 2) :
    (noncommutingPauliSingleSiteModularConstant β K k ^ (2 * k - 1)) ^ 2 ≤
      noncommutingPauliLocalModularConstant β K k ^ 4 :=
  noncommutingSingleSiteModular_wordCost_le_two_k β K hK0 k hk1 hsmall

/-! ## 4. One-site genuinely noncommuting Hamiltonian `H = X + Z` -/

private def xzWord : Fin 2 → List (Fin 1 × Fin 3) :=
  fun j => if j = 0 then [(0, 0)] else [(0, 2)]

private def xzJ : Fin 2 → ℝ := fun _ => 1

private theorem xzWord_zero : xzWord 0 = [(0, 0)] := by simp [xzWord]

private theorem xzWord_one : xzWord 1 = [(0, 2)] := by simp [xzWord]

private theorem xz_product_zero :
    pauliProduct (xzWord 0) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := by
  rw [xzWord_zero]
  simp [pauliProduct]

private theorem xz_product_one :
    pauliProduct (xzWord 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  rw [xzWord_one]
  simp [pauliProduct]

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

/-- The actual one-site interaction Hamiltonian is the concrete matrix
`X + Z` on the two-dimensional one-site Hilbert space. -/
theorem xz_hamiltonian_matrix :
    pauliProductHamiltonian xzWord xzJ =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  simp [pauliProductHamiltonian, xz_product_zero, xz_product_one, Fin.sum_univ_two, xzJ]

theorem xz_hamiltonian_hermitian :
    (pauliProductHamiltonian xzWord xzJ).IsHermitian := by
  rw [xz_hamiltonian_matrix]
  exact (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)).add (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2))

private theorem xz_mul_norm :
    ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ = 1 := by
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
      _ = ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ * 1 := by
            rw [hnormZ]
      _ = ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)‖ := by ring
  exact le_antisymm hle hge

theorem xz_anticommute :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)
      = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
  simpa using Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X 1 0

/-- Check 4a: the two interaction words genuinely do not commute, so no
`hpair`-style premise can ever hold for this Hamiltonian. -/
theorem xz_not_pairwiseCommute :
    ¬ (pauliProduct (xzWord 0) * pauliProduct (xzWord 1) =
        pauliProduct (xzWord 1) * pauliProduct (xzWord 0)) := by
  intro h
  rw [xz_product_zero, xz_product_one] at h
  have hself : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)
      = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) :=
    h.trans xz_anticommute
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
  have hnorm := xz_mul_norm
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-- Check 4b: the generic collective second-source theorem consumed at the
genuinely noncommuting `H = X + Z`, `k = 1`, `K = 2`, identity state, with
*proved* `M = 1` sharp/flat hypotheses and an arbitrary complex `Y`. -/
private theorem one_sharp (p : Fin 1 × Fin 3) :
    ‖sharp (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p)‖ ≤ 1 := by
  have hone : fourthRoot (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) = 1 := by simp [fourthRoot]
  rw [sharp, hone, inv_one, Matrix.mul_one, Matrix.one_mul]
  exact le_of_eq (opNorm_eq_one_of_hermitian_involution _
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 p) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 p))

private theorem one_flat (p : Fin 1 × Fin 3) :
    ‖flat (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p)‖ ≤ 1 := by
  have hone : fourthRoot (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) = 1 := by simp [fourthRoot]
  rw [flat, hone, inv_one, Matrix.mul_one, Matrix.one_mul]
  exact le_of_eq (opNorm_eq_one_of_hermitian_involution _
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 p) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 p))

example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    (∑ p : Fin 1 × Fin 3,
      kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        (secondSourceOperator xzWord xzJ p * Y - Y * secondSourceOperator xzWord xzJ p)
          ^ 2) ≤
      (128 * ((1 : ℕ) : ℝ) ^ 4 * 2 ^ 4 * (1 ^ (2 * 1 - 1)) ^ 2) *
        ∑ p : Fin 1 × Fin 3, kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2 :=
  noncommutingPauliProduct_secondSourceGradient_le xzWord xzJ Matrix.PosDef.one Y 2 1
    (by norm_num) (le_refl 1) 1 xz_hk xz_hK one_sharp one_flat

/-- Check 4c: the full sharp Gibbs endpoint consumed at the genuinely
noncommuting `H = X + Z` with `k = 1`, `K = 2`, `β = 1 / 2` inside the
local radius (`|β| * k * K = 1 < 2`), original Gibbs state, all three axes,
and an arbitrary complex `Y`. -/
example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    (∑ p : Fin 1 × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian xzWord xzJ) xz_hamiltonian_hermitian
        (1 / 2 : ℝ))
        (secondSourceOperator xzWord xzJ p * Y - Y * secondSourceOperator xzWord xzJ p)
          ^ 2) ≤
      (128 * ((1 : ℕ) : ℝ) ^ 4 * 2 ^ 4 *
        noncommutingPauliLocalModularConstant (1 / 2 : ℝ) 2 1 ^ 4) *
        ∑ p : Fin 1 × Fin 3,
          kmsNorm (hermGibbs (pauliProductHamiltonian xzWord xzJ)
            xz_hamiltonian_hermitian (1 / 2 : ℝ))
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2 :=
  physicalPauliSecondSourceGradient_le_of_sharp_local_strength xzWord xzJ
    xz_hamiltonian_hermitian (1 / 2 : ℝ) 2 (by norm_num) 1 (by norm_num) xz_hk xz_hK
    (by norm_num) Y

/-- Check 4d: the same endpoint consumption with an explicit *complex*
probe input `Y = i • Z`, confirming complex (not just Hermitian-real)
inputs flow through the literal statement. -/
example :
    (∑ p : Fin 1 × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian xzWord xzJ) xz_hamiltonian_hermitian
        (1 / 2 : ℝ))
        (secondSourceOperator xzWord xzJ p * Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
          Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * secondSourceOperator xzWord xzJ p) ^ 2)
      ≤
      (128 * ((1 : ℕ) : ℝ) ^ 4 * 2 ^ 4 *
        noncommutingPauliLocalModularConstant (1 / 2 : ℝ) 2 1 ^ 4) *
        ∑ p : Fin 1 × Fin 3,
          kmsNorm (hermGibbs (pauliProductHamiltonian xzWord xzJ)
            xz_hamiltonian_hermitian (1 / 2 : ℝ))
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
            Complex.I • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2 :=
  physicalPauliSecondSourceGradient_le_of_sharp_local_strength xzWord xzJ
    xz_hamiltonian_hermitian (1 / 2 : ℝ) 2 (by norm_num) 1 (by norm_num) xz_hk xz_hK
    (by norm_num) _

/-! ## 5. Repeated-letter word -/

/-- A repeated-letter word: `[X, X]` squares to the identity and its
support `{0}` has card one (not two), so the support premise is not
double-counted; the Hamiltonian is `1 + Z`. -/
private def repWord : Fin 2 → List (Fin 1 × Fin 3) :=
  fun j => if j = 0 then [(0, 0), (0, 0)] else [(0, 2)]

private def repJ : Fin 2 → ℝ := fun _ => 1

private theorem repWord_zero : repWord 0 = [(0, 0), (0, 0)] := by simp [repWord]

private theorem repWord_one : repWord 1 = [(0, 2)] := by simp [repWord]

private theorem rep_product_zero :
    pauliProduct (repWord 0) = (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) := by
  rw [repWord_zero]
  show Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * 1) = 1
  rw [Matrix.mul_one]
  exact Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 0)

private theorem rep_product_one :
    pauliProduct (repWord 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  rw [repWord_one]
  simp [pauliProduct]

/-- The repeated-letter support is not double-counted: card one. -/
theorem rep_support_card :
    (pauliProductSupport (repWord 0)).card = 1 := by
  rw [repWord_zero]
  simp [pauliProductSupport]

private theorem rep_hk : ∀ j : Fin 2, (pauliProductSupport (repWord j)).card ≤ 1 := by
  intro j
  fin_cases j <;> simp [repWord_zero, repWord_one, pauliProductSupport]

private theorem rep_hK : ∀ i : Fin 1, pauliProductLocalStrength repWord repJ i ≤ 2 := by
  intro i
  have h1 : pauliProductLocalStrength repWord repJ i ≤ ∑ j : Fin 2, |repJ j| := by
    unfold pauliProductLocalStrength pauliProductIncidentTerms
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => abs_nonneg _)
  rw [Fin.sum_univ_two] at h1
  norm_num [repJ] at h1
  exact h1

theorem rep_hamiltonian_matrix :
    pauliProductHamiltonian repWord repJ =
      (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  simp [pauliProductHamiltonian, rep_product_zero, rep_product_one, Fin.sum_univ_two, repJ]

theorem rep_hamiltonian_hermitian : (pauliProductHamiltonian repWord repJ).IsHermitian := by
  rw [rep_hamiltonian_matrix]
  have hone : ((1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))).IsHermitian := by
    simp [Matrix.IsHermitian]
  exact hone.add (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2))

/-- Check 5a: the full sharp endpoint consumed for the repeated-letter
instance at `k = 1`, `K = 2`, `β = 1 / 2`, arbitrary complex `Y`. -/
example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    (∑ p : Fin 1 × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian repWord repJ)
        rep_hamiltonian_hermitian (1 / 2 : ℝ))
        (secondSourceOperator repWord repJ p * Y - Y * secondSourceOperator repWord repJ p)
          ^ 2) ≤
      (128 * ((1 : ℕ) : ℝ) ^ 4 * 2 ^ 4 *
        noncommutingPauliLocalModularConstant (1 / 2 : ℝ) 2 1 ^ 4) *
        ∑ p : Fin 1 × Fin 3,
          kmsNorm (hermGibbs (pauliProductHamiltonian repWord repJ)
            rep_hamiltonian_hermitian (1 / 2 : ℝ))
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2 :=
  physicalPauliSecondSourceGradient_le_of_sharp_local_strength repWord repJ
    rep_hamiltonian_hermitian (1 / 2 : ℝ) 2 (by norm_num) 1 (by norm_num) rep_hk rep_hK
    (by norm_num) Y

/-! ## 6. Degenerate parameters: `β = 0` and `K = 0` -/

/-- Check 6a (zero temperature): at `β = 0` the local modular constant is
exactly `1`, so the collective coefficient is exactly `128 * k ^ 4 * K ^ 4`
and equals the analytic `2 * (2 * √2 * k * K) ^ 4`. -/
example (K : ℝ) (k : ℕ) :
    128 * (k : ℝ) ^ 4 * K ^ 4 * noncommutingPauliLocalModularConstant 0 K k ^ 4 =
      128 * (k : ℝ) ^ 4 * K ^ 4 := by
  simp

example (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) :
    128 * (k : ℝ) ^ 4 * K ^ 4 * noncommutingPauliLocalModularConstant 0 K k ^ 4 =
      2 * (2 * Real.sqrt 2 * (k : ℝ) * K) ^ 4 := by
  rw [noncommutingSecondSourceSharpCoefficient_eq 0 K hK0 k (by simp)]
  simp

/-- Check 6b (zero temperature, consumption): the endpoint consumed at
`β = 0` for the genuinely noncommuting `H = X + Z` at `k = 1`, `K = 2`. -/
example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    (∑ p : Fin 1 × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian xzWord xzJ) xz_hamiltonian_hermitian 0)
        (secondSourceOperator xzWord xzJ p * Y - Y * secondSourceOperator xzWord xzJ p)
          ^ 2) ≤
      (128 * ((1 : ℕ) : ℝ) ^ 4 * 2 ^ 4) *
        ∑ p : Fin 1 × Fin 3,
          kmsNorm (hermGibbs (pauliProductHamiltonian xzWord xzJ)
            xz_hamiltonian_hermitian 0)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2 := by
  have h := physicalPauliSecondSourceGradient_le_of_sharp_local_strength xzWord xzJ
    xz_hamiltonian_hermitian 0 2 (by norm_num) 1 (by norm_num) xz_hk xz_hK
    (by norm_num) Y
  simpa using h

/-- Check 6c (zero strength, empty words): with empty interaction words and
zero couplings the estimate holds at `K = 0`, forcing the exact vanishing
of the whole second-source gradient sum at the original Gibbs state. -/
private theorem empty_hermitian :
    (pauliProductHamiltonian (fun _ : Unit => ([] : List (Fin 1 × Fin 3)))
      (fun _ => (0 : ℝ))).IsHermitian := by
  have hz : pauliProductHamiltonian (fun _ : Unit => ([] : List (Fin 1 × Fin 3)))
      (fun _ => (0 : ℝ)) = 0 := by
    simp [pauliProductHamiltonian, pauliProduct]
  rw [hz]
  simp [Matrix.IsHermitian]

example (β : ℝ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    (∑ p : Fin 1 × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian (fun _ : Unit => []) (fun _ => 0))
        empty_hermitian β)
        (secondSourceOperator (fun _ : Unit => []) (fun _ => (0 : ℝ)) p * Y -
          Y * secondSourceOperator (fun _ : Unit => []) (fun _ => (0 : ℝ)) p) ^ 2)
      = 0 := by
  have h := physicalPauliSecondSourceGradient_le_of_sharp_local_strength
    (fun _ : Unit => ([] : List (Fin 1 × Fin 3))) (fun _ => (0 : ℝ))
    empty_hermitian β 0 (le_refl 0) 1 (by norm_num)
    (fun j => by simp [pauliProductSupport])
    (fun i => le_refl 0)
    (by have h0 : |β| * ((1 : ℕ) : ℝ) * 0 = 0 := by ring
        rw [h0]
        norm_num) Y
  have h0 : (128 * ((1 : ℕ) : ℝ) ^ 4 * (0 : ℝ) ^ 4 *
      noncommutingPauliLocalModularConstant β 0 1 ^ 4) = 0 := by
    simp [noncommutingPauliLocalModularConstant_zero_strength]
  rw [h0, zero_mul] at h
  exact le_antisymm h (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ## 7. `n = 0` algebra -/

/-- Check 7a: with no site at all the generic collective theorem is consumed
at `K = k = 0` and the identity state, with vacuous sharp/flat premises. -/
example (w : Unit → List (Fin 0 × Fin 3)) (J : Unit → ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    (∑ p : Fin 0 × Fin 3,
      kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))
        (secondSourceOperator w J p * Y - Y * secondSourceOperator w J p) ^ 2) ≤
      (128 * ((0 : ℕ) : ℝ) ^ 4 * 0 ^ 4 * (1 ^ (2 * 0 - 1)) ^ 2) *
        ∑ p : Fin 0 × Fin 3, kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p) ^ 2 :=
  noncommutingPauliProduct_secondSourceGradient_le w J
    (ρ := (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))) Matrix.PosDef.one Y 0 1
    (le_refl 0) (le_refl 1) 0
    (fun j => (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp))
    (fun i => i.elim0)
    (fun p => isEmptyElim p) (fun p => isEmptyElim p)

/-- Check 7b: both labelled sums are empty, so the `n = 0` left side is
exactly zero. -/
example (w : Unit → List (Fin 0 × Fin 3)) (J : Unit → ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    (∑ p : Fin 0 × Fin 3,
      kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))
        (secondSourceOperator w J p * Y - Y * secondSourceOperator w J p) ^ 2) = 0 := by
  simp

/-! ## 8. Exact saturation and negative controls at `H = Z`, `P = X` -/

private def zWord : Unit → List (Fin 1 × Fin 3) := fun _ => [(0, 2)]

private def zJ : Unit → ℝ := fun _ => 1

private theorem z_hamiltonian :
    pauliProductHamiltonian zWord zJ = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  simp [pauliProductHamiltonian, pauliProduct, zWord, zJ]

private theorem z_hermitian : (pauliProductHamiltonian zWord zJ).IsHermitian := by
  rw [z_hamiltonian]
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2)

private theorem z_hk : ∀ j : Unit, (pauliProductSupport (zWord j)).card ≤ 1 := by
  intro j
  simp [zWord, pauliProductSupport]

private theorem z_hK : ∀ i : Fin 1, pauliProductLocalStrength zWord zJ i ≤ 1 := by
  intro i
  have h1 : pauliProductLocalStrength zWord zJ i ≤ ∑ j : Unit, |zJ j| := by
    unfold pauliProductLocalStrength pauliProductIncidentTerms
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => abs_nonneg _)
  simp [zJ] at h1
  exact h1

/-- General same-site different-axis anticommutation with `Z`, derived from
the full product-conjugation lemma. -/
private theorem anticommute_z {p : Fin 1 × Fin 3}
    (hanti : pauliLetterAnticommutes p (0, 2)) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p
      = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
  have hconj : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p
      = if pauliLetterAnticommutes p (0, 2) then -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))
        else Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) :=
    localPauliMatrix_conjugate_localPauliMatrix p (0, 2)
  rw [ite_eq_left hanti] at hconj
  have hstep : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p)
      = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 p, Matrix.one_mul]
  calc Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p
      = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p *
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) :=
        hstep.symm
    _ = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by rw [hconj]
    _ = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
        rw [Matrix.mul_neg]

/-- The exact second-source identity: for `H = Z` and any same-site axis
`P ≠ Z` (so `P` anticommutes with `Z`), the second commutator source
`[H, [H, P]]` is exactly `4 • P`. -/
private theorem z_secondSource_eq {p : Fin 1 × Fin 3}
    (hcomm : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p
      = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))) :
    secondSourceOperator zWord zJ p = (4 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p := by
  rw [secondSourceOperator_eq]
  simp only [z_hamiltonian]
  have hz2 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 1 :=
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 2)
  have e1 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) = (2 : ℂ) •
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p := by
    have hz1 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) *
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p)
        = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p := by
      rw [← Matrix.mul_assoc, hz2, Matrix.one_mul]
    have hz3 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) *
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))
        = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) := by
      rw [← Matrix.mul_assoc, hcomm, ← neg_mul, Matrix.mul_assoc, hz2,
        Matrix.mul_one]
    rw [Matrix.mul_sub, hz1, hz3, sub_neg_eq_add]
    module
  have e2 : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p -
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) *
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = -((2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) := by
    have hz4 : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) := by
      rw [hcomm, ← neg_mul, Matrix.mul_assoc, hz2, Matrix.mul_one]
    have hz5 : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p := by
      rw [Matrix.mul_assoc, hz2, Matrix.mul_one]
    rw [Matrix.sub_mul, hz4, hz5]
    module
  rw [e1, e2, sub_neg_eq_add]
  module

/-- Check 8a (exact `[H, [H, P]] = 4 • X` at `H = Z`, `P = X`). -/
theorem z_secondSource_X :
    secondSourceOperator zWord zJ (0, 0) = (4 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) :=
  z_secondSource_eq (anticommute_z (by
    unfold pauliLetterAnticommutes
    simp))

/-- Check 8b (same at `P = Y`): the second commutator source is exactly
`4 • Y`. -/
theorem z_secondSource_Y :
    secondSourceOperator zWord zJ (0, 1) = (4 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) :=
  z_secondSource_eq (anticommute_z (by
    unfold pauliLetterAnticommutes
    simp))

/-- Check 8c (`P = Z`): the second commutator source vanishes. -/
theorem z_secondSource_Z : secondSourceOperator zWord zJ (0, 2) = 0 := by
  rw [secondSourceOperator_eq]
  simp only [z_hamiltonian, sub_self, Matrix.mul_zero, Matrix.zero_mul]

/-- Check 8d: the second commutator norm is exactly `4 * k * K ^ 2` at
`k = K = 1`, i.e. the nested operator norm is `4`. -/
theorem z_secondSource_norm :
    ‖secondSourceOperator zWord zJ (0, 0)‖ = 4 := by
  rw [z_secondSource_X, norm_smul]
  rw [opNorm_eq_one_of_hermitian_involution _ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0))
    (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 0))]
  norm_num

/-- Check 8e (negative control, missing factor two): a collective
coefficient `≤ 2` on the operator norm is FALSE; the norm is `4`, not `2`. -/
example : ¬ (‖secondSourceOperator zWord zJ (0, 0)‖ ≤ (2 : ℝ)) := by
  intro h
  rw [z_secondSource_norm] at h
  norm_num at h

/-- The KMS norm at the identity state of any `A` with `Aᴴ * A = r • 1`:
it is the Frobenius norm, so exactly `√(r * 2)`. -/
private theorem kmsNorm_one_sq_of {A : Operator 2} (r : ℝ)
    (hA : Aᴴ * A = ((r : ℝ) : ℂ) • 1) :
    kmsNorm (1 : Operator 2) A ^ 2 = r * 2 := by
  rw [kmsNorm, Real.sq_sqrt (kmsInner_re_self_nonneg 1 _), kmsInner]
  have hsqrt : CFC.sqrt (1 : Operator 2) = 1 := CFC.sqrt_one
  rw [hsqrt]
  simp only [Matrix.mul_one, hA, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  norm_num

private theorem zy_anticommute :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1)
      = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) :=
  anticommute_z (by
    unfold pauliLetterAnticommutes
    simp)

/-- The word `X * Z` is an anti-Hermitian involution-up-to-sign, so
`(X * Z)ᴴ * (X * Z) = 1`. -/
private theorem xzW_conjTranspose_mul :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))ᴴ *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) = 1 := by
  have hW2 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) = -1 := by
    calc Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) *
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))
        = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) *
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)) *
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
          simp only [Matrix.mul_assoc]
      _ = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) *
            -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) *
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by rw [xz_anticommute]
      _ = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) *
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))) := by
          rw [Matrix.mul_neg, neg_mul]
          simp only [Matrix.mul_assoc]
      _ = -((1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) *
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))) := by
          rw [Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 0)]
      _ = -((1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) *
            (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))) := by
          rw [Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 2)]
      _ = -(1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) := by rw [Matrix.one_mul]
  have hWstar : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))ᴴ
      = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
    rw [Matrix.conjTranspose_mul, (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2)).eq,
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)).eq]
    exact xz_anticommute
  rw [hWstar, neg_mul, hW2, neg_neg]

/-- The `Y`-axis word `Y * Z` is likewise anti-Hermitian with
`(Y * Z) * (Y * Z) = -1`, so `(Y * Z)ᴴ * (Y * Z) = 1`. -/
private theorem yzW_conjTranspose_mul :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))ᴴ *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) = 1 := by
  have hW2 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) = -1 := by
    calc Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) *
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))
        = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) *
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1)) *
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
          simp only [Matrix.mul_assoc]
      _ = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) *
            -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) *
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by rw [zy_anticommute]
      _ = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) *
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))) := by
          rw [Matrix.mul_neg, neg_mul]
          simp only [Matrix.mul_assoc]
      _ = -((1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) *
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))) := by
          rw [Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 1)]
      _ = -((1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) *
            (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))) := by
          rw [Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 2)]
      _ = -(1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) := by rw [Matrix.one_mul]
  have hWstar : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))ᴴ
      = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
    rw [Matrix.conjTranspose_mul, (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2)).eq,
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 1)).eq]
    exact zy_anticommute
  rw [hWstar, neg_mul, hW2, neg_neg]

/-- First-order commutator identities at `H = Z`, probe `Z`. -/
private theorem xz_first_commutator :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)
      = (2 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
  rw [xz_anticommute, sub_neg_eq_add]
  module

private theorem yz_first_commutator :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1)
      = (2 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
  rw [zy_anticommute, sub_neg_eq_add]
  module

/-- The second-source gradients at the probe `Z`: exactly `8 • (X * Z)`,
`8 • (Y * Z)`, and `0` on the three axes. -/
private theorem z_secondSource_gradient_x :
    secondSourceOperator zWord zJ (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * secondSourceOperator zWord zJ (0, 0)
      = (8 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
  rw [z_secondSource_X, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    xz_first_commutator, smul_smul]
  congr 1
  norm_num

private theorem z_secondSource_gradient_y :
    secondSourceOperator zWord zJ (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * secondSourceOperator zWord zJ (0, 1)
      = (8 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
  rw [z_secondSource_Y, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    yz_first_commutator, smul_smul]
  congr 1
  norm_num

private theorem z_secondSource_gradient_z :
    secondSourceOperator zWord zJ (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * secondSourceOperator zWord zJ (0, 2)
      = 0 := by
  rw [z_secondSource_Z, Matrix.zero_mul, Matrix.mul_zero, sub_self]

/-- Check 8f (exact saturation values): at `H = Z`, `ρ = 1`, probe `Y = Z`,
the collective left side is *exactly* `256` and the proposal-gradient right
side is *exactly* `16`, so the instance-optimal collective coefficient is
exactly `16`. -/
theorem z_saturation_values :
    (∑ p : Fin 1 × Fin 3,
      kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        (secondSourceOperator zWord zJ p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * secondSourceOperator zWord zJ p) ^ 2) = 256 ∧
      (∑ p : Fin 1 × Fin 3, kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2) = 16 := by
  have hX : ((8 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)))ᴴ *
      ((8 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)))
      = ((128 / 2 : ℝ) : ℂ) • 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      xzW_conjTranspose_mul]
    norm_num
  have hY : ((8 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)))ᴴ *
      ((8 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)))
      = ((128 / 2 : ℝ) : ℂ) • 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      yzW_conjTranspose_mul]
    norm_num
  have h2X : ((2 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)))ᴴ *
      ((2 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)))
      = ((8 / 2 : ℝ) : ℂ) • 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      xzW_conjTranspose_mul]
    norm_num
  have h2Y : ((2 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)))ᴴ *
      ((2 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)))
      = ((8 / 2 : ℝ) : ℂ) • 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      yzW_conjTranspose_mul]
    norm_num
  have vL0 : kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
      (secondSourceOperator zWord zJ (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * secondSourceOperator zWord zJ (0, 0)) ^ 2 = 128 := by
    rw [z_secondSource_gradient_x]
    exact (kmsNorm_one_sq_of (128 / 2 : ℝ) hX).trans (by norm_num)
  have vL1 : kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
      (secondSourceOperator zWord zJ (0, 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * secondSourceOperator zWord zJ (0, 1)) ^ 2 = 128 := by
    rw [z_secondSource_gradient_y]
    exact (kmsNorm_one_sq_of (128 / 2 : ℝ) hY).trans (by norm_num)
  have vL2 : kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
      (secondSourceOperator zWord zJ (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * secondSourceOperator zWord zJ (0, 2)) ^ 2 = 0 := by
    rw [z_secondSource_gradient_z]
    simp [kmsNorm, kmsInner]
  have vR0 : kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 ((0 : Fin 1), 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 ((0 : Fin 1), 0)) ^ 2 = 8 := by
    rw [xz_first_commutator]
    exact (kmsNorm_one_sq_of (8 / 2 : ℝ) h2X).trans (by norm_num)
  have vR1 : kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 ((0 : Fin 1), 1) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 ((0 : Fin 1), 1)) ^ 2 = 8 := by
    rw [yz_first_commutator]
    exact (kmsNorm_one_sq_of (8 / 2 : ℝ) h2Y).trans (by norm_num)
  have vR2 : kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 ((0 : Fin 1), 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 ((0 : Fin 1), 2)) ^ 2 = 0 := by
    rw [sub_self]
    simp [kmsNorm, kmsInner]
  constructor
  · rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [vL0, vL1, vL2]
    norm_num
  · rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [vR0, vR1, vR2]
    norm_num

/-- Check 8g (negative control, factor two): a collective coefficient `8`
is FALSE at the saturating instance (`256 > 8 * 16`); in particular no
dropped-factor restatement can replace the delivered constant. -/
example : ¬ ((∑ p : Fin 1 × Fin 3,
      kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        (secondSourceOperator zWord zJ p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * secondSourceOperator zWord zJ p) ^ 2) ≤
      8 * (∑ p : Fin 1 × Fin 3, kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2)) := by
  obtain ⟨hL, hR⟩ := z_saturation_values
  rw [hL, hR]
  norm_num

/-- Check 8h (negative control, sharp threshold): even a coefficient `15`
is FALSE at this instance; the instance-optimal collective coefficient is
exactly `16`, and the delivered `128 * k ^ 4 * K ^ 4 * M ^ 4 = 128` holds. -/
example : ¬ ((∑ p : Fin 1 × Fin 3,
      kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        (secondSourceOperator zWord zJ p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * secondSourceOperator zWord zJ p) ^ 2) ≤
      15 * (∑ p : Fin 1 × Fin 3, kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2)) := by
  obtain ⟨hL, hR⟩ := z_saturation_values
  rw [hL, hR]
  norm_num

/-- Check 8i (positive consumption at the saturating instance): at `β = 0`
(so `M = 1`), `k = K = 1`, the delivered endpoint states
`256 ≤ 128 * 1 * 1 * 1 * 16`, which is exactly the (true) delivered claim
consumed on the saturating instance. -/
example :
    (∑ p : Fin 1 × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian zWord zJ) z_hermitian 0)
        (secondSourceOperator zWord zJ p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * secondSourceOperator zWord zJ p) ^ 2) ≤
      (128 * ((1 : ℕ) : ℝ) ^ 4 * 1 ^ 4 *
        noncommutingPauliLocalModularConstant 0 1 1 ^ 4) *
        ∑ p : Fin 1 × Fin 3,
          kmsNorm (hermGibbs (pauliProductHamiltonian zWord zJ) z_hermitian 0)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2 :=
  physicalPauliSecondSourceGradient_le_of_sharp_local_strength zWord zJ
    z_hermitian 0 1 (by norm_num) 1 (by norm_num) z_hk z_hK (by norm_num) _

#print axioms secondSourceOperator_eq
#print axioms secondSourceCommutator_pauliProductHamiltonian
#print axioms secondSourceGradient_pauliProductHamiltonian_eq
#print axioms kmsNorm_secondSourceGradient_sq_le
#print axioms noncommutingPauliProduct_secondSourceGradient_le
#print axioms physicalPauliSecondSourceGradient_le_of_sharp_local_strength
#print axioms physicalPauliSecondSourceGradient_le_of_sharp_local_strength'
#print axioms noncommutingSecondSourceSharpCoefficient_eq
#print axioms noncommutingSingleSiteModular_wordCost_le_two_k
#print axioms xz_not_pairwiseCommute
#print axioms z_secondSource_X
#print axioms z_secondSource_Y
#print axioms z_secondSource_Z
#print axioms z_secondSource_norm

end QuantumAlgorithmResearchTests.GibbsNoncommutingSecondSourceRegression
