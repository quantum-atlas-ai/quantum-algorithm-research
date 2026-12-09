import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingGradientPairing
import QuantumAlgorithmResearch.GibbsParentHamiltonian.LocalPauliNestedCommutator
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity


/-! Strict independent consumers for the delivered noncommuting-interaction
gradient modules (files `NoncommutingPauliGradient.lean`,
`LocalPauliNestedCommutator.lean`, `KmsGradientCauchy.lean`,
`NoncommutingGradientPairing.lean`).

Every statement below restates the delivered theorem with its full literal
type before consuming it: the `8 * k ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2`
interaction-gradient estimate with an arbitrary complex `Y`, arbitrary
(possibly repeated) interaction words, the original `pauliProductSupport` and
`pauliProductLocalStrength` premises and *explicit* sharp/flat `M` premises.
No pairwise-commutation (`hpair`) or H/proposal-conjugate hypothesis occurs,
and none is fabricated: the genuinely noncommuting one-site Hamiltonian
`H = X + Z` below proves the words actually fail to commute. A saturating
negative control at `H = Z`, `P = X` shows the nested-commutator norm is
exactly `4 * k * K ^ 2`, so a `K ^ 2` bound (and any sharper `2 * k * K ^ 2`
claim) is FALSE at `k = K = 1`; no nonexistent factor-`K` bound is proved and
no relative parent comparison is claimed. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsNoncommutingLocalRegression

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-! ## 1. The literal interaction-gradient theorem -/

/-- Check 1: the full literal `8 * k ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2` estimate
for an *actual* interaction Hamiltonian, arbitrary complex `Y`, arbitrary
repeated words, original support/local-strength premises, and explicit sharp
and flat `M` premises. There is no `hpair` and no H-PHP commutation premise. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K M : ℝ) (hK0 : 0 ≤ K) (hM : 1 ≤ M)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    (∑ p : Fin n × Fin 3,
      kmsNorm ρ ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (8 * (k : ℝ) ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm ρ
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  noncommutingPauliProduct_doubleCommutatorGradient_le w J hρ Y K M hK0 hM k hk hK
    hsharp hflat

/-! ## 2. Same-Gibbs specialization, pairing bound, and core cases -/

/-- Check 2a: the same-Gibbs specialization keeps the sharp/flat local modular
multiplier premises *explicit*; no uniform `M` is claimed without proof. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K M : ℝ) (hK0 : 0 ≤ K)
    (hM : 1 ≤ M)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsharp : ∀ p : Fin n × Fin 3,
      ‖sharp (hermGibbs (pauliProductHamiltonian w J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3,
      ‖flat (hermGibbs (pauliProductHamiltonian w J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
            pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (8 * (k : ℝ) ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalGibbs_noncommutingDoubleCommutatorGradient_le w J hH β K M hK0 hM k hk hK
    hsharp hflat Y

/-- Check 2b: the pairing bound consumed with the complete literal statement,
again without any commutation premise. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K M : ℝ) (hK0 : 0 ≤ K) (hM : 1 ≤ M)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    |2 * ∑ p : Fin n × Fin 3, (kmsInner ρ
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
      (Complex.I • ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)))).re| ≤
      2 * Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm ρ
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  noncommutingPauliProduct_gradientPairing_le w J hρ Y K M hK0 hM k hk hK hsharp hflat

/-- The KMS Cauchy machinery itself: the thermal sandwich is isometric. -/
example (ρ X : Operator 2) : ‖Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector (thermalSandwich ρ X)‖ = kmsNorm ρ X :=
  norm_sourceEuclideanVector_thermalSandwich ρ X

/-- The weighted Cauchy pairing inequality behind the pairing bound. -/
example (ρ : Operator 2) (X Y : Fin 2 → Operator 2) :
    |∑ i, (kmsInner ρ (X i) (Y i)).re| ^ 2 ≤
      (∑ i, kmsNorm ρ (X i) ^ 2) * ∑ i, kmsNorm ρ (Y i) ^ 2 :=
  abs_sum_re_kmsInner_sq_le_source ρ X Y

/-- Explicit `M` hypotheses at the identity state: the identity has
`sharp = flat = id`, and every local Pauli axis has operator norm one, so
`M = 1` is *proved*, not fabricated. -/
private theorem one_fourthRoot :
    fourthRoot (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) = 1 := by
  simp [fourthRoot]

private theorem one_sharp (p : Fin 1 × Fin 3) :
    ‖sharp (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p)‖ ≤ 1 := by
  rw [sharp, one_fourthRoot, inv_one, Matrix.mul_one, Matrix.one_mul]
  exact le_of_eq (opNorm_eq_one_of_hermitian_involution _
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 p) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 p))

private theorem one_flat (p : Fin 1 × Fin 3) :
    ‖flat (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p)‖ ≤ 1 := by
  rw [flat, one_fourthRoot, inv_one, Matrix.mul_one, Matrix.one_mul]
  exact le_of_eq (opNorm_eq_one_of_hermitian_involution _
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 p) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 p))

/-- Check 2c (n = 0 core case, consumption): with no site at all the estimate
is consumed at `K = k = 0` with vacuous sharp/flat premises. -/
example (w : Unit → List (Fin 0 × Fin 3)) (J : Unit → ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    (∑ p : Fin 0 × Fin 3,
      kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p) * Y -
          Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p * pauliProductHamiltonian w J -
            pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p)) ^ 2) ≤
      (8 * ((0 : ℕ) : ℝ) ^ 2 * 0 ^ 2 * (1 ^ (0 - 1)) ^ 2) *
        ∑ p : Fin 0 × Fin 3, kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p) ^ 2 :=
  noncommutingPauliProduct_doubleCommutatorGradient_le w J
    (ρ := (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))) Matrix.PosDef.one Y 0 1
    (le_refl 0) (le_refl 1) 0
    (fun j => (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp))
    (fun i => i.elim0)
    (fun p => isEmptyElim p) (fun p => isEmptyElim p)

/-- Check 2c (n = 0 core case, value): both labelled sums are empty. -/
example (w : Unit → List (Fin 0 × Fin 3)) (J : Unit → ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    (∑ p : Fin 0 × Fin 3,
      kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p) * Y -
          Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p * pauliProductHamiltonian w J -
            pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0 p)) ^ 2) = 0 := by
  simp

/-- Check 2d (K = 0 core case): with all couplings zero the interaction
gradient vanishes identically, exactly as the estimate forces. -/
private def xzWord : Fin 2 → List (Fin 1 × Fin 3) :=
  fun j => if j = 0 then [(0, 0)] else [(0, 2)]

private def xzJ : Fin 2 → ℝ := fun _ => 1

private theorem xzWord_zero : xzWord 0 = [(0, 0)] := by
  simp [xzWord]

private theorem xzWord_one : xzWord 1 = [(0, 2)] := by
  simp [xzWord]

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

example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    (∑ p : Fin 1 × Fin 3,
      kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * pauliProductHamiltonian xzWord (fun _ => 0) -
          pauliProductHamiltonian xzWord (fun _ => 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) * Y -
          Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * pauliProductHamiltonian xzWord (fun _ => 0) -
            pauliProductHamiltonian xzWord (fun _ => 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p)) ^ 2)
      = 0 := by
  have h := noncommutingPauliProduct_doubleCommutatorGradient_le xzWord (fun _ => 0)
    (ρ := (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))) Matrix.PosDef.one Y 0 1
    (le_refl 0) (le_refl 1) 1 xz_hk
    (fun i => by
      have h1 : pauliProductLocalStrength xzWord (fun _ => (0 : ℝ)) i
          ≤ ∑ j : Fin 2, |(0 : ℝ)| := by
        unfold pauliProductLocalStrength pauliProductIncidentTerms
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => abs_nonneg _)
      simp at h1
      exact h1)
    one_sharp one_flat
  norm_num at h
  exact le_antisymm h (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Check 2e (k = 0 / empty-word core case): words with empty support give a
scalar (here zero) Hamiltonian; the estimate again forces the exact zero. -/
example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    (∑ p : Fin 1 × Fin 3,
      kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * pauliProductHamiltonian (fun _ : Unit => []) (fun _ => 0) -
          pauliProductHamiltonian (fun _ : Unit => []) (fun _ => 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) * Y -
          Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * pauliProductHamiltonian (fun _ : Unit => []) (fun _ => 0) -
            pauliProductHamiltonian (fun _ : Unit => []) (fun _ => 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p))
          ^ 2) = 0 := by
  have h := noncommutingPauliProduct_doubleCommutatorGradient_le
    (fun _ : Unit => ([] : List (Fin 1 × Fin 3))) (fun _ => 0)
    (ρ := (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))) Matrix.PosDef.one Y 0 1
    (le_refl 0) (le_refl 1) 0
    (fun j => by simp [pauliProductSupport])
    (fun i => le_refl 0)
    one_sharp one_flat
  norm_num at h
  exact le_antisymm h (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ## 3. One-site genuinely noncommuting Hamiltonian `H = X + Z` -/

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

/-- The product `X * Z` of two norm-one involutions sandwiched to `X` has
operator norm exactly one. -/
theorem xz_mul_norm :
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

/-- Check 3a: the two interaction words genuinely do not commute, so no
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

/-- Check 3b: the local nested operator-norm bound consumed at `k = 1`, `K = 2`
for the genuinely noncommuting `H = X + Z` and the probe `X`. -/
example : ‖pauliProductHamiltonian xzWord xzJ *
      (pauliProductHamiltonian xzWord xzJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * pauliProductHamiltonian xzWord xzJ) -
    (pauliProductHamiltonian xzWord xzJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * pauliProductHamiltonian xzWord xzJ) *
      pauliProductHamiltonian xzWord xzJ‖ ≤ 4 * ((1 : ℕ) : ℝ) * 2 ^ 2 :=
  norm_nested_commutator_pauliProductHamiltonian_localPauliMatrix_le xzWord xzJ 2 xz_hK 1
    xz_hk (0, 0)

/-- The first-order word bound consumed on the same instance. -/
example :
    ‖pauliProductHamiltonian xzWord xzJ * pauliProduct (xzWord 0) -
      pauliProduct (xzWord 0) * pauliProductHamiltonian xzWord xzJ‖ ≤ 2 * (2 : ℝ) * 1 := by
  have hcard : ((pauliProductSupport (xzWord 0)).card : ℝ) = 1 := by
    simp [pauliProductSupport, xzWord_zero]
  have h := norm_commutator_pauliProductHamiltonian_pauliProduct_le xzWord xzJ 2 xz_hK
    (by norm_num) (xzWord 0)
  rwa [hcard] at h

/-- Check 3c: the full interaction-gradient theorem consumed for `H = X + Z`
at the identity state with *proved* `M = 1` sharp/flat hypotheses. -/
example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    (∑ p : Fin 1 × Fin 3,
      kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * pauliProductHamiltonian xzWord xzJ -
          pauliProductHamiltonian xzWord xzJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) * Y -
          Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * pauliProductHamiltonian xzWord xzJ -
            pauliProductHamiltonian xzWord xzJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p)) ^ 2) ≤
      (8 * ((1 : ℕ) : ℝ) ^ 2 * 2 ^ 2 * (1 ^ (1 - 1)) ^ 2) *
        ∑ p : Fin 1 × Fin 3, kmsNorm (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2 :=
  noncommutingPauliProduct_doubleCommutatorGradient_le xzWord xzJ Matrix.PosDef.one Y 2 1
    (by norm_num) (le_refl 1) 1 xz_hk xz_hK one_sharp one_flat

/-! ## 4. Saturation and negative control at `H = Z`, `P = X` -/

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

/-- The exact saturation identity: for `H = Z` and `P = X` the nested
commutator of the delivered statement is exactly `4 • X`. -/
theorem z_nested_eq :
    pauliProductHamiltonian zWord zJ *
        (pauliProductHamiltonian zWord zJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * pauliProductHamiltonian zWord zJ) -
      (pauliProductHamiltonian zWord zJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * pauliProductHamiltonian zWord zJ) *
        pauliProductHamiltonian zWord zJ
      = (4 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := by
  simp only [z_hamiltonian]
  have hz2 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 1 :=
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 2)
  have e1 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) = (2 : ℂ) •
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := by
    have hz1 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) *
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0))
        = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := by
      rw [← Matrix.mul_assoc, hz2, Matrix.one_mul]
    have hz3 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) *
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))
        = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)) := by
      rw [← Matrix.mul_assoc, xz_anticommute, ← neg_mul, Matrix.mul_assoc, hz2,
        Matrix.mul_one]
    rw [Matrix.mul_sub, hz1, hz3, sub_neg_eq_add]
    module
  have e2 : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) *
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = -((2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)) := by
    have hz4 : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)) := by
      rw [xz_anticommute, ← neg_mul, Matrix.mul_assoc, hz2, Matrix.mul_one]
    have hz5 : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := by
      rw [Matrix.mul_assoc, hz2, Matrix.mul_one]
    rw [Matrix.sub_mul, hz4, hz5]
    module
  rw [e1, e2, sub_neg_eq_add]
  module

/-- Check 4a: the nested commutator norm is exactly `4`, i.e. the delivered
`4 * k * K ^ 2` bound is *saturated* at `k = K = 1`. -/
theorem z_nested_norm :
    ‖pauliProductHamiltonian zWord zJ *
        (pauliProductHamiltonian zWord zJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * pauliProductHamiltonian zWord zJ) -
      (pauliProductHamiltonian zWord zJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * pauliProductHamiltonian zWord zJ) *
        pauliProductHamiltonian zWord zJ‖ = 4 := by
  rw [z_nested_eq, norm_smul]
  rw [opNorm_eq_one_of_hermitian_involution _ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0))
    (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 0))]
  norm_num

/-- Check 4b: the delivered bound consumed at the saturating instance. -/
example :
    ‖pauliProductHamiltonian zWord zJ *
        (pauliProductHamiltonian zWord zJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * pauliProductHamiltonian zWord zJ) -
      (pauliProductHamiltonian zWord zJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * pauliProductHamiltonian zWord zJ) *
        pauliProductHamiltonian zWord zJ‖ ≤ 4 * ((1 : ℕ) : ℝ) * 1 ^ 2 :=
  norm_nested_commutator_pauliProductHamiltonian_localPauliMatrix_le zWord zJ 1 z_hK 1
    z_hk (0, 0)

/-- Check 4c (negative control): the smaller bound `K ^ 2 = 1` is FALSE at
`k = K = 1`; the nested commutator norm is `4`, not `1`. -/
example : ¬ (‖pauliProductHamiltonian zWord zJ *
        (pauliProductHamiltonian zWord zJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * pauliProductHamiltonian zWord zJ) -
      (pauliProductHamiltonian zWord zJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * pauliProductHamiltonian zWord zJ) *
        pauliProductHamiltonian zWord zJ‖ ≤ (1 : ℝ) * 1 ^ 2) := by
  intro h
  rw [z_nested_norm] at h
  norm_num at h

/-- Check 4d (negative control, missing factor 2): even the "sharper"
`2 * k * K ^ 2` bound mentioned in the module docstring is FALSE at this
instance; only the delivered `4 * k * K ^ 2` statement is true here. -/
example : ¬ (‖pauliProductHamiltonian zWord zJ *
        (pauliProductHamiltonian zWord zJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * pauliProductHamiltonian zWord zJ) -
      (pauliProductHamiltonian zWord zJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * pauliProductHamiltonian zWord zJ) *
        pauliProductHamiltonian zWord zJ‖ ≤ 2 * (1 : ℝ) * 1 ^ 2) := by
  intro h
  rw [z_nested_norm] at h
  norm_num at h

/-- Check 4e: the first commutator `[P, H] = 2 • (X * Z)` has norm exactly
`2`, catching the same missing-factor-2 trap at first order. -/
theorem z_first_commutator_norm :
    ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * pauliProductHamiltonian zWord zJ -
      pauliProductHamiltonian zWord zJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)‖ = 2 := by
  have haff : pauliProductAffected ((0, 0) : Fin 1 × Fin 3) (zWord ()) := by
    simp [pauliProductAffected, pauliProductFlip, pauliLetterAnticommutes, zWord]
  have h := localPauliMatrix_commutator_pauliProduct_of_affected ((0, 0) : Fin 1 × Fin 3)
    (zWord ()) haff
  have hword : pauliProduct (zWord ()) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
    simp [pauliProduct, zWord]
  rw [hword] at h
  rw [z_hamiltonian, h, norm_smul, xz_mul_norm]
  norm_num

/-! ## 5. Word-level degeneracies and commutation separation -/

/-- Empty word: the empty product is the identity with empty support. -/
example : pauliProduct ([] : List (Fin 1 × Fin 3)) = 1 := by simp [pauliProduct]

example : (pauliProductSupport ([] : List (Fin 1 × Fin 3))).card = 0 := by
  simp [pauliProductSupport]

/-- Repeated word: the square word `[X, X]` is the identity; the three-letter
word `[X, X, Z]` collapses to `Z` and support is not double-counted. -/
example : pauliProduct [((0, 0) : Fin 1 × Fin 3), (0, 0)]
    = (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) := by
  show Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * 1) = 1
  rw [Matrix.mul_one]
  exact Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 0)

example : pauliProduct [((0, 0) : Fin 1 × Fin 3), (0, 0), (0, 2)]
    = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  show Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) *
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * 1)) = _
  rw [Matrix.mul_one, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Matrix.one_mul]

example : (pauliProductSupport [((0, 0) : Fin 1 × Fin 3), (0, 0), (0, 2)]).card = 1 := by
  simp [pauliProductSupport]

/-- Affectedness is parity-based on the *word list*, so a repeated `[Z, Z]`
word is unaffected while the single `[Z]` word is affected by `X`. -/
example : ¬ pauliProductAffected ((0, 0) : Fin 1 × Fin 3)
    [((0, 2) : Fin 1 × Fin 3), (0, 2)] := by
  simp [pauliProductAffected, pauliProductFlip, pauliLetterAnticommutes]

example : pauliProductAffected ((0, 0) : Fin 1 × Fin 3) [((0, 2) : Fin 1 × Fin 3)] := by
  simp [pauliProductAffected, pauliProductFlip, pauliLetterAnticommutes]

/-- Disjoint-support actual words commute as actual matrices (two sites). -/
example : Commute
    (pauliProduct ([((0, 0) : Fin 2 × Fin 3)] : List (Fin 2 × Fin 3)))
    (pauliProduct ([((1, 2) : Fin 2 × Fin 3)] : List (Fin 2 × Fin 3))) :=
  pauliProduct_commute_pauliProduct_of_disjoint_support _ _ (by
    simp [pauliProductSupport])

/-- Hermitian separation: single axes are Hermitian, but the mixed word
`X * Z` is anti-Hermitian, in particular not Hermitian. -/
example : Matrix.IsHermitian
    (pauliProduct [((0, 0) : Fin 1 × Fin 3)]) := by
  have h : pauliProduct [((0, 0) : Fin 1 × Fin 3)]
      = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := by
    simp [pauliProduct]
  rw [h]
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)

example : ¬ Matrix.IsHermitian
    (pauliProduct [((0, 0) : Fin 1 × Fin 3), (0, 2)]) := by
  intro h
  have hword : pauliProduct [((0, 0) : Fin 1 × Fin 3), (0, 2)]
      = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
    show Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * 1) = _
    rw [Matrix.mul_one]
  rw [hword] at h
  have hconj : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))ᴴ
      = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := by
    rw [Matrix.conjTranspose_mul, (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2)).eq,
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)).eq]
  have hself : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)
      = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) :=
    (hconj.symm.trans h.eq).symm.trans xz_anticommute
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

#print axioms noncommutingPauliProduct_doubleCommutatorGradient_le
#print axioms physicalGibbs_noncommutingDoubleCommutatorGradient_le
#print axioms noncommutingPauliProduct_gradientPairing_le
#print axioms norm_commutator_pauliProductHamiltonian_pauliProduct_le
#print axioms norm_nested_commutator_pauliProductHamiltonian_localPauliMatrix_le
#print axioms abs_sum_re_kmsInner_le_sqrt_bound_source
#print axioms localPauliMatrix_commutator_pauliProductHamiltonian
#print axioms z_nested_eq
#print axioms z_nested_norm
#print axioms z_first_commutator_norm

end QuantumAlgorithmResearchTests.GibbsNoncommutingLocalRegression
