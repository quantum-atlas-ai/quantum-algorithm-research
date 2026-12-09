import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingSharpModular
import QuantumAlgorithmResearch.GibbsParentHamiltonian.LocalPauliSource
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily


/-! Strict independent consumers for `NoncommutingSharpModular.lean`.

Audit scope of this regression:

* the exact real-binomial / rising-coefficient sum
  `norm_matrixExp_conj_pauliProduct_le_localRpow`, whose right-hand side is the
  actual matrix-exponential multiplier `(1 - 2 k K |z|)^(-(ell / k))` with the
  genuine support fraction `ell / k`, for an arbitrary *ordered, non-Hermitian*
  probe word `L` (only `H` is Hermitian) and the strict radius `2 k K |z| < 1`;
* the sharp and flat quarter-Gibbs specializations at `z = -β/4` and `z = β/4`
  with `M = (1 - |β| k K / 2)⁻¹`;
* the joint prefix/suffix cost `‖sharp ρ L‖ * ‖flat ρ R‖ ≤ M` under
  `ellL + ellR ≤ k` (no disjointness premise; the same-site overlap is honestly
  double-counted inside the support bounds) and the same-Gibbs sandwich;
* the single-site multiplier `M^(1/k)` (never faked as rational), its
  telescoping word cost, the incidence coefficient `8 k² K² M²` and the exact
  analytic bare rate `2 * √2 * k * K * M` in both time directions, with no
  external `M`/`hinc`/`hpair`/`hcmp` premise.

Numerical sanity values are computed from the definition:
`noncommutingPauliLocalModularConstant (1/4) 1 3 = 8/5` (note: `8/5`, since
`|β| k K / 2 = 3/8`; the audit input's suggested `8/7` is not what the
delivered definition gives) and `noncommutingPauliLocalModularConstant
(1/4) 2 1 = 4/3`. A genuinely noncommuting one-site `H = X + Z` model with no
pairwise-commutation premise is included. These bare-gradient estimates are not
a collective C2, filtered relative coercivity or full-parent comparison claim. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsSharpLocalModularRegression

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-! ## 1. Literal generic restatements (arbitrary family, word and probe) -/

/-- Check 1a: the exact rising-product coefficient bound, verbatim, for an
arbitrary ordered probe word `L` (which need not be Hermitian) and strict
radius `2 * k * K * ‖z‖ < 1`. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (ell : ℕ) (L : List (Fin n × Fin 3)) (hL : (pauliProductSupport L).card ≤ ell)
    (z : ℂ) (hz : 2 * (k : ℝ) * K * ‖z‖ < 1) :
    ‖NormedSpace.exp (z • pauliProductHamiltonian w J) * pauliProduct L *
        NormedSpace.exp ((-z) • pauliProductHamiltonian w J)‖ ≤
      1 / (1 - 2 * (k : ℝ) * K * ‖z‖) ^ ((ell : ℝ) / k) :=
  norm_matrixExp_conj_pauliProduct_le_localRpow w J hH K hK0 k hk1 hk hK ell L hL z hz

/-- Check 1b: sharp quarter-Gibbs multiplier `M ^ (ell / k)`, verbatim. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (ell : ℕ) (L : List (Fin n × Fin 3)) (hL : (pauliProductSupport L).card ≤ ell) :
    ‖sharp (hermGibbs (pauliProductHamiltonian w J) hH β) (pauliProduct L)‖ ≤
      noncommutingPauliLocalModularConstant β K k ^ ((ell : ℝ) / k) :=
  norm_sharp_pauliProduct_le_noncommuting_rpow w J hH β K hK0 k hk1 hk hK hsmall ell L hL

/-- Check 1c: flat quarter-Gibbs multiplier `M ^ (ell / k)`, verbatim. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (ell : ℕ) (L : List (Fin n × Fin 3)) (hL : (pauliProductSupport L).card ≤ ell) :
    ‖flat (hermGibbs (pauliProductHamiltonian w J) hH β) (pauliProduct L)‖ ≤
      noncommutingPauliLocalModularConstant β K k ^ ((ell : ℝ) / k) :=
  norm_flat_pauliProduct_le_noncommuting_rpow w J hH β K hK0 k hk1 hk hK hsmall ell L hL

/-- Check 1d: joint prefix/suffix norm cost with the honest support-sum premise
`ellL + ellR ≤ k`; no disjointness of `L` and `R` is assumed. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (ellL ellR : ℕ) (L R : List (Fin n × Fin 3))
    (hL : (pauliProductSupport L).card ≤ ellL)
    (hR : (pauliProductSupport R).card ≤ ellR) (hjoint : ellL + ellR ≤ k) :
    ‖sharp (hermGibbs (pauliProductHamiltonian w J) hH β) (pauliProduct L)‖ *
        ‖flat (hermGibbs (pauliProductHamiltonian w J) hH β) (pauliProduct R)‖ ≤
      noncommutingPauliLocalModularConstant β K k :=
  norm_sharp_mul_norm_flat_le_noncommuting_joint_support w J hH β K hK0 k hk1 hk hK
    hsmall ellL ellR L R hL hR hjoint

/-- Check 1e: same-Gibbs two-sided sandwich with a single joint `M` factor. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (ellL ellR : ℕ) (L R : List (Fin n × Fin 3))
    (hL : (pauliProductSupport L).card ≤ ellL)
    (hR : (pauliProductSupport R).card ≤ ellR) (hjoint : ellL + ellR ≤ k)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
        (pauliProduct L * Y * pauliProduct R) ≤
      noncommutingPauliLocalModularConstant β K k *
        kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β) Y :=
  kmsNorm_pauliProduct_sandwich_le_noncommuting_joint_support w J hH β K hK0 k hk1 hk hK
    hsmall ellL ellR L R hL hR hjoint Y

/-- Check 1f: the complete single-site incidence coefficient `8 k² K² M²`, with
`M` entirely derived (no external multiplier, `hinc`, `hpair` or `hcmp`). -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (8 * (k : ℝ) ^ 2 * K ^ 2 * noncommutingPauliLocalModularConstant β K k ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalPauliDoubleCommutatorGradient_le_of_sharp_local_strength w J hH β K hK0 k hk1
    hk hK hsmall Y

/-- Check 1g: forward complete gradient growth at the exponent
`2 * (2 * √2 * k * K * M) * |t|`. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y -
        physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
        ^ 2) ≤
      Real.exp ((2 * Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2)) * |t|) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalNoncommutingPauliGradientSq_growth_of_sharp_local_strength w J hH β K hK0 k hk1
    hk hK hsmall Y t

/-- Check 1h: the same rate in the reverse time direction. -/
example
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2) ≤
      Real.exp ((2 * Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        noncommutingPauliLocalModularConstant β K k ^ 2)) * |t|) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y -
            physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y *
              Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalNoncommutingPauliGradientSq_reverse_growth_of_sharp_local_strength w J hH β K hK0
    k hk1 hk hK hsmall Y t

/-! ## 2. Single-site multiplier structure (no fake rational `M^(1/k)`) -/

/-- Check 2a: the single-site constant is exactly the `k`-th root of `M`. -/
example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hsmall : |β| * (k : ℝ) * K < 2) :
    noncommutingPauliSingleSiteModularConstant β K k ^ k
      = noncommutingPauliLocalModularConstant β K k := by
  have hM : 0 ≤ noncommutingPauliLocalModularConstant β K k :=
    le_trans zero_le_one (one_le_noncommutingPauliLocalModularConstant β K hK0 k hsmall)
  have hk0 : ((k : ℝ)) ≠ 0 := by exact_mod_cast hk1.ne'
  unfold noncommutingPauliSingleSiteModularConstant
  rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hM, div_mul_cancel₀ _ hk0, Real.rpow_one]

/-- Check 2b: its normalized word telescoping cost is at most one joint `M`. -/
example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hsmall : |β| * (k : ℝ) * K < 2) :
    noncommutingPauliSingleSiteModularConstant β K k ^ (k - 1) ≤
      noncommutingPauliLocalModularConstant β K k :=
  noncommutingSingleSiteModular_wordCost_le β K hK0 k hk1 hsmall

example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K < 2) :
    1 ≤ noncommutingPauliSingleSiteModularConstant β K k :=
  one_le_noncommutingPauliSingleSiteModularConstant β K hK0 k hsmall

/-! ## 3. Exact constants and radius boundary (k = 3, K = 1, β = 1/4) -/

/-- Check 3a: from the definition, `M = 1 / (1 - |β| k K / 2) = 1 / (1 - 3/8)
= 8 / 5`. The value is `8 / 5` (the audit input's "8 / 7" is not what the
definition gives; `8 / 7` would require `|β| k K / 4` in the denominator). -/
example : noncommutingPauliLocalModularConstant (1 / 4) 1 3 = 8 / 5 := by
  unfold noncommutingPauliLocalModularConstant
  norm_num

/-- Check 3b: the underlying strict radius premise at the quarter-Gibbs time:
`2 * k * K * |β / 4| = 3 / 8 < 1`. -/
example : 2 * ((3 : ℝ)) * 1 * ‖((((-1 / 4 / 4 : ℝ)) : ℂ))‖ < 1 := by
  rw [show ‖((((-1 / 4 / 4 : ℝ)) : ℂ))‖ = 1 / 16 from by norm_num]
  norm_num

/-- Check 3c: the radius premise is genuinely strict: equality `|β| k K = 2`
never satisfies `hsmall`. -/
example (β K : ℝ) (k : ℕ) (h : |β| * (k : ℝ) * K = 2) :
    ¬ (|β| * (k : ℝ) * K < 2) := by
  intro hh
  rw [h] at hh
  exact lt_irrefl ((2 : ℝ)) hh

/-- Check 3d: the exact analytic bare rate identity at `k = 3`, `K = 1`,
`β = 1/4`: `√(8 k² K² M²) = 2 * √2 * k * K * M`. -/
example :
    Real.sqrt (8 * ((3 : ℝ)) ^ 2 * 1 ^ 2 *
        noncommutingPauliLocalModularConstant (1 / 4) 1 3 ^ 2) =
      2 * Real.sqrt 2 * 3 * 1 * noncommutingPauliLocalModularConstant (1 / 4) 1 3 :=
  noncommutingSharpGradientRate_eq (1 / 4) 1 (by norm_num) 3 (by norm_num)

/-- Check 3e: rational boundary cross-check of the rate: the squared rate at
`M = 8 / 5` is the rational number `4608 / 25`. -/
example : (2 * Real.sqrt 2 * ((3 : ℝ)) * 1 * (8 / 5)) ^ 2 = 4608 / 25 := by
  have h2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [mul_pow, h2]
  ring

/-! ## 4. Support-card helper -/

private theorem card_support_le_length (L : List (Fin n × Fin 3)) :
    (pauliProductSupport L).card ≤ L.length := by
  rw [pauliProductSupport]
  exact (List.toFinset_card_le _).trans_eq (by simp)

/-! ## 5. Joint support split `2 + 1` on a two-site word with `k = 3` -/

private def splitWord : Unit → List (Fin 2 × Fin 3) :=
  fun _ => [((0 : Fin 2), (0 : Fin 3)), ((0 : Fin 2), (0 : Fin 3)),
    ((1 : Fin 2), (2 : Fin 3))]

private def splitJ : Unit → ℝ := fun _ => 1

private theorem split_word_eq :
    splitWord () = [((0 : Fin 2), (0 : Fin 3)), ((0 : Fin 2), (0 : Fin 3)),
      ((1 : Fin 2), (2 : Fin 3))] := rfl

private theorem split_product :
    pauliProduct (splitWord ()) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 2) := by
  rw [split_word_eq]
  show Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 ((0 : Fin 2), (0 : Fin 3)) *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 ((0 : Fin 2), (0 : Fin 3)) *
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 ((1 : Fin 2), (2 : Fin 3)) * 1)) = _
  rw [Matrix.mul_one, ← Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Matrix.one_mul]

private theorem split_hamiltonian :
    pauliProductHamiltonian splitWord splitJ = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 2) := by
  simp [pauliProductHamiltonian, split_product, splitJ]

private theorem split_herm : (pauliProductHamiltonian splitWord splitJ).IsHermitian := by
  rw [split_hamiltonian]
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 2 (1, 2)

private theorem split_hk : ∀ j : Unit, (pauliProductSupport (splitWord j)).card ≤ 3 := by
  intro j
  have hlen : (splitWord j).length = 3 := by simp [splitWord]
  exact (card_support_le_length _).trans_eq hlen

private theorem split_hK : ∀ i : Fin 2, pauliProductLocalStrength splitWord splitJ i ≤ 1 := by
  intro i
  have h1 : pauliProductLocalStrength splitWord splitJ i ≤ ∑ j : Unit, |splitJ j| := by
    unfold pauliProductLocalStrength pauliProductIncidentTerms
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => abs_nonneg _)
  simp [splitJ] at h1
  exact h1

/-- Check 5a: the joint cost with left support `2` and right support `1`
summing to `k = 3`; the words overlap on site `0`, and no disjointness premise
is available or needed. -/
example :
    ‖sharp (hermGibbs (pauliProductHamiltonian splitWord splitJ) split_herm (1 / 4))
        (pauliProduct [((0 : Fin 2), (0 : Fin 3)), ((1 : Fin 2), (2 : Fin 3))])‖ *
      ‖flat (hermGibbs (pauliProductHamiltonian splitWord splitJ) split_herm (1 / 4))
        (pauliProduct [((0 : Fin 2), (1 : Fin 3))])‖ ≤
      noncommutingPauliLocalModularConstant (1 / 4) 1 3 :=
  norm_sharp_mul_norm_flat_le_noncommuting_joint_support splitWord splitJ split_herm
    (1 / 4) 1 (by norm_num) 3 (by norm_num) split_hk split_hK (by norm_num) 2 1
    [((0 : Fin 2), (0 : Fin 3)), ((1 : Fin 2), (2 : Fin 3))]
    [((0 : Fin 2), (1 : Fin 3))]
    ((card_support_le_length _).trans_eq (by simp))
    ((card_support_le_length _).trans_eq (by simp))
    (by norm_num)

/-- Check 5b: numerically the joint factor is `8 / 5`. -/
example :
    ‖sharp (hermGibbs (pauliProductHamiltonian splitWord splitJ) split_herm (1 / 4))
        (pauliProduct [((0 : Fin 2), (0 : Fin 3)), ((1 : Fin 2), (2 : Fin 3))])‖ *
      ‖flat (hermGibbs (pauliProductHamiltonian splitWord splitJ) split_herm (1 / 4))
        (pauliProduct [((0 : Fin 2), (1 : Fin 3))])‖ ≤ 8 / 5 := by
  have h := norm_sharp_mul_norm_flat_le_noncommuting_joint_support splitWord splitJ
    split_herm (1 / 4) 1 (by norm_num) 3 (by norm_num) split_hk split_hK (by norm_num)
    2 1 [((0 : Fin 2), (0 : Fin 3)), ((1 : Fin 2), (2 : Fin 3))]
    [((0 : Fin 2), (1 : Fin 3))]
    ((card_support_le_length _).trans_eq (by simp))
    ((card_support_le_length _).trans_eq (by simp))
    (by norm_num)
  rwa [show noncommutingPauliLocalModularConstant (1 / 4) 1 3 = 8 / 5 by
    unfold noncommutingPauliLocalModularConstant; norm_num] at h

/-- Check 5c: the same-Gibbs sandwich on the split instance costs one `8 / 5`. -/
example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    kmsNorm (hermGibbs (pauliProductHamiltonian splitWord splitJ) split_herm (1 / 4))
        (pauliProduct [((0 : Fin 2), (0 : Fin 3)), ((1 : Fin 2), (2 : Fin 3))] * Y *
          pauliProduct [((0 : Fin 2), (1 : Fin 3))]) ≤
      (8 / 5) *
        kmsNorm (hermGibbs (pauliProductHamiltonian splitWord splitJ) split_herm (1 / 4)) Y := by
  have h := kmsNorm_pauliProduct_sandwich_le_noncommuting_joint_support splitWord splitJ
    split_herm (1 / 4) 1 (by norm_num) 3 (by norm_num) split_hk split_hK (by norm_num)
    2 1 [((0 : Fin 2), (0 : Fin 3)), ((1 : Fin 2), (2 : Fin 3))]
    [((0 : Fin 2), (1 : Fin 3))]
    ((card_support_le_length _).trans_eq (by simp))
    ((card_support_le_length _).trans_eq (by simp))
    (by norm_num) Y
  rwa [show noncommutingPauliLocalModularConstant (1 / 4) 1 3 = 8 / 5 by
    unfold noncommutingPauliLocalModularConstant; norm_num] at h

/-! ## 6. Genuinely noncommuting one-site model `H = X + Z` (k = 1, K = 2,
β = 1/4), with no pairwise-commutation premise -/

private def xzWord : Fin 2 → List (Fin 1 × Fin 3) :=
  fun j => if j = 0 then [((0 : Fin 1), (0 : Fin 3))] else [((0 : Fin 1), (2 : Fin 3))]

private def xzJ : Fin 2 → ℝ := fun _ => 1

private theorem xz_word_zero : xzWord 0 = [((0 : Fin 1), (0 : Fin 3))] := by simp [xzWord]

private theorem xz_word_one : xzWord 1 = [((0 : Fin 1), (2 : Fin 3))] := by simp [xzWord]

private theorem xz_product_zero :
    pauliProduct (xzWord 0) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := by
  rw [xz_word_zero]
  show Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 ((0 : Fin 1), (0 : Fin 3)) * 1 = _
  rw [Matrix.mul_one]

private theorem xz_product_one :
    pauliProduct (xzWord 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  rw [xz_word_one]
  show Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 ((0 : Fin 1), (2 : Fin 3)) * 1 = _
  rw [Matrix.mul_one]

private theorem xz_hamiltonian :
    pauliProductHamiltonian xzWord xzJ =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  simp [pauliProductHamiltonian, xz_product_zero, xz_product_one, xzJ]

private theorem xz_herm : (pauliProductHamiltonian xzWord xzJ).IsHermitian := by
  rw [xz_hamiltonian]
  exact (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)).add (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2))

private theorem xz_hk : ∀ j : Fin 2, (pauliProductSupport (xzWord j)).card ≤ 1 := by
  intro j
  unfold xzWord
  split
  · exact (card_support_le_length _).trans_eq (by simp)
  · exact (card_support_le_length _).trans_eq (by simp)

private theorem xz_hK : ∀ i : Fin 1, pauliProductLocalStrength xzWord xzJ i ≤ 2 := by
  intro i
  have h1 : pauliProductLocalStrength xzWord xzJ i ≤ ∑ j : Fin 2, |xzJ j| := by
    unfold pauliProductLocalStrength pauliProductIncidentTerms
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => abs_nonneg _)
  rw [Fin.sum_univ_two] at h1
  norm_num [xzJ] at h1
  exact h1

private theorem xz_M : noncommutingPauliLocalModularConstant (1 / 4) 2 1 = 4 / 3 := by
  unfold noncommutingPauliLocalModularConstant
  norm_num

/-- Check 6a: the two words of the model genuinely do not commute, so no
`hpair`-style premise can hold here. -/
example : ¬ (pauliProduct (xzWord 0) * pauliProduct (xzWord 1) =
    pauliProduct (xzWord 1) * pauliProduct (xzWord 0)) := by
  intro h
  rw [xz_product_zero, xz_product_one] at h
  have hanti : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)
      = -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) :=
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X 1 0
  rw [hanti] at h
  have h0 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 0 := by
    have h2 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) +
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 0 := by
      nth_rewrite 2 [h]
      rw [add_neg_cancel]
    have hsmul : (2 : ℂ) •
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) = 0 := by
      rw [two_smul]
      exact h2
    exact (smul_eq_zero.mp hsmul).resolve_left two_ne_zero
  have hX : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) = 0 := by
    calc Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)
        = (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) *
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
          rw [Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  have hself := Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 0)
  rw [hX, Matrix.zero_mul] at hself
  exact absurd hself (by simp)

/-- Check 6b: sharp and flat single-letter word bounds on the genuinely
noncommuting model; the exponent `ell / k = 1` collapses to `M = 4 / 3`. -/
example :
    ‖sharp (hermGibbs (pauliProductHamiltonian xzWord xzJ) xz_herm (1 / 4))
        (pauliProduct [((0 : Fin 1), (0 : Fin 3))])‖ ≤ 4 / 3 ∧
    ‖flat (hermGibbs (pauliProductHamiltonian xzWord xzJ) xz_herm (1 / 4))
        (pauliProduct [((0 : Fin 1), (0 : Fin 3))])‖ ≤ 4 / 3 := by
  constructor
  · have h := norm_sharp_pauliProduct_le_noncommuting_rpow xzWord xzJ xz_herm (1 / 4) 2
      (by norm_num) 1 (by norm_num) xz_hk xz_hK (by norm_num) 1
      [((0 : Fin 1), (0 : Fin 3))]
      ((card_support_le_length _).trans_eq (by simp))
    rwa [xz_M, show ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
  · have h := norm_flat_pauliProduct_le_noncommuting_rpow xzWord xzJ xz_herm (1 / 4) 2
      (by norm_num) 1 (by norm_num) xz_hk xz_hK (by norm_num) 1
      [((0 : Fin 1), (0 : Fin 3))]
      ((card_support_le_length _).trans_eq (by simp))
    rwa [xz_M, show ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h

/-- Check 6c: empty probe: `ell = 0` gives exponent exactly `0`, so the bound
is `M ^ 0 = 1`; the empty product is the identity. -/
example :
    ‖sharp (hermGibbs (pauliProductHamiltonian xzWord xzJ) xz_herm (1 / 4))
        (pauliProduct ([] : List (Fin 1 × Fin 3)))‖ ≤ 1 := by
  have h := norm_sharp_pauliProduct_le_noncommuting_rpow xzWord xzJ xz_herm (1 / 4) 2
    (by norm_num) 1 (by norm_num) xz_hk xz_hK (by norm_num) 0
    ([] : List (Fin 1 × Fin 3))
    ((card_support_le_length _).trans_eq (by simp))
  rwa [show ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero] at h

/-- Check 6d: the incidence coefficient on the model is numerically
`8 * 1 * 4 * (4 / 3) ^ 2 = 512 / 9`. -/
example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    (∑ p : Fin 1 × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian xzWord xzJ) xz_herm
        (1 / 4))
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * pauliProductHamiltonian xzWord xzJ -
          pauliProductHamiltonian xzWord xzJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) * Y -
        Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * pauliProductHamiltonian xzWord xzJ -
          pauliProductHamiltonian xzWord xzJ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p)) ^ 2) ≤
      (512 / 9) *
        ∑ p : Fin 1 × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian xzWord xzJ)
          xz_herm (1 / 4))
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2 := by
  have h := physicalPauliDoubleCommutatorGradient_le_of_sharp_local_strength xzWord xzJ
    xz_herm (1 / 4) 2 (by norm_num) 1 (by norm_num) xz_hk xz_hK (by norm_num) Y
  rw [xz_M] at h
  have hcoef : (8 * ((1 : ℕ) : ℝ) ^ 2 * 2 ^ 2 * (4 / 3) ^ 2) = 512 / 9 := by norm_num
  rwa [hcoef] at h

/-- Check 6e: forward gradient growth on the model, with the derived exponent
`2 * (2 * √2 * 1 * 2 * (4 / 3)) * |t| = (32 * √2 / 3) * |t|`. -/
example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) (t : ℝ) :
    (∑ p : Fin 1 × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian xzWord xzJ) xz_herm
        (1 / 4))
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * physicalRealTimeEvolution (pauliProductHamiltonian xzWord xzJ)
          xz_herm t Y -
        physicalRealTimeEvolution (pauliProductHamiltonian xzWord xzJ) xz_herm t Y *
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2) ≤
      Real.exp ((32 * Real.sqrt 2 / 3) * |t|) *
        ∑ p : Fin 1 × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian xzWord xzJ)
          xz_herm (1 / 4))
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p) ^ 2 := by
  have h := physicalNoncommutingPauliGradientSq_growth_of_sharp_local_strength xzWord xzJ
    xz_herm (1 / 4) 2 (by norm_num) 1 (by norm_num) xz_hk xz_hK (by norm_num) Y t
  rw [xz_M] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))
  have hnum : 8 * ((1 : ℕ) : ℝ) ^ 2 * 2 ^ 2 * (4 / 3) ^ 2 = 512 / 9 := by norm_num
  have h2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (512 : ℝ) / 9 = (16 * Real.sqrt 2 / 3) ^ 2 := by
    rw [div_pow, mul_pow, h2]; ring
  have hp : (0 : ℝ) ≤ 16 * Real.sqrt 2 / 3 := by positivity
  rw [hnum, hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg hp]
  exact le_of_eq (by ring)

/-! ## 7. Axiom audit -/

#print axioms norm_matrixExp_conj_pauliProduct_le_localRpow
#print axioms norm_sharp_pauliProduct_le_noncommuting_rpow
#print axioms norm_flat_pauliProduct_le_noncommuting_rpow
#print axioms norm_sharp_mul_norm_flat_le_noncommuting_joint_support
#print axioms kmsNorm_pauliProduct_sandwich_le_noncommuting_joint_support
#print axioms noncommutingPauliSingleSiteModularConstant
#print axioms one_le_noncommutingPauliSingleSiteModularConstant
#print axioms noncommutingSingleSiteModular_wordCost_le
#print axioms norm_sharp_localPauli_le_noncommuting_singleSiteRpow
#print axioms physicalPauliDoubleCommutatorGradient_le_of_sharp_local_strength
#print axioms physicalNoncommutingPauliGradientSq_growth_of_sharp_local_strength
#print axioms physicalNoncommutingPauliGradientSq_reverse_growth_of_sharp_local_strength
#print axioms noncommutingSharpGradientRate_eq
#print axioms xz_herm
#print axioms split_herm

end QuantumAlgorithmResearchTests.GibbsSharpLocalModularRegression
