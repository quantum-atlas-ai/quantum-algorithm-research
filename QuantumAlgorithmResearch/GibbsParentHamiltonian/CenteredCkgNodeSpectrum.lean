import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCkgNodeBounds
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodeUpperComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Centered, time-origin-invariant actual spectrum bounds of finite CKG node rules

Every finite positive probability node rule in the original noncommuting
local model has actual minimum positive spectrum `δ_nodes` bounded at an
arbitrary real time center `c` by

`δ_plain ≤ δ_nodes ≤ R² * (∑ i, w i * exp (2 * κ * |t i - c|)) * δ_plain`,

with `R = (1 + η) / (1 - η)`, `η = etaCentered β κ` and
`κ = noncommutingPauliSharpRate β K k`, on the original model inputs
`|β| * k * K < 2` and `η < 1`. No comparison, matrix bound, form-gap or
eigenvalue premise is supplied; `hrad` and `heta` are the original model
conditions and every other constant is derived from them.

The statement holds for every real center `c`, so no absolute time origin is
used anywhere: the exact node gap translation with shift `-c` recenters the
rule to `t i - c`, and the genuine model node comparison is applied there.
The lower bound `δ_plain ≤ δ_nodes` is the already proved comparison of
actual attained minimum positive eigenvalues for probability rules; it is
not a Loewner lower bound, and no operator inequality `E_nodes ≥ E0` is
asserted here. Nothing here claims that a rule with distinct nodes has the
plain gap; only common-time rules have exact equality, and that exact
statement is proved in `PositiveTimeCkgNodeUpperComparison`.

Windowed enclosure: if `|t i - c| ≤ T` at every positive-weight node and
`0 ≤ T`, then `δ_nodes ≤ R² * exp (2 * κ * T) * δ_plain` for probability
rules, and `δ_nodes ≤ R² * exp (2 * κ * T) * m * δ_plain` for a general
nonnegative nonzero rule of total mass `m = ∑ i, w i`. Zero-weight nodes may
sit at arbitrary times; their times never enter the window hypothesis. All
upper bounds are actual spectrum statements about
`physicalLocalPauliCkgNodePositiveGap`, the attained minimum positive
eigenvalue of the original complete node parent, justified through the
proved energy comparison and its spectral transfer.

On the original explicit input `|β| * k * K ≤ 1/8` the derived ratio bound
is `R² ≤ (19 / 17)²`, and the centered bounds hold with `(19 / 17)²` in
place of `R²`.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-! ### The centered windowed exponential sum -/

section WindowSum

variable {ξ : Type*} [Fintype ξ]

/-- A weighted exponential sum centered at `c` is enclosed by the window
radius `T` at every positive-weight node. Zero-weight nodes may sit at
arbitrary times, since their summands vanish identically. -/
theorem sum_weighted_exp_window_le {κ : ℝ} (hκ : 0 ≤ κ)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (c T : ℝ) (hT : 0 ≤ T) (hwin : ∀ i, 0 < weights i → |times i - c| ≤ T) :
    (∑ i, weights i * Real.exp (2 * κ * |times i - c|)) ≤
      Real.exp (2 * κ * T) * ∑ i, weights i := by
  have hterm (i : ξ) : weights i * Real.exp (2 * κ * |times i - c|) ≤
      weights i * Real.exp (2 * κ * T) := by
    by_cases hwi : weights i ≤ 0
    · have hz : weights i = 0 := le_antisymm hwi (hw i)
      rw [hz, zero_mul, zero_mul]
    · have h2κ : 0 ≤ 2 * κ := mul_nonneg (by norm_num) hκ
      have hmon : 2 * κ * |times i - c| ≤ 2 * κ * T := by
        have h := mul_le_mul (hwin i (lt_of_not_ge hwi)) (le_refl (2 * κ)) h2κ hT
        simpa only [mul_comm] using h
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmon) (hw i)
  have h : (∑ i, weights i * Real.exp (2 * κ * |times i - c|)) ≤
      ∑ i, weights i * Real.exp (2 * κ * T) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hre : (∑ i, weights i * Real.exp (2 * κ * T)) =
      Real.exp (2 * κ * T) * ∑ i, weights i := by
    rw [← Finset.sum_mul]
    ring
  exact h.trans (le_of_eq hre)

end WindowSum

/-! ### Centered actual node spectrum bounds of the original model -/

section CenteredNodeSpectrum

variable {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]

/-- Centered upper comparison of the actual finite-node gap at an arbitrary
time origin `c`, in the original noncommuting local model on `x < 2` and
centered error below one. No probability normalization is required: the
coefficient is exactly the mass-scaled centered weighted exponential sum,
so a nonunit total mass `m = ∑ i, w i` scales the bound linearly. The proof
recenters the rule by the exact gap translation with shift `-c` and applies
the genuine model node theorem at the centered times; no comparison, matrix
bound, form-gap or eigenvalue premise is supplied. -/
theorem physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_at_center
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i)
    (c : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β weights times ≤
      ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
        ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i - c|)) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hnum : 0 < 1 + etaCentered β (noncommutingPauliSharpRate β K k) := by
    linarith [etaCentered_nonneg β (noncommutingPauliSharpRate β K k)]
  have hden : 0 < 1 - etaCentered β (noncommutingPauliSharpRate β K k) := by linarith
  have hR : 0 < ((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
      (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 :=
    pow_pos (div_pos hnum hden) 2
  have hSpos : 0 < ∑ i, weights i *
      Real.exp (2 * noncommutingPauliSharpRate β K k * |times i - c|) := by
    obtain ⟨i, hi⟩ := hpos
    have hle := Finset.single_le_sum
      (fun j _ => mul_nonneg (hw j)
        (le_of_lt (Real.exp_pos (2 * noncommutingPauliSharpRate β K k * |times j - c|))))
      (Finset.mem_univ i)
    exact lt_of_lt_of_le
      (mul_pos hi (Real.exp_pos (2 * noncommutingPauliSharpRate β K k * |times i - c|))) hle
  have hcoefE : (∑ i, weights i *
        ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
            Real.exp (2 * noncommutingPauliSharpRate β K k * |times i - c|)))) =
      (((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
        ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i - c|) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcmp : ∀ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          weights (fun i => times i - c) X ≤
        ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
          ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i - c|)) *
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    intro X
    have hE := physicalCkgNodeEnergy_le_noncommuting_centered
      hn w J hH β K hK0 k hk1 hk hK hrad heta weights (fun i => times i - c) hw X
    rw [hcoefE] at hE
    exact hE
  have hshift : physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β weights
        (fun i => times i - c) =
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β weights times := by
    have h := physicalLocalPauliCkgNodePositiveGap_translate_times hn (pauliProductHamiltonian w J)
      hH hβ weights (fun i => times i - c) hw hpos c
    simp only [sub_add_cancel] at h
    exact h.symm
  have hbase := physicalLocalPauliCkgNodePositiveGap_le_of_energy_comparison
    hn (pauliProductHamiltonian w J) hH hβ weights (fun i => times i - c) hw hpos
    ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
      (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
      ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i - c|))
    (mul_pos hR hSpos) hcmp
  rw [← hshift]
  exact hbase

/-- Both actual spectrum directions for a probability node rule at an
arbitrary real center `c`: the attained minimum positive node spectrum
dominates the original attained plain positive gap and is dominated by
`R² * (∑ i, w i * exp (2 * κ * |t i - c|))` times it. The lower bound is a
comparison of actual minimum positive eigenvalues, not a Loewner lower
bound; distinct-node gaps are never asserted to equal the plain gap. -/
theorem physicalLocalPauliCkgNodePositiveGap_two_sided_noncommuting_centered_at_center
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c : ℝ) :
    physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β weights times ∧
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β weights times ≤
        ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
          ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i - c|)) *
          physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  refine ⟨physicalLocalPauliCkgNodePositiveGap_ge_plain hn (pauliProductHamiltonian w J) hH hβ
      weights times hw (positive_weight_of_mass_one weights hmass) hmass, ?_⟩
  exact physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_at_center
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta weights times hw
    (positive_weight_of_mass_one weights hmass) c

/-- Windowed enclosure of the actual node gap for a probability rule: if
every positive-weight node lies within `|t i - c| ≤ T` and `0 ≤ T`, the
centered weighted sum is at most `exp (2 * κ * T)`. Zero-weight nodes may sit
at arbitrary times and are excluded from the window hypothesis. -/
theorem physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_window
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c T : ℝ) (hT : 0 ≤ T) (hwin : ∀ i, 0 < weights i → |times i - c| ≤ T) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β weights times ≤
      ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
        Real.exp (2 * noncommutingPauliSharpRate β K k * T)) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hbase := physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_at_center
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta weights times hw
    (positive_weight_of_mass_one weights hmass) c
  have hS := sum_weighted_exp_window_le (noncommutingPauliSharpRate_nonneg β K k)
    weights times hw c T hT hwin
  rw [hmass, mul_one] at hS
  have hcoef : ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
        ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i - c|)) ≤
      (((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
        Real.exp (2 * noncommutingPauliSharpRate β K k * T) :=
    mul_le_mul_of_nonneg_left hS (sq_nonneg _)
  have hplain : 0 ≤ physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
    (physicalLocalPauliCkgPlainPositiveGap_pos hn (pauliProductHamiltonian w J) hH hβ).le
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoef hplain)

/-- Windowed enclosure with explicit total-mass scaling on the actual node
spectrum: for a general nonnegative nonzero rule of total mass
`m = ∑ i, w i`, the same window hypothesis gives
`δ_nodes ≤ R² * exp (2 * κ * T) * m * δ_plain`. No probability normalization
is assumed; the mass factor is the actual linear scaling of the node
energy. -/
theorem physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_window_mass
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i)
    (m : ℝ) (hmass : ∑ i, weights i = m)
    (c T : ℝ) (hT : 0 ≤ T) (hwin : ∀ i, 0 < weights i → |times i - c| ≤ T) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β weights times ≤
      ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
        Real.exp (2 * noncommutingPauliSharpRate β K k * T) * m) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hbase := physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_at_center
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta weights times hw hpos c
  have hS := sum_weighted_exp_window_le (noncommutingPauliSharpRate_nonneg β K k)
    weights times hw c T hT hwin
  rw [hmass] at hS
  have hcoef : ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
        ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i - c|)) ≤
      (((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
        (Real.exp (2 * noncommutingPauliSharpRate β K k * T) * m) :=
    mul_le_mul_of_nonneg_left hS (sq_nonneg _)
  have hcoef' : (((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
        (Real.exp (2 * noncommutingPauliSharpRate β K k * T) * m) =
      (((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2) *
        Real.exp (2 * noncommutingPauliSharpRate β K k * T) * m := by
    ring
  rw [hcoef'] at hcoef
  have hplain : 0 ≤ physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
    (physicalLocalPauliCkgPlainPositiveGap_pos hn (pauliProductHamiltonian w J) hH hβ).le
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoef hplain)

/-- Explicit centered node gap comparison on the original input
`|β| * k * K ≤ 1/8`, with coefficient `(19 / 17)²` in place of `R²`, at an
arbitrary real center `c`. The ratio bound `R² ≤ (19 / 17)²` is the already
derived original-model endpoint; the centered shift is exact gap translation
with shift `-c`. -/
theorem physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_at_center_oneEighth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ))
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β weights times ≤
      (((19 / 17 : ℝ) ^ 2) *
        ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i - c|)) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hbase := physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_oneEighth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall weights (fun i => times i - c) hw hmass
  have hshift : physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β weights
        (fun i => times i - c) =
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β weights times := by
    have h := physicalLocalPauliCkgNodePositiveGap_translate_times hn (pauliProductHamiltonian w J)
      hH hβ weights (fun i => times i - c) hw
      (positive_weight_of_mass_one weights hmass) c
    simp only [sub_add_cancel] at h
    exact h.symm
  rw [← hshift]
  exact hbase

/-- Explicit windowed enclosure on `|β| * k * K ≤ 1/8`: if every
positive-weight node satisfies `|t i - c| ≤ T` and `0 ≤ T`, the actual node
gap is at most `(19 / 17)² * exp (2 * κ * T)` times the actual plain positive
gap. Zero-weight nodes may sit at arbitrary times. -/
theorem physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_window_oneEighth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ))
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c T : ℝ) (hT : 0 ≤ T) (hwin : ∀ i, 0 < weights i → |times i - c| ≤ T) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β weights times ≤
      (((19 / 17 : ℝ) ^ 2) * Real.exp (2 * noncommutingPauliSharpRate β K k * T)) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hbase := physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_at_center_oneEighth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall weights times hw hmass c
  have hS := sum_weighted_exp_window_le (noncommutingPauliSharpRate_nonneg β K k)
    weights times hw c T hT hwin
  rw [hmass, mul_one] at hS
  have hcoef : (((19 / 17 : ℝ) ^ 2) *
        ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i - c|)) ≤
      ((19 / 17 : ℝ) ^ 2) * Real.exp (2 * noncommutingPauliSharpRate β K k * T) :=
    mul_le_mul_of_nonneg_left hS (sq_nonneg _)
  have hplain : 0 ≤ physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
    (physicalLocalPauliCkgPlainPositiveGap_pos hn (pauliProductHamiltonian w J) hH hβ).le
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoef hplain)

end CenteredNodeSpectrum

end QuantumAlgorithmResearch.GibbsParentHamiltonian
