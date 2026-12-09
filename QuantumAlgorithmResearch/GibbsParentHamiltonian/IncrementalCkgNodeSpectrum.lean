import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingFilteredTimeIncrement
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCkgNodeBounds
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenWindowScalars
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# True-increment finite-node energy and spectrum bounds of CKG node rules

The original complete filtered proposal family has a genuine vanishing
small-time increment
`|E_DLL,t (X) - E_DLL,0 (X)| <= d * (2 + d) * E_DLL,0 (X)` with
`d = B * (exp (κ * |t|) - 1)` and
`B = noncommutingFilteredTimeIncrementFactor β K k`, proved in
`NoncommutingFilteredTimeIncrement`. This module transports that full-family
absolute increment through the exact positive Gaussian bridge of
`NoncommutingCkgNodeBounds` to the complete CKG time energy of the same
original proposals, and sums the actual finite positive node weights of every
finite node rule. Since `1 + d * (2 + d) = (1 + d) ^ 2` exactly, the resulting
node coefficient is the true-increment coefficient

`∑ i, w i * (1 + B * (exp (κ * |t i|) - 1)) ^ 2`,

whose every summand is exactly `1` at `t i = 0`: no artificial factor `R > 1`
survives at zero time, in contrast to the coarse
`R² * ∑ i, w i * exp (2 * κ * |t i|)` coefficient of `CenteredCkgNodeSpectrum`.

Every actual operator and gap is the existing object of
`PositiveTimeCkgNodeSpectrum`: `physicalLocalPauliCkgNodePositiveGap` is the
attained minimum positive eigenvalue of the original complete node parent, and
`physicalLocalPauliCkgPlainPositiveGap` is the original attained plain positive
gap. No comparison, matrix bound, form-gap or eigenvalue premise is supplied;
the general model statements consume only the original inputs
`|β| * k * K < 2` and `η = etaCentered β κ < 1`. Nothing here asserts a Loewner
lower bound `H_nodes >= H0`, and no equality with the plain gap is claimed for
a rule with distinct positive-weight times.

Arbitrary time origin: the exact gap translation of
`PositiveTimeCkgNodeUpperComparison` recenters any rule, so the improved
spectrum bound depends on the actual gaps `|t i - c|` to an arbitrary real
center `c`. For a normalized positive rule this gives the two-sided actual
spectrum statement

`δ_plain <= δ_nodes <= (∑ i, w i * (1 + B * (exp (κ * |t i - c|) - 1)) ^ 2) * δ_plain`.

Windowed enclosure: if `|t i - c| <= T` at every positive-weight node and
`0 <= T`, then `δ_nodes <= (1 + B * (exp (κ * T) - 1)) ^ 2 * δ_plain` for a
probability rule, and `δ_nodes <= (1 + B * (exp (κ * T) - 1)) ^ 2 * m * δ_plain`
for a general nonnegative nonzero rule of total mass `m = ∑ i, w i`.
Zero-weight nodes may sit at arbitrary times and never enter the window
hypothesis. The window coefficient is exactly `1` at `T = 0` and tends to `1`
as `T -> 0`; at zero radius a probability rule with common positive-weight
time has exactly the plain gap, which is only the already known common-time
equality, never a distinct-time statement.

Optional explicit wrapper: on the recovered scalar budget
`|β| * k * K <= 1 / 5`, the model conditions `|β| * k * K < 2` and `η < 1`
are derived from `etaCentered_le_oneFifth_budget` and
`noncommutingPauliSharpRate_scaled_le_twenty_two_thirty_fifths`, and the
increment factor itself is capped by
`B <= 42875 / 17384` through `noncommutingEvenGaussianRatio_le_oneFifth_budget`;
no new analytic work is performed here.

Main results:

* `ckgSourcePlainForm_time_abs_sub_le_of_dllGaussian_abs_sub`: the absolute
  complete-proposal DLL comparison transfers through the exact positive
  Gaussian frame at the same fixed time.
* `physicalCkgTimePlainEnergy_abs_sub_le_timeIncrement`: the transported
  full-family CKG absolute increment with the genuine factor `d * (2 + d)`.
* `physicalCkgTimePlainEnergy_le_timeIncrement_sq`: the one-sided CKG time
  bound `E_t <= (1 + d) ^ 2 * E_0`, exactly `1` at `t = 0`.
* `physicalCkgNodeEnergy_le_timeIncrement`: the actual finite-weight sum with
  coefficient `∑ i, w i * (1 + B * (exp (κ * |t i|) - 1)) ^ 2`.
* `physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_at_center` and
  `physicalLocalPauliCkgNodePositiveGap_two_sided_timeIncrement_at_center`:
  the centered actual spectrum statements at an arbitrary real center `c`.
* `physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_window` (and its
  mass version): the positive-support window enclosure.
* `timeIncrementRatio_sq_zero`, `timeIncrementRatio_sq_tendsto_one` and
  `physicalLocalPauliCkgNodePositiveGap_eq_plain_timeIncrement_zero_radius`:
  the zero-radius boundary of the improved coefficient.
* `noncommutingFilteredTimeIncrementFactor_le_oneFifth_budget` and the
  `_oneFifth` wrappers: the optional explicit `|β| * k * K <= 1 / 5` endpoint.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-! ### The exact elementary identity and the vanishing small-time ratio -/

section IncrementRatio

/-- The elementary identity converting the absolute-increment loss
`d * (2 + d)` into the exact square `(1 + d) ^ 2`. This is why the transported
node coefficient is exactly one at zero time: no artificial factor larger than
one survives when the true increment vanishes. -/
theorem one_add_increment_sq (d : ℝ) : 1 + d * (2 + d) = (1 + d) ^ 2 := by
  ring

/-- The true-increment small-time ratio is at least one: the factor
`B = noncommutingFilteredTimeIncrementFactor` is nonnegative on the coercivity
window `η < 1` and `exp (κ * |t|) - 1` is nonnegative. -/
theorem one_le_timeIncrementRatio (β K : ℝ) (k : ℕ)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1) (t : ℝ) :
    1 ≤ 1 + noncommutingFilteredTimeIncrementFactor β K k *
      (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) := by
  have hB : 0 ≤ noncommutingFilteredTimeIncrementFactor β K k :=
    noncommutingFilteredTimeIncrementFactor_nonneg β K k heta
  have hκ : 0 ≤ noncommutingPauliSharpRate β K k :=
    noncommutingPauliSharpRate_nonneg β K k
  have he : 0 ≤ Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hκ (abs_nonneg t)))
  have hmul : 0 ≤ noncommutingFilteredTimeIncrementFactor β K k *
      (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) :=
    mul_nonneg hB he
  linarith

/-- At `T = 0` the improved window coefficient is exactly one. -/
theorem timeIncrementRatio_sq_zero (β K : ℝ) (k : ℕ) :
    (1 + noncommutingFilteredTimeIncrementFactor β K k *
      (Real.exp (noncommutingPauliSharpRate β K k * (0 : ℝ)) - 1)) ^ 2 = 1 := by
  simp [Real.exp_zero]

/-- The improved window coefficient tends to one as `T -> 0`. -/
theorem timeIncrementRatio_sq_tendsto_one (β K : ℝ) (k : ℕ) :
    Filter.Tendsto (fun T : ℝ =>
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2) (nhds 0) (nhds 1) := by
  have h : Continuous (fun T : ℝ =>
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2) := by
    fun_prop
  have h0 := h.tendsto 0
  simpa only [timeIncrementRatio_sq_zero β K k] using h0

end IncrementRatio

/-! ### Absolute transfer through the exact positive Gaussian frame -/

section AbsTimeComparisonTransfer

variable {D : ℕ} {P : Type*} [Fintype P] {Jp : P → Type*} [∀ p, Fintype (Jp p)]

/-- The positive exact Gaussian frame transfers an *absolute* complete-proposal
DLL plain comparison at one fixed time to the CKG plain form at the same time.
The hypothesis is only for the total proposal sum, never per proposal, and it
is the genuine absolute difference of the same two complete forms. -/
theorem ckgSourcePlainForm_time_abs_sub_le_of_dllGaussian_abs_sub
    (lam : Fin D → ℝ) (β c : ℝ) (row col : (p : P) → Jp p → Fin D)
    (coeff : (p : P) → Jp p → ℂ) (t : ℝ)
    (hcmp : ∀ Y : Operator D,
      |(∑ p, (dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p))
        (bohrEvolution lam (-t) Y)).re) -
        (∑ p, (dllGaussianPlainForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p)) Y).re)| ≤
      c * (∑ p, (dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p)) Y).re))
    (X : Operator D) :
    |(∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p))
      (bohrEvolution lam (-t) X)).re) -
      (∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p)) X).re)| ≤
      c * (∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p)) X).re) := by
  classical
  have h0 : Integrable (fun s => ∑ p,
      (dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p))
        (bohrEvolution lam (-s) X)).re) (ckgPhaseMeasure β) :=
    integrable_finsetSum _ fun p _ =>
      (dllGaussianPlainForm_matrixUnits_evolved_integrable
        lam β (row p) (col p) (coeff p) X).re
  have ht : Integrable (fun s => ∑ p,
      (dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p))
        (bohrEvolution lam (-s) (bohrEvolution lam (-t) X))).re) (ckgPhaseMeasure β) :=
    integrable_finsetSum _ fun p _ =>
      (dllGaussianPlainForm_matrixUnits_evolved_integrable
        lam β (row p) (col p) (coeff p) (bohrEvolution lam (-t) X)).re
  have hpt : ∀ s : ℝ, |(∑ p,
        (dllGaussianPlainForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-s) (bohrEvolution lam (-t) X))).re) -
        (∑ p,
          (dllGaussianPlainForm β (gibbsDiag lam β)
            (matrixUnitBohrFrequencies lam (row p) (col p))
            (matrixUnitBohrFamily (row p) (col p) (coeff p))
            (bohrEvolution lam (-s) X)).re)| ≤
      c * (∑ p,
        (dllGaussianPlainForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-s) X)).re) := by
    intro s
    rw [bohrEvolution_comm]
    exact hcmp (bohrEvolution lam (-s) X)
  have hdiff : Integrable (fun s => (∑ p,
        (dllGaussianPlainForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-s) (bohrEvolution lam (-t) X))).re) -
      (∑ p,
        (dllGaussianPlainForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-s) X)).re)) (ckgPhaseMeasure β) :=
    ht.sub h0
  have havg : |∫ s, (∑ p,
        (dllGaussianPlainForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-s) (bohrEvolution lam (-t) X))).re) ∂ckgPhaseMeasure β -
        ∫ s, (∑ p,
          (dllGaussianPlainForm β (gibbsDiag lam β)
            (matrixUnitBohrFrequencies lam (row p) (col p))
            (matrixUnitBohrFamily (row p) (col p) (coeff p))
            (bohrEvolution lam (-s) X)).re) ∂ckgPhaseMeasure β| ≤
      c * ∫ s, (∑ p,
        (dllGaussianPlainForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-s) X)).re) ∂ckgPhaseMeasure β := by
    rw [← integral_sub ht h0]
    calc
      |∫ s, (∑ p,
            (dllGaussianPlainForm β (gibbsDiag lam β)
              (matrixUnitBohrFrequencies lam (row p) (col p))
              (matrixUnitBohrFamily (row p) (col p) (coeff p))
              (bohrEvolution lam (-s) (bohrEvolution lam (-t) X))).re) -
            (∑ p,
              (dllGaussianPlainForm β (gibbsDiag lam β)
                (matrixUnitBohrFrequencies lam (row p) (col p))
                (matrixUnitBohrFamily (row p) (col p) (coeff p))
                (bohrEvolution lam (-s) X)).re) ∂ckgPhaseMeasure β| ≤
          ∫ s, |(∑ p,
              (dllGaussianPlainForm β (gibbsDiag lam β)
                (matrixUnitBohrFrequencies lam (row p) (col p))
                (matrixUnitBohrFamily (row p) (col p) (coeff p))
                (bohrEvolution lam (-s) (bohrEvolution lam (-t) X))).re) -
              (∑ p,
                (dllGaussianPlainForm β (gibbsDiag lam β)
                  (matrixUnitBohrFrequencies lam (row p) (col p))
                  (matrixUnitBohrFamily (row p) (col p) (coeff p))
                  (bohrEvolution lam (-s) X)).re)| ∂ckgPhaseMeasure β :=
        abs_integral_le_integral_abs
      _ ≤ ∫ s, c * (∑ p,
            (dllGaussianPlainForm β (gibbsDiag lam β)
              (matrixUnitBohrFrequencies lam (row p) (col p))
              (matrixUnitBohrFamily (row p) (col p) (coeff p))
              (bohrEvolution lam (-s) X)).re) ∂ckgPhaseMeasure β :=
        integral_mono hdiff.norm (h0.const_mul c) hpt
      _ = c * ∫ s, (∑ p,
            (dllGaussianPlainForm β (gibbsDiag lam β)
              (matrixUnitBohrFrequencies lam (row p) (col p))
              (matrixUnitBohrFamily (row p) (col p) (coeff p))
              (bohrEvolution lam (-s) X)).re) ∂ckgPhaseMeasure β :=
        integral_const_mul c (fun s => ∑ p,
          (dllGaussianPlainForm β (gibbsDiag lam β)
            (matrixUnitBohrFrequencies lam (row p) (col p))
            (matrixUnitBohrFamily (row p) (col p) (coeff p))
            (bohrEvolution lam (-s) X)).re)
  rw [sum_ckgSourcePlainForm_matrixUnits_re_eq_evolvedGaussianAverage lam β row col coeff
      (bohrEvolution lam (-t) X),
    sum_ckgSourcePlainForm_matrixUnits_re_eq_evolvedGaussianAverage lam β row col coeff X]
  have hckg : (0 : ℝ) ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC := Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le
  calc
    |Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ s, (∑ p,
          (dllGaussianPlainForm β (gibbsDiag lam β)
            (matrixUnitBohrFrequencies lam (row p) (col p))
            (matrixUnitBohrFamily (row p) (col p) (coeff p))
            (bohrEvolution lam (-s) (bohrEvolution lam (-t) X))).re) ∂ckgPhaseMeasure β -
        Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ s, (∑ p,
          (dllGaussianPlainForm β (gibbsDiag lam β)
            (matrixUnitBohrFrequencies lam (row p) (col p))
            (matrixUnitBohrFamily (row p) (col p) (coeff p))
            (bohrEvolution lam (-s) X)).re) ∂ckgPhaseMeasure β| =
        Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * |∫ s, (∑ p,
            (dllGaussianPlainForm β (gibbsDiag lam β)
              (matrixUnitBohrFrequencies lam (row p) (col p))
              (matrixUnitBohrFamily (row p) (col p) (coeff p))
              (bohrEvolution lam (-s) (bohrEvolution lam (-t) X))).re) ∂ckgPhaseMeasure β -
          ∫ s, (∑ p,
            (dllGaussianPlainForm β (gibbsDiag lam β)
              (matrixUnitBohrFrequencies lam (row p) (col p))
              (matrixUnitBohrFamily (row p) (col p) (coeff p))
              (bohrEvolution lam (-s) X)).re) ∂ckgPhaseMeasure β| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hckg]
    _ ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (c * ∫ s, (∑ p,
          (dllGaussianPlainForm β (gibbsDiag lam β)
            (matrixUnitBohrFrequencies lam (row p) (col p))
            (matrixUnitBohrFamily (row p) (col p) (coeff p))
            (bohrEvolution lam (-s) X)).re) ∂ckgPhaseMeasure β) :=
      mul_le_mul_of_nonneg_left havg hckg
    _ = c * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ s, (∑ p,
          (dllGaussianPlainForm β (gibbsDiag lam β)
            (matrixUnitBohrFrequencies lam (row p) (col p))
            (matrixUnitBohrFamily (row p) (col p) (coeff p))
            (bohrEvolution lam (-s) X)).re) ∂ckgPhaseMeasure β) := by
      ring

end AbsTimeComparisonTransfer

/-! ### The transported full-family CKG time increment of the original model -/

section PhysicalIncrementTransport

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The complete CKG time energy of the original local-Pauli model inherits
the genuine absolute time increment of the same complete DLL family, through
the exact positive Gaussian frame, with the same conservative explicit factor
`B = noncommutingFilteredTimeIncrementFactor β K k` and
`d = B * (Real.exp (κ * |t|) - 1)`:

`|E_CKG,t (X) - E_CKG,0 (X)| <= d * (2 + d) * E_CKG,0 (X)`.

The hypotheses are exactly the original model inputs `|β| * k * K < 2` and
centered error below one; no comparison, increment or multiplier premise is
supplied, and no division by the rate is performed. -/
theorem physicalCkgTimePlainEnergy_abs_sub_le_timeIncrement
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgTimePlainEnergy (pauliProductHamiltonian w J) hH β t
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
        (2 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ) < 1) (one_lt_localPauliDimension hn))
  have hdll : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      |physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t) Y) -
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y| ≤
      ((noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
        (2 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1))) *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y := by
    intro Y
    have h := physicalDllTimePlainEnergy_abs_sub_le_timeIncrement
      hn w J hH β K hK0 k hk1 hk hK hsmall heta t Y
    rwa [physicalDllTimePlainEnergy_eq_evolved] at h
  have hdiag : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      |(∑ p, (dllGaussianPlainForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates (pauliProductHamiltonian w J) hH
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) a.1 a.2))
        (bohrEvolution hH.eigenvalues (-t) Y)).re) -
        (∑ p, (dllGaussianPlainForm β (gibbsDiag hH.eigenvalues β)
          (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
          (matrixUnitBohrFamily Prod.fst Prod.snd
            (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates (pauliProductHamiltonian w J) hH
              (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) a.1 a.2))
          Y).re)| ≤
      ((noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
        (2 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1))) *
        ∑ p, (dllGaussianPlainForm β (gibbsDiag hH.eigenvalues β)
          (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
          (matrixUnitBohrFamily Prod.fst Prod.snd
            (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates (pauliProductHamiltonian w J) hH
              (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) a.1 a.2)) Y).re := by
    intro Y
    have h := hdll (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates (pauliProductHamiltonian w J) hH Y)
    dsimp only [physicalDllPlainEnergy] at h
    simp_rw [dllGaussianPlainForm_hermPhysicalBohrFamily,
      hermEnergyCoordinates_physicalRealTimeEvolution, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergy_physical_inverse,
      hermPhysicalBohrFrequencies_eq_matrixUnitBohrFrequencies,
      fullMatrixUnitFamily_eq_matrixUnitBohrFamily] at h
    exact h
  have h := ckgSourcePlainForm_time_abs_sub_le_of_dllGaussian_abs_sub
    (P := Fin n × Fin 3) (Jp := fun _ => Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    hH.eigenvalues β _
    (fun _ => Prod.fst) (fun _ => Prod.snd)
    (fun p a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates (pauliProductHamiltonian w J) hH
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) a.1 a.2) t hdiag
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates (pauliProductHamiltonian w J) hH X)
  rw [physicalCkgTimePlainEnergy_eq_evolved]
  have hL : physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t) X) =
      (∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates (pauliProductHamiltonian w J) hH
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) a.1 a.2))
        (bohrEvolution hH.eigenvalues (-t) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates (pauliProductHamiltonian w J) hH X))).re) := by
    unfold physicalCkgPlainEnergy
    simp_rw [ckgSourcePlainForm_hermPhysicalBohrFamily,
      hermEnergyCoordinates_physicalRealTimeEvolution,
      hermPhysicalBohrFrequencies_eq_matrixUnitBohrFrequencies,
      fullMatrixUnitFamily_eq_matrixUnitBohrFamily]
  have hR : physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      (∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates (pauliProductHamiltonian w J) hH
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) a.1 a.2))
        (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates (pauliProductHamiltonian w J) hH X)).re) := by
    unfold physicalCkgPlainEnergy
    simp_rw [ckgSourcePlainForm_hermPhysicalBohrFamily,
      hermPhysicalBohrFrequencies_eq_matrixUnitBohrFrequencies,
      fullMatrixUnitFamily_eq_matrixUnitBohrFamily]
  rw [hL, hR]
  exact h

/-- The one-sided CKG time bound with the vanishing small-time square:
`E_CKG,t (X) <= (1 + d) ^ 2 * E_CKG,0 (X)` with
`d = B * (Real.exp (κ * |t|) - 1)`, whose factor is exactly `1` at `t = 0`.
This is the absolute increment above through the exact identity
`1 + d * (2 + d) = (1 + d) ^ 2`, not a separate comparison. -/
theorem physicalCkgTimePlainEnergy_le_timeIncrement_sq
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgTimePlainEnergy (pauliProductHamiltonian w J) hH β t
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) ^ 2 *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have h := physicalCkgTimePlainEnergy_abs_sub_le_timeIncrement
    hn w J hH β K hK0 k hk1 hk hK hsmall heta t X
  have hle : physicalCkgTimePlainEnergy (pauliProductHamiltonian w J) hH β t
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
        (2 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
    le_trans (le_abs_self _) h
  have h1 : physicalCkgTimePlainEnergy (pauliProductHamiltonian w J) hH β t
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        (2 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1))) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    have hadd := add_le_add_left hle
      (physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    have hkey : (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        (2 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1))) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
        noncommutingFilteredTimeIncrementFactor β K k *
            (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
            (2 + noncommutingFilteredTimeIncrementFactor β K k *
              (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
            physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
              (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X +
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by ring
    rw [hkey]
    have hL : physicalCkgTimePlainEnergy (pauliProductHamiltonian w J) hH β t
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
        physicalCkgTimePlainEnergy (pauliProductHamiltonian w J) hH β t
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X +
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by ring
    rw [hL]
    exact hadd
  rw [show (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        (2 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1))) =
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) ^ 2 from
    one_add_increment_sq _] at h1
  exact h1

/-- Summing the actual finite positive node weights with the true-increment
coefficient: the complete node energy is at most
`∑ i, w i * (1 + B * (exp (κ * |t i|) - 1)) ^ 2` times the complete CKG plain
energy, where every summand is exactly `1` at `t i = 0`. -/
theorem physicalCkgNodeEnergy_le_timeIncrement
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    {ξ : Type*} [Fintype ξ] (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        weights times X ≤
      (∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
            (Real.exp (noncommutingPauliSharpRate β K k * |times i|) - 1)) ^ 2) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ) < 1) (one_lt_localPauliDimension hn))
  have hterm (i : ξ) :
      physicalCkgTimePlainEnergy (pauliProductHamiltonian w J) hH β (times i)
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (1 + noncommutingFilteredTimeIncrementFactor β K k *
            (Real.exp (noncommutingPauliSharpRate β K k * |times i|) - 1)) ^ 2 *
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
    physicalCkgTimePlainEnergy_le_timeIncrement_sq
      hn w J hH β K hK0 k hk1 hk hK hsmall heta (times i) X
  have hsum : (∑ i, weights i *
        ((1 + noncommutingFilteredTimeIncrementFactor β K k *
            (Real.exp (noncommutingPauliSharpRate β K k * |times i|) - 1)) ^ 2 *
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)) =
      (∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
            (Real.exp (noncommutingPauliSharpRate β K k * |times i|) - 1)) ^ 2) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hle : physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X ≤
      ∑ i, weights i *
        ((1 + noncommutingFilteredTimeIncrementFactor β K k *
            (Real.exp (noncommutingPauliSharpRate β K k * |times i|) - 1)) ^ 2 *
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) := by
    unfold physicalCkgNodeEnergy
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (hw i)
  exact hle.trans (le_of_eq hsum)

end PhysicalIncrementTransport

/-! ### Centered actual node spectrum bounds with the true increment -/

section IncrementalNodeSpectrum

variable {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]

/-- Centered upper comparison of the actual finite-node gap at an arbitrary
time origin `c`, with the true-increment coefficient
`∑ i, w i * (1 + B * (exp (κ * |t i - c|) - 1)) ^ 2`. The proof recenters the
rule by the exact gap translation with shift `-c` and applies the transported
true-increment node theorem at the centered times. No probability
normalization is required: a nonunit total mass scales the bound linearly
inside the actual weighted sum. -/
theorem physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_at_center
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i)
    (c : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights times ≤
      (∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
            (Real.exp (noncommutingPauliSharpRate β K k * |times i - c|) - 1)) ^ 2) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hSpos : 0 < ∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |times i - c|) - 1)) ^ 2 := by
    obtain ⟨i, hi⟩ := hpos
    have hfac : 0 < (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |times i - c|) - 1)) ^ 2 :=
      pow_pos (lt_of_lt_of_le zero_lt_one
        (one_le_timeIncrementRatio β K k heta (times i - c))) 2
    have hle : weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |times i - c|) - 1)) ^ 2 ≤
        ∑ j, weights j * (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |times j - c|) - 1)) ^ 2 :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (hw j) (sq_nonneg
          (1 + noncommutingFilteredTimeIncrementFactor β K k *
            (Real.exp (noncommutingPauliSharpRate β K k * |times j - c|) - 1))))
        (Finset.mem_univ i)
    exact lt_of_lt_of_le (mul_pos hi hfac) hle
  have hcmp : ∀ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          weights (fun i => times i - c) X ≤
        (∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
              (Real.exp (noncommutingPauliSharpRate β K k * |times i - c|) - 1)) ^ 2) *
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    intro X
    exact physicalCkgNodeEnergy_le_timeIncrement
      hn w J hH β K hK0 k hk1 hk hK hsmall heta weights (fun i => times i - c) hw X
  have hshift : physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights (fun i => times i - c) =
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights times := by
    have h := physicalLocalPauliCkgNodePositiveGap_translate_times hn
      (pauliProductHamiltonian w J) hH hβ weights (fun i => times i - c) hw hpos c
    simp only [sub_add_cancel] at h
    exact h.symm
  have hbase := physicalLocalPauliCkgNodePositiveGap_le_of_energy_comparison
    hn (pauliProductHamiltonian w J) hH hβ weights (fun i => times i - c) hw hpos
    (∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |times i - c|) - 1)) ^ 2)
    hSpos hcmp
  rw [← hshift]
  exact hbase

/-- Both actual spectrum directions for a normalized positive node rule at an
arbitrary real center `c`, with the true-increment coefficient. The lower
bound is a comparison of actual attained minimum positive eigenvalues, not a
Loewner lower bound, and distinct-node gaps are never asserted to equal the
plain gap. -/
theorem physicalLocalPauliCkgNodePositiveGap_two_sided_timeIncrement_at_center
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c : ℝ) :
    physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          weights times ∧
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          weights times ≤
        (∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
              (Real.exp (noncommutingPauliSharpRate β K k * |times i - c|) - 1)) ^ 2) *
          physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  refine ⟨physicalLocalPauliCkgNodePositiveGap_ge_plain hn (pauliProductHamiltonian w J) hH hβ
      weights times hw (positive_weight_of_mass_one weights hmass) hmass, ?_⟩
  exact physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_at_center
    hn w J hH hβ K hK0 k hk1 hk hK hsmall heta weights times hw
    (positive_weight_of_mass_one weights hmass) c

/-! ### The positive-support window enclosure -/

/-- The true-increment coefficient is monotone in the window radius: on
`|t| <= T` and `0 <= T` the ratio at `t` is at most the ratio at `T`. -/
theorem timeIncrementRatio_sq_window_le
    (β K : ℝ) (k : ℕ)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (t T : ℝ) (hT : 0 ≤ T) (ht : |t| ≤ T) :
    (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) ^ 2 ≤
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2 := by
  have hB : 0 ≤ noncommutingFilteredTimeIncrementFactor β K k :=
    noncommutingFilteredTimeIncrementFactor_nonneg β K k heta
  have hκ : 0 ≤ noncommutingPauliSharpRate β K k :=
    noncommutingPauliSharpRate_nonneg β K k
  have hmon : noncommutingPauliSharpRate β K k * |t| ≤
      noncommutingPauliSharpRate β K k * T := by
    have h := mul_le_mul ht (le_refl (noncommutingPauliSharpRate β K k)) hκ hT
    simpa only [mul_comm] using h
  have hexp : Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1 ≤
      Real.exp (noncommutingPauliSharpRate β K k * T) - 1 :=
    (add_le_add_iff_right 1).mp
      (by simpa only [sub_add_cancel] using Real.exp_le_exp.mpr hmon)
  have hratio : 1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) ≤
      1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * T) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hexp hB
    linarith
  exact pow_le_pow_left₀ (le_trans zero_le_one (one_le_timeIncrementRatio β K k heta t))
    hratio 2

/-- Window enclosure of the weighted true-increment coefficient: if every
positive-weight node satisfies `|t i - c| <= T` and `0 <= T`, the weighted
sum is at most `(1 + B * (exp (κ * T) - 1)) ^ 2` times the total mass.
Zero-weight nodes may sit at arbitrary times and are excluded from the window
hypothesis. -/
theorem sum_incrementRatio_sq_window_le
    (β K : ℝ) (k : ℕ)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (c T : ℝ) (hT : 0 ≤ T) (hwin : ∀ i, 0 < weights i → |times i - c| ≤ T) :
    (∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |times i - c|) - 1)) ^ 2) ≤
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2 * ∑ i, weights i := by
  have hterm (i : ξ) : weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |times i - c|) - 1)) ^ 2 ≤
      weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2 := by
    by_cases hwi : weights i ≤ 0
    · have hz : weights i = 0 := le_antisymm hwi (hw i)
      rw [hz, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left
        (timeIncrementRatio_sq_window_le β K k heta (times i - c) T hT
          (hwin i (lt_of_not_ge hwi))) (hw i)
  have h : (∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |times i - c|) - 1)) ^ 2) ≤
      ∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2 :=
    Finset.sum_le_sum fun i _ => hterm i
  have hre : (∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2) =
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2 * ∑ i, weights i := by
    rw [← Finset.sum_mul]
    ring
  exact h.trans (le_of_eq hre)

/-- Windowed enclosure of the actual node gap for a probability rule with the
true-increment coefficient: if every positive-weight node lies within
`|t i - c| <= T` and `0 <= T`, then
`δ_nodes <= (1 + B * (exp (κ * T) - 1)) ^ 2 * δ_plain`. The coefficient is
exactly `1` at `T = 0` and tends to `1` as `T -> 0`; zero-weight nodes may sit
at arbitrary times. -/
theorem physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_window
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c T : ℝ) (hT : 0 ≤ T) (hwin : ∀ i, 0 < weights i → |times i - c| ≤ T) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights times ≤
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2 *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hbase := physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_at_center
    hn w J hH hβ K hK0 k hk1 hk hK hsmall heta weights times hw
    (positive_weight_of_mass_one weights hmass) c
  have hS := sum_incrementRatio_sq_window_le β K k heta weights times hw c T hT hwin
  rw [hmass, mul_one] at hS
  have hplain : 0 ≤ physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
    (physicalLocalPauliCkgPlainPositiveGap_pos hn (pauliProductHamiltonian w J) hH hβ).le
  exact hbase.trans (mul_le_mul_of_nonneg_right hS hplain)

/-- Windowed enclosure with explicit total-mass scaling: for a general
nonnegative nonzero rule of total mass `m = ∑ i, w i`, the same positive-support
window hypothesis gives `δ_nodes <= (1 + B * (exp (κ * T) - 1)) ^ 2 * m * δ_plain`.
No probability normalization is assumed; the mass factor is the actual linear
scaling of the node energy. -/
theorem physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_window_mass
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i)
    (m : ℝ) (hmass : ∑ i, weights i = m)
    (c T : ℝ) (hT : 0 ≤ T) (hwin : ∀ i, 0 < weights i → |times i - c| ≤ T) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights times ≤
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2 * m *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hbase := physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_at_center
    hn w J hH hβ K hK0 k hk1 hk hK hsmall heta weights times hw hpos c
  have hS := sum_incrementRatio_sq_window_le β K k heta weights times hw c T hT hwin
  rw [hmass] at hS
  have hcoef : (∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |times i - c|) - 1)) ^ 2) ≤
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2 * m :=
    hS
  have hplain : 0 ≤ physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
    (physicalLocalPauliCkgPlainPositiveGap_pos hn (pauliProductHamiltonian w J) hH hβ).le
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoef hplain)

/-! ### The zero-radius boundary -/

/-- At zero window radius the improved bound is exactly tight: if every
positive-weight node sits at the same real time `c` (zero-weight nodes may sit
at arbitrary remote times and never enter the energy), the actual attained
node spectrum equals the original attained plain positive gap. This is only
the known common-time equality, reached here through the exact value `1` of
the true-increment coefficient at `T = 0`; no equality is asserted for a rule
with distinct positive-weight times. -/
theorem physicalLocalPauliCkgNodePositiveGap_eq_plain_timeIncrement_zero_radius
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c : ℝ) (hwin : ∀ i, 0 < weights i → times i = c) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights times =
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply le_antisymm
  · have h := physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_window
      hn w J hH hβ K hK0 k hk1 hk hK hsmall heta weights times hw hmass c 0
      (by norm_num) (fun i hi => by rw [hwin i hi]; simp)
    rwa [timeIncrementRatio_sq_zero, one_mul] at h
  · exact physicalLocalPauliCkgNodePositiveGap_ge_plain hn (pauliProductHamiltonian w J) hH hβ
      weights times hw (positive_weight_of_mass_one weights hmass) hmass

end IncrementalNodeSpectrum

/-! ### Optional explicit wrapper on the recovered `1 / 5` scalar budget -/

section OneFifthWrapper

variable {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]

/-- On the recovered scalar budget `|β| * k * K <= 1 / 5` the model radius and
centered error are derived facts: `|β| * k * K < 2` and `η < 1`, with
`η <= 11979 / 81515` from `etaCentered_le_oneFifth_budget`. No new analytic
work is performed here. -/
theorem noncommutingIncrement_model_hypotheses_oneFifth
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    |β| * (k : ℝ) * K < 2 ∧
      etaCentered β (noncommutingPauliSharpRate β K k) < 1 := by
  have hη : etaCentered β (noncommutingPauliSharpRate β K k) ≤ (11979 / 81515 : ℝ) :=
    etaCentered_le_oneFifth_budget β (noncommutingPauliSharpRate β K k)
      (noncommutingPauliSharpRate_nonneg β K k)
      (noncommutingPauliSharpRate_scaled_le_twenty_two_thirty_fifths β K hK0 k hsmall)
  have hlt : (11979 / 81515 : ℝ) < 1 := by norm_num
  exact ⟨by linarith, by linarith⟩

/-- On `|β| * k * K <= 1 / 5` the conservative increment factor is capped by
the recovered scalar budget: `B <= 42875 / 17384`. The factor is literally the
same scalar `2 * exp (β ^ 2 * κ ^ 2 / 8) / (1 - η)` as
`noncommutingEvenGaussianRatio`, so no new analytic work is performed. -/
theorem noncommutingFilteredTimeIncrementFactor_le_oneFifth_budget
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    noncommutingFilteredTimeIncrementFactor β K k ≤ (42875 / 17384 : ℝ) :=
  noncommutingEvenGaussianRatio_le_oneFifth_budget β (noncommutingPauliSharpRate β K k)
    (noncommutingPauliSharpRate_nonneg β K k)
    (noncommutingPauliSharpRate_scaled_le_twenty_two_thirty_fifths β K hK0 k hsmall)

/-- Explicit two-sided centered node spectrum comparison on the recovered
`|β| * k * K <= 1 / 5` budget: the model radius and centered error are derived,
and the true-increment coefficient carries the derived factor
`B <= 42875 / 17384` inside its exact expression. -/
theorem physicalLocalPauliCkgNodePositiveGap_two_sided_timeIncrement_oneFifth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c : ℝ) :
    physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          weights times ∧
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          weights times ≤
        (∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
              (Real.exp (noncommutingPauliSharpRate β K k * |times i - c|) - 1)) ^ 2) *
          physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  obtain ⟨hrad, heta⟩ := noncommutingIncrement_model_hypotheses_oneFifth β K hK0 k hsmall
  exact physicalLocalPauliCkgNodePositiveGap_two_sided_timeIncrement_at_center
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta weights times hw hmass c

/-- Explicit windowed enclosure on the recovered `|β| * k * K <= 1 / 5`
budget, with the derived scalar cap `B <= 42875 / 17384` in place of the
symbolic factor: if every positive-weight node satisfies `|t i - c| <= T` and
`0 <= T`, then
`δ_nodes <= (1 + (42875 / 17384) * (exp (κ * T) - 1)) ^ 2 * δ_plain`. -/
theorem physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_window_oneFifth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c T : ℝ) (hT : 0 ≤ T) (hwin : ∀ i, 0 < weights i → |times i - c| ≤ T) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights times ≤
      (1 + (42875 / 17384 : ℝ) *
          (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2 *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  obtain ⟨hrad, heta⟩ := noncommutingIncrement_model_hypotheses_oneFifth β K hK0 k hsmall
  have h := physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_window
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta weights times hw hmass c T hT hwin
  have hB : noncommutingFilteredTimeIncrementFactor β K k ≤ (42875 / 17384 : ℝ) :=
    noncommutingFilteredTimeIncrementFactor_le_oneFifth_budget β K hK0 k hsmall
  have hκ : 0 ≤ noncommutingPauliSharpRate β K k :=
    noncommutingPauliSharpRate_nonneg β K k
  have he : 0 ≤ Real.exp (noncommutingPauliSharpRate β K k * T) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hκ hT))
  have hratio : 1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * T) - 1) ≤
      1 + (42875 / 17384 : ℝ) * (Real.exp (noncommutingPauliSharpRate β K k * T) - 1) := by
    have hmul := mul_le_mul_of_nonneg_right hB he
    linarith
  have hone : (1:ℝ) ≤ 1 + noncommutingFilteredTimeIncrementFactor β K k *
      (Real.exp (noncommutingPauliSharpRate β K k * T) - 1) := by
    have h := one_le_timeIncrementRatio β K k heta T
    rwa [abs_of_nonneg hT] at h
  have hsq : (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2 ≤
      (1 + (42875 / 17384 : ℝ) * (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2 :=
    pow_le_pow_left₀ (le_trans zero_le_one hone) hratio 2
  have hplain : 0 ≤ physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
    (physicalLocalPauliCkgPlainPositiveGap_pos hn (pauliProductHamiltonian w J) hH hβ).le
  exact h.trans (mul_le_mul_of_nonneg_right hsq hplain)

end OneFifthWrapper

end QuantumAlgorithmResearch.GibbsParentHamiltonian
