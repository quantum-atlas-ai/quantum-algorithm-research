import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncrementalCkgNodeSpectrum
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict regression consumers for the true-increment finite-node energy and
spectrum bounds (D08 continuation).

Every statement below is consumed exactly as proved in
`IncrementalCkgNodeSpectrum`: the genuine vanishing small-time increment
`|E_DLL,t - E_DLL,0| <= d * (2 + d) * E_DLL,0` of
`NoncommutingFilteredTimeIncrement`, transported through the exact positive
Gaussian frame to the complete CKG time energy, and summed over the actual
finite positive node weights with coefficient
`∑ i, w i * (1 + B * (exp (κ * |t i|) - 1)) ^ 2`. All actual operators and
gaps are the existing `PositiveTimeCkgNodeSpectrum` objects
(`physicalLocalPauliCkgNodePositiveGap`, `physicalLocalPauliCkgPlainPositiveGap`);
no comparison, matrix bound, form-gap or eigenvalue premise is introduced
here. The plain-vs-node time translation and the zero-radius boundary are
regressed independently: only a common positive-weight time has the exact
plain gap, never a distinct-time rule, and no Loewner lower bound is asserted
anywhere. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsIncrementalNodeGenericRegression

variable {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]

/-! ## 1. No artificial loss at zero time -/

/-- Check 1a: the exact identity `1 + d * (2 + d) = (1 + d) ^ 2` at the true
increment `d = B * (exp (κ |t|) - 1)`: the transported coefficient is the
exact square, so no artificial factor survives when `d` vanishes. -/
example (β K : ℝ) (k : ℕ) (t : ℝ) :
    1 + (noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
      (2 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) =
    (1 + noncommutingFilteredTimeIncrementFactor β K k *
      (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) ^ 2 :=
  one_add_increment_sq _

/-- Check 1b: the complete window coefficient is exactly `1` at `T = 0`. -/
example (β K : ℝ) (k : ℕ) :
    (1 + noncommutingFilteredTimeIncrementFactor β K k *
      (Real.exp (noncommutingPauliSharpRate β K k * (0 : ℝ)) - 1)) ^ 2 = 1 :=
  timeIncrementRatio_sq_zero β K k

/-- Check 1c: the same boundary written through the actual absolute node
distance `|0|`. -/
example (β K : ℝ) (k : ℕ) :
    (1 + noncommutingFilteredTimeIncrementFactor β K k *
      (Real.exp (noncommutingPauliSharpRate β K k * |(0 : ℝ)|) - 1)) ^ 2 = 1 := by
  rw [abs_zero]
  exact timeIncrementRatio_sq_zero β K k

/-- Check 1d: at zero node times the true-increment coefficient sum is
exactly the total mass: no artificial loss at zero time. -/
example (β K : ℝ) (k : ℕ) :
    (∑ _i : Fin 2, (1 / 2 : ℝ) *
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |(0 : ℝ)|) - 1)) ^ 2) = 1 := by
  simp

/-- Check 1e: the window coefficient tends to `1` as `T -> 0`. -/
example (β K : ℝ) (k : ℕ) :
    Filter.Tendsto (fun T : ℝ =>
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * T) - 1)) ^ 2) (nhds 0) (nhds 1) :=
  timeIncrementRatio_sq_tendsto_one β K k

/-! ## 2. The transported full-family CKG absolute increment -/

/-- Check 2a: the genuine absolute increment of the complete CKG time energy
of the original local-Pauli model, with factor `d * (2 + d)` and no supplied
comparison, increment or multiplier premise. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalCkgTimePlainEnergy_abs_sub_le_timeIncrement
    hn w J hH β K hK0 k hk1 hk hK hsmall heta t X

/-! ## 3. The actual finite-weight node energy with the true increment -/

/-- Check 3a: the complete node energy is at most the true-increment
coefficient sum `∑ i, w i * (1 + B * (exp (κ |t i|) - 1)) ^ 2` times the
complete CKG plain energy, over the actual finite positive weights. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        weights times X ≤
      (∑ i, weights i * (1 + noncommutingFilteredTimeIncrementFactor β K k *
            (Real.exp (noncommutingPauliSharpRate β K k * |times i|) - 1)) ^ 2) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalCkgNodeEnergy_le_timeIncrement
    hn w J hH β K hK0 k hk1 hk hK hsmall heta weights times hw X

/-! ## 4. Centered actual node spectrum with the true increment -/

/-- Check 4a: the two-sided actual spectrum statement of a normalized
positive rule at an arbitrary real center `c`, with coefficient
`∑ i, w i * (1 + B * (exp (κ |t i - c|) - 1)) ^ 2`. The lower bound compares
actual attained minimum positive eigenvalues and is not a Loewner bound. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
          physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalLocalPauliCkgNodePositiveGap_two_sided_timeIncrement_at_center
    hn w J hH hβ K hK0 k hk1 hk hK hsmall heta weights times hw hmass c

/-- Check 4b: the positive-support window enclosure for a probability rule,
with zero-weight remote nodes allowed outside the window. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_window
    hn w J hH hβ K hK0 k hk1 hk hK hsmall heta weights times hw hmass c T hT hwin

/-! ## 5. Plain-vs-node time translation and the zero-radius boundary -/

/-- Check 5a: exact time translation of the actual attained node gap: the
weights need only be nonnegative and nonzero. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ξ → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i) (s : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights (fun i => times i + s) =
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights times :=
  physicalLocalPauliCkgNodePositiveGap_translate_times hn (pauliProductHamiltonian w J) hH hβ
    weights times hw hpos s

/-- Check 5b (independent zero-radius boundary): from the improved window
bound at `T = 0` and the plain lower bound alone, a probability rule whose
positive-weight support sits at one common real time `c` has exactly the
plain positive gap. Zero-weight nodes at arbitrary remote times are allowed;
no equality is asserted for distinct positive-weight times. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c : ℝ) (hwin : ∀ i, 0 < weights i → |times i - c| = 0) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights times =
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  apply le_antisymm
  · have h := physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_window
      hn w J hH hβ K hK0 k hk1 hk hK hsmall heta weights times hw hmass c 0
      (by norm_num) (fun i hi =>
        by simpa only [hwin i hi, sub_self, abs_zero] using (le_refl (0 : ℝ)))
    rwa [timeIncrementRatio_sq_zero, one_mul] at h
  · exact physicalLocalPauliCkgNodePositiveGap_ge_plain hn (pauliProductHamiltonian w J) hH hβ
      weights times hw (positive_weight_of_mass_one weights hmass) hmass

/-- Check 5c: consumption of the zero-radius boundary theorem itself, in its
exact `times i = c` support form. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalLocalPauliCkgNodePositiveGap_eq_plain_timeIncrement_zero_radius
    hn w J hH hβ K hK0 k hk1 hk hK hsmall heta weights times hw hmass c hwin

/-- Check 5d: plain-vs-node time translation composed with the zero-radius
boundary: a translated rule with common positive-weight time still has
exactly the plain gap, by exact gap translation, not by a distinct-time
claim. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i) (hmass : ∑ i, weights i = 1)
    (c s : ℝ) (hwin : ∀ i, 0 < weights i → times i = c) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights (fun i => times i + s) =
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  rw [physicalLocalPauliCkgNodePositiveGap_translate_times hn (pauliProductHamiltonian w J) hH hβ
    weights times hw (positive_weight_of_mass_one weights hmass) s]
  exact physicalLocalPauliCkgNodePositiveGap_eq_plain_timeIncrement_zero_radius
    hn w J hH hβ K hK0 k hk1 hk hK hsmall heta weights times hw hmass c hwin

/-! ## 6. The optional `1 / 5` scalar budget wrapper -/

/-- Check 6a: on `|β| * k * K <= 1 / 5` the conservative increment factor is
capped by the recovered scalar budget `B <= 42875 / 17384`. -/
example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    noncommutingFilteredTimeIncrementFactor β K k ≤ (42875 / 17384 : ℝ) :=
  noncommutingFilteredTimeIncrementFactor_le_oneFifth_budget β K hK0 k hsmall

/-- Check 6b: the derived model hypotheses of the `1 / 5` wrapper. -/
example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    |β| * (k : ℝ) * K < 2 ∧
      etaCentered β (noncommutingPauliSharpRate β K k) < 1 :=
  noncommutingIncrement_model_hypotheses_oneFifth β K hK0 k hsmall

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalCkgTimePlainEnergy_abs_sub_le_timeIncrement
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalCkgNodeEnergy_le_timeIncrement
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalLocalPauliCkgNodePositiveGap_two_sided_timeIncrement_at_center
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalLocalPauliCkgNodePositiveGap_eq_plain_timeIncrement_zero_radius
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalLocalPauliCkgNodePositiveGap_le_timeIncrement_window_oneFifth

end QuantumAlgorithmResearchTests.GibbsIncrementalNodeGenericRegression
