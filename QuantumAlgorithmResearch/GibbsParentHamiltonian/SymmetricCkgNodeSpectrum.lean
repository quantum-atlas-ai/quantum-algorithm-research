import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenIntegration
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenEnergy
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCkgNodeBounds
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodeUpperComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Symmetric paired finite CKG time nodes: a genuinely quadratic small-radius comparison

A symmetric positive finite CKG time rule pairs, for each offset `τ i`, the two
times `+τ i` and `−τ i` with equal weight `u i / 2`, where the amplitudes
`u : ξ → ℝ` are nonnegative of total mass one. Because the rule is symmetric,
the linear part of the time dependence cancels and the deviation from the
original zero-time CKG plain source is genuinely quadratic in the offsets, with
the exact envelope `noncommutingEvenTimeError β κ τ i` — the same even-time
envelope already derived for the DLL proposal. The comparison is obtained in
the full original noncommuting model: the original `w`, `J`, the same
Hamiltonian `pauliProductHamiltonian w J` (assumed only total-Hermitian), the
same Gibbs state, all original `normalizedLocalPauli` proposals with their exact
normalization, arbitrary repeated frequencies and support cardinality, and every
complex input `X`. No `hcmp`, `hgap`, `M`, or desired spectral inequality is
assumed; the endpoints are only `support-card`, `local-strength`, `k > 0`,
`hrad : |β| * k * K < 2` and `etaCentered < 1`.

The kernel and spectrum are the existing complete physical finite-node parent
`physicalCkgNodeParentOp` and its actual minimum positive eigenvalue
`physicalLocalPauliCkgNodePositiveGap`; nothing here substitutes a new operator.
The main conclusions are:

* the full paired source comparison
  `|E_sym − E0| ≤ (∑ i, u i · noncommutingEvenTimeError β κ (τ i)) · E0` for every complex `X`;
* the two-sided gap comparison
  `delta_plain ≤ delta_sym ≤ (1 + ∑ i, u i · err (τ i)) · delta_plain`;
* exact time-translation independence of the paired spectrum (times `c + τ i`, `c − τ i`
  about any real centre `c`), and the exact zero-offset/common-time limit
  `E_sym = E0`, `delta_sym = delta_plain`.

The pointwise CKG even deviation is derived from the recovered DLL pointwise
even-time deviation through the exact positive Gaussian bridge, keeping the full
physical Gaussian frame. No unproved collective bound, matrix bound, or gap
premise is used.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-! ### The symmetric paired finite-node rule -/

section PairedRule

variable {ξ : Type*}

/-- Amplitude weight of each sign of a symmetric pair: `u i / 2`. -/
noncomputable def symmetricTimeWeights (u : ξ → ℝ) : ξ × Bool → ℝ := fun p => u p.1 / 2

/-- Signed offset node of a symmetric pair: `+τ i` on `true`, `−τ i` on `false`. -/
noncomputable def symmetricTimeNodes (τ : ξ → ℝ) : ξ × Bool → ℝ :=
  fun p => if p.2 then τ p.1 else -τ p.1

theorem symmetricTimeWeights_nonneg {u : ξ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (p : ξ × Bool) : 0 ≤ symmetricTimeWeights u p := by
  simp only [symmetricTimeWeights]
  exact div_nonneg (hu p.1) (by norm_num)

theorem symmetricTimeWeights_mass [Fintype ξ] {u : ξ → ℝ} (hmass : ∑ i, u i = 1) :
    ∑ p : ξ × Bool, symmetricTimeWeights u p = 1 := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [symmetricTimeWeights, Fintype.sum_bool]
  calc
    (∑ i, (u i / 2 + u i / 2)) = ∑ i, u i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 1 := hmass

end PairedRule

/-! ### The scalar envelope coincidence -/

/-- The coercive even-time bound used by the recovered DLL endpoint is exactly
the Gaussian ratio used by `noncommutingEvenTimeError`. -/
theorem evenTimeCoerciveBound_eq_noncommutingEvenGaussianRatio (β κ : ℝ) :
    evenTimeCoerciveBound β κ = noncommutingEvenGaussianRatio β κ := by
  simp [evenTimeCoerciveBound, conservativeSignedGaussianBound, noncommutingEvenGaussianRatio]

/-! ### Integrability of the DLL plain profile at evolved inputs -/

section Integrability

variable {D : ℕ} {P : Type*} [Fintype P]

-- The complete DLL plain energy at a same-H evolved input, as a function of
-- the evolution time, is integrable against the CKG phase Gaussian measure.
set_option maxHeartbeats 800000 in
theorem physicalDllPlainEnergy_evolved_integrable [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (Y : Operator D) :
    Integrable (fun s : ℝ => physicalDllPlainEnergy H hH β A
      (physicalRealTimeEvolution H hH (-s) Y)) (ckgPhaseMeasure β) := by
  classical
  have hform (s : ℝ) : physicalDllPlainEnergy H hH β A
        (physicalRealTimeEvolution H hH (-s) Y) =
      (∑ p, (dllGaussianPlainForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2))
        (bohrEvolution hH.eigenvalues (-s) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH Y))).re) := by
    unfold physicalDllPlainEnergy
    simp_rw [dllGaussianPlainForm_hermPhysicalBohrFamily,
      hermEnergyCoordinates_physicalRealTimeEvolution,
      hermPhysicalBohrFrequencies_eq_matrixUnitBohrFrequencies,
      fullMatrixUnitFamily_eq_matrixUnitBohrFamily]
  refine (integrable_finsetSum _ fun p _ => ?_).congr
    (Filter.Eventually.of_forall fun s => (hform s).symm)
  exact (dllGaussianPlainForm_matrixUnits_evolved_integrable hH.eigenvalues β
    Prod.fst Prod.snd (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2)
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH Y)).re

end Integrability

/-- An even-time complete DLL deviation transfers through the actual positive
CKG Gaussian frame. The whole proposal sum is compared, not each proposal. -/
theorem physicalCkgTimePlainEnergy_even_deviation_of_dll
    {D : ℕ} [NeZero D] {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (c t : ℝ)
    (hcmp : ∀ Y, |(physicalDllTimePlainEnergy H hH β t A Y +
      physicalDllTimePlainEnergy H hH β (-t) A Y) / 2 -
      physicalDllPlainEnergy H hH β A Y| ≤ c * physicalDllPlainEnergy H hH β A Y)
    (X : Operator D) :
    |(physicalCkgTimePlainEnergy H hH β t A X +
      physicalCkgTimePlainEnergy H hH β (-t) A X) / 2 -
      physicalCkgPlainEnergy H hH β A X| ≤ c * physicalCkgPlainEnergy H hH β A X := by
  let f0 : ℝ → ℝ := fun s => physicalDllPlainEnergy H hH β A
    (physicalRealTimeEvolution H hH (-s) X)
  let fp : ℝ → ℝ := fun s => physicalDllPlainEnergy H hH β A
    (physicalRealTimeEvolution H hH (-s) (physicalRealTimeEvolution H hH (-t) X))
  let fm : ℝ → ℝ := fun s => physicalDllPlainEnergy H hH β A
    (physicalRealTimeEvolution H hH (-s) (physicalRealTimeEvolution H hH t X))
  have h0 : Integrable f0 (ckgPhaseMeasure β) :=
    physicalDllPlainEnergy_evolved_integrable H hH β A X
  have hp : Integrable fp (ckgPhaseMeasure β) :=
    physicalDllPlainEnergy_evolved_integrable H hH β A (physicalRealTimeEvolution H hH (-t) X)
  have hm : Integrable fm (ckgPhaseMeasure β) :=
    physicalDllPlainEnergy_evolved_integrable H hH β A (physicalRealTimeEvolution H hH t X)
  have hi : Integrable (fun s => (fp s + fm s) / 2 - f0 s) (ckgPhaseMeasure β) :=
    ((hp.add hm).div_const 2).sub h0
  have hc : ∀ s, |(fp s + fm s) / 2 - f0 s| ≤ c * f0 s := by
    intro s
    have h := hcmp (physicalRealTimeEvolution H hH (-s) X)
    simp only [physicalDllTimePlainEnergy_eq_evolved, neg_neg] at h
    rw [physicalRealTimeEvolution_comm H hH (-t) (-s) X,
      physicalRealTimeEvolution_comm H hH t (-s) X] at h
    exact h
  have hcombine : (∫ s, (fp s + fm s) / 2 - f0 s ∂ckgPhaseMeasure β) =
      ((∫ s, fp s ∂ckgPhaseMeasure β) + (∫ s, fm s ∂ckgPhaseMeasure β)) / 2 -
        ∫ s, f0 s ∂ckgPhaseMeasure β := by
    have hab : Integrable (fun s => (fp s + fm s) / 2) (ckgPhaseMeasure β) :=
      (hp.add hm).div_const 2
    rw [integral_sub hab h0, integral_div]
    rw [integral_add hp hm]
  have hE : (physicalCkgTimePlainEnergy H hH β t A X +
      physicalCkgTimePlainEnergy H hH β (-t) A X) / 2 -
      physicalCkgPlainEnergy H hH β A X =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ s, (fp s + fm s) / 2 - f0 s ∂ckgPhaseMeasure β := by
    simp only [physicalCkgTimePlainEnergy_eq_evolved, neg_neg,
      physicalCkgPlainEnergy_eq_gaussianAverage_dllPlainEvolved]
    change (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (∫ s, fp s ∂ckgPhaseMeasure β) +
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (∫ s, fm s ∂ckgPhaseMeasure β)) / 2 -
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (∫ s, f0 s ∂ckgPhaseMeasure β) = _
    rw [hcombine]
    ring
  have havg : |∫ s, (fp s + fm s) / 2 - f0 s ∂ckgPhaseMeasure β| ≤
      c * ∫ s, f0 s ∂ckgPhaseMeasure β := by
    calc
      _ ≤ ∫ s, |(fp s + fm s) / 2 - f0 s| ∂ckgPhaseMeasure β :=
        abs_integral_le_integral_abs
      _ ≤ ∫ s, c * f0 s ∂ckgPhaseMeasure β := integral_mono hi.norm (h0.const_mul c) hc
      _ = _ := integral_const_mul c f0
  rw [hE, abs_mul, abs_of_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos]
  calc
    _ ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (c * ∫ s, f0 s ∂ckgPhaseMeasure β) :=
      mul_le_mul_of_nonneg_left havg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le
    _ = _ := by
      rw [physicalCkgPlainEnergy_eq_gaussianAverage_dllPlainEvolved]
      change Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (c * ∫ s, f0 s ∂ckgPhaseMeasure β) =
        c * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ s, f0 s ∂ckgPhaseMeasure β)
      ring

/-- Original-model CKG even-time error, with the same full-source Gaussian frame. -/
theorem physicalCkgTimePlainEnergy_even_deviation_noncommuting
    {n : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |(physicalCkgTimePlainEnergy (pauliProductHamiltonian w J) hH β t
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X +
        physicalCkgTimePlainEnergy (pauliProductHamiltonian w J) hH β (-t)
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) / 2 -
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      noncommutingEvenTimeError β (noncommutingPauliSharpRate β K k) t *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalCkgTimePlainEnergy_even_deviation_of_dll
  intro Y
  simpa only [noncommutingEvenTimeError,
    evenTimeCoerciveBound_eq_noncommutingEvenGaussianRatio] using
    physicalDllTimePlainEnergy_evenTime_deviation_le_noncommuting
      hn w J hH β K hK0 k hk1 hk hK hrad heta t Y

/-- Pairing the original source sum keeps the physical half mass unchanged. -/
theorem physicalCkgNodeEnergy_symmetric_pairs
    {D : ℕ} {P ξ : Type*} [Fintype P] [Fintype ξ]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (u offsets : ξ → ℝ) (X : Operator D) :
    physicalCkgNodeEnergy H hH β A (symmetricTimeWeights u) (symmetricTimeNodes offsets) X =
      ∑ i, u i * ((physicalCkgTimePlainEnergy H hH β (offsets i) A X +
        physicalCkgTimePlainEnergy H hH β (-offsets i) A X) / 2) := by
  classical
  unfold physicalCkgNodeEnergy
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, symmetricTimeWeights, symmetricTimeNodes,
    ↓reduceIte, Bool.false_eq_true]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A finite nonuniform probability mixture preserves a proved absolute error.
Zero weights require no bound on their corresponding errors or times. -/
theorem abs_probability_sum_sub_le {ξ : Type*} [Fintype ξ]
    (u f e : ξ → ℝ) (base : ℝ) (hu : ∀ i, 0 ≤ u i) (hmass : ∑ i, u i = 1)
    (hb : ∀ i, |f i - base| ≤ e i * base) :
    |(∑ i, u i * f i) - base| ≤ (∑ i, u i * e i) * base := by
  classical
  have heq : (∑ i, u i * f i) - base = ∑ i, u i * (f i - base) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
  rw [heq]
  calc
    _ ≤ ∑ i, |u i * (f i - base)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, u i * |f i - base| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (hu i)]
    _ ≤ ∑ i, u i * (e i * base) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (hu i))
    _ = _ := by simp only [← mul_assoc, Finset.sum_mul]

/-- Complete paired CKG source has the quadratic even-time error on every complex input. -/
theorem physicalPauliProductCkgSymmetricNodeEnergy_abs_sub_le
    {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (u offsets : ξ → ℝ) (hu : ∀ i, 0 ≤ u i) (hmass : ∑ i, u i = 1)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (symmetricTimeWeights u) (symmetricTimeNodes offsets) X -
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (∑ i, u i * noncommutingEvenTimeError β (noncommutingPauliSharpRate β K k) (offsets i)) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  rw [physicalCkgNodeEnergy_symmetric_pairs]
  apply abs_probability_sum_sub_le _ _ _ _ hu hmass
  intro i
  exact physicalCkgTimePlainEnergy_even_deviation_noncommuting
    hn w J hH β K hK0 k hk1 hk hK hrad heta (offsets i) X

/-- Actual minimum positive node spectrum, not a supplied form-gap. -/
theorem physicalPauliProductCkgSymmetricNodePositiveGap_two_sided
    {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (u offsets : ξ → ℝ) (hu : ∀ i, 0 ≤ u i) (hmass : ∑ i, u i = 1) :
    physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          (symmetricTimeWeights u) (symmetricTimeNodes offsets) ∧
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          (symmetricTimeWeights u) (symmetricTimeNodes offsets) ≤
        (1 + ∑ i, u i * noncommutingEvenTimeError β (noncommutingPauliSharpRate β K k)
          (offsets i)) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have he0 : 0 ≤ ∑ i, u i * noncommutingEvenTimeError β
      (noncommutingPauliSharpRate β K k) (offsets i) := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hu i)
      (noncommutingEvenTimeError_nonneg β _ (offsets i) heta)
  apply physicalLocalPauliCkgNodePositiveGap_two_sided_of_energy_comparison
    hn (pauliProductHamiltonian w J) hH hβ _ _
    (symmetricTimeWeights_nonneg hu) (symmetricTimeWeights_mass hmass) _ (by linarith)
  intro X
  have h := physicalPauliProductCkgSymmetricNodeEnergy_abs_sub_le hn w J hH β K hK0 k hk1
    hk hK hrad heta u offsets hu hmass X
  have hh := (abs_le.mp h).2
  nlinarith

/-- Arbitrary time origin changes the node parent by unitary conjugation;
this is a spectral equality, not an unshifted full-input energy equality. -/
theorem physicalCkgSymmetricNodePositiveGap_center_eq
    {n : ℕ} {ξ : Type*} [Fintype ξ] (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (u offsets : ξ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hmass : ∑ i, u i = 1) (c : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hH β (symmetricTimeWeights u)
        (fun p => c + symmetricTimeNodes offsets p) =
      physicalLocalPauliCkgNodePositiveGap n H hH β (symmetricTimeWeights u)
        (symmetricTimeNodes offsets) := by
  have hw := symmetricTimeWeights_nonneg hu
  have hm := symmetricTimeWeights_mass hmass
  have hp := positive_weight_of_mass_one (symmetricTimeWeights u) hm
  simpa only [add_comm c] using physicalLocalPauliCkgNodePositiveGap_translate_times
    hn H hH hβ (symmetricTimeWeights u) (symmetricTimeNodes offsets) hw hp c

/-- Original-model paired-node spectral enclosure at an arbitrary center. -/
theorem physicalPauliProductCkgSymmetricNodePositiveGap_two_sided_centered
    {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (u offsets : ξ → ℝ) (hu : ∀ i, 0 ≤ u i) (hmass : ∑ i, u i = 1) (c : ℝ) :
    physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          (symmetricTimeWeights u) (fun p => c + symmetricTimeNodes offsets p) ∧
      physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
          (symmetricTimeWeights u) (fun p => c + symmetricTimeNodes offsets p) ≤
        (1 + ∑ i, u i * noncommutingEvenTimeError β (noncommutingPauliSharpRate β K k)
          (offsets i)) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  rw [physicalCkgSymmetricNodePositiveGap_center_eq hn _ hH hβ u offsets hu hmass c]
  exact physicalPauliProductCkgSymmetricNodePositiveGap_two_sided
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta u offsets hu hmass

/-- Collapse of all paired offsets is precisely the existing common-time rule.
It holds for arbitrary Hermitian H and needs neither locality nor high temperature. -/
theorem physicalCkgSymmetricNodePositiveGap_zero_offsets
    {n : ℕ} {ξ : Type*} [Fintype ξ] (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (u : ξ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hmass : ∑ i, u i = 1) (c : ℝ) :
    physicalLocalPauliCkgNodePositiveGap n H hH β (symmetricTimeWeights u)
        (fun p => c + symmetricTimeNodes (fun _ => 0) p) =
      physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  have ht : (fun p : ξ × Bool => c + symmetricTimeNodes (fun _ => 0) p) =
      (fun _ : ξ × Bool => c) := by
    funext p
    simp [symmetricTimeNodes]
  rw [ht]
  exact physicalLocalPauliCkgNodePositiveGap_constant_time hn H hH hβ
    (symmetricTimeWeights u) (symmetricTimeWeights_nonneg hu)
    (symmetricTimeWeights_mass hmass) c

end QuantumAlgorithmResearch.GibbsParentHamiltonian
