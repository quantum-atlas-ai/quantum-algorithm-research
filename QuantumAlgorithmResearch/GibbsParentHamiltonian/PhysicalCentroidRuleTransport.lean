import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCentroidMomentBudget
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalConvolvedTimeLaw
import QuantumAlgorithmResearch.GibbsParentHamiltonian.OneAtomGaussianComparison
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# From scalar moments of the physical time law to the complete node rule

The index `none` carries the remaining probability at zero time. Each
`some j` uses the physical time `β*z j`. The quadrature comparison accepts
only the actual law decomposition, scalar local moments, mass-rounding bounds
and an integrable scalar exponential tail. No energy-error premise is given.
-/
open Set MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]

noncomputable def physicalCentroidWeight (q : ξ → ℝ) : Option ξ → ℝ
  | none => 1 - ∑ j, q j
  | some j => q j

omit [Fintype ξ] in
noncomputable def physicalCentroidTime (β : ℝ) (z : ξ → ℝ) : Option ξ → ℝ
  | none => 0
  | some j => β*z j

/-- The signed cell-and-tail coefficient in plain DLL energy units. -/
noncomputable def physicalCentroidBudget (x : ℝ) (z R e v a : ξ → ℝ) (T : ℝ) : ℝ :=
  (∑ j, ((63/5 : ℝ)*x*dllCentroidBudgetGrowth |z j| * e j +
    (134*x^2*dllCentroidBudgetGrowth (R j)/2)*v j +
    a j*dllCentroidBudgetGrowth |z j|)) + T

/-- Nonnegative cell weights leave a positive rule exactly when their sum
does not exceed the available mass. -/
theorem physicalCentroidWeight_nonnegative (q : ξ → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hs : ∑ j, q j ≤ 1) :
    (∀ i, 0 ≤ physicalCentroidWeight q i) ∧ ∑ i, physicalCentroidWeight q i = 1 := by
  constructor
  · rintro (_ | j)
    · exact sub_nonneg.mpr hs
    · exact hq j
  · simp only [Fintype.sum_option, physicalCentroidWeight, sub_add_cancel]

/-- Actual full noncommuting CKG quadrature error from scalar certificates. -/
theorem physicalPauliProduct_centroidRule_error_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (τ : Measure ℝ) [IsFiniteMeasure τ] (ν : ξ → Measure ℝ) [∀ j, IsFiniteMeasure (ν j)]
    (hsplit : physicalConvolvedTimeLaw β = τ + ∑ j, ν j)
    (l r z R q e v a : ξ → ℝ) (T : ℝ)
    (hz : ∀ j, z j ∈ Icc (l j) (r j))
    (hs : ∀ j, ∀ᵐ u ∂ν j, u ∈ Icc (l j) (r j))
    (hR : ∀ j, ∀ u ∈ Icc (l j) (r j), |u| ≤ R j)
    (he : ∀ j, |∫ u, u-z j ∂ν j| ≤ e j) (hv : ∀ j, (∫ u, (u-z j)^2 ∂ν j) ≤ v j)
    (ha : ∀ j, |(ν j).real univ-q j| ≤ a j)
    (htI : Integrable (fun u : ℝ => dllCentroidBudgetGrowth |u|) τ)
    (ht : (∫ u : ℝ, dllCentroidBudgetGrowth |u| ∂τ) ≤ T)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (physicalCentroidWeight q) (physicalCentroidTime β z) X -
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      physicalCentroidBudget (|β| * (k:ℝ) * K) z R e v a T *
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) := by
  classical
  letI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ)<1) (one_lt_localPauliDimension hn))
  letI : IsProbabilityMeasure (physicalConvolvedTimeLaw β) := physicalConvolvedTimeLaw_probability hβ
  let H := pauliProductHamiltonian w J
  let A := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n
  let f := fun u : ℝ => physicalDllTimePlainEnergy H hH β (β*u) A X
  let E := physicalDllPlainEnergy H hH β A X
  let x := |β| * (k:ℝ)*K
  let B := fun j => (63/5:ℝ)*x*dllCentroidBudgetGrowth |z j| * e j +
    (134*x^2*dllCentroidBudgetGrowth (R j)/2)*v j
  have hE : 0 ≤ E := physicalDllPlainEnergy_nonneg H hH β A X
  have hf0 : f 0 = E := by
    simp only [f, E, mul_zero, physicalDllTimePlainEnergy_eq_evolved,
      neg_zero, physicalRealTimeEvolution_zero]
  have hfg (u : ℝ) : f u ≤ dllCentroidBudgetGrowth |u| * E :=
    physicalDllTimePlainEnergy_centroid_budget_growth hn w J hH β K hK0 k hk1 hk hK
      hsmall u |u| le_rfl X
  have hfn (u : ℝ) : 0 ≤ f u := by
    dsimp only [f]
    rw [physicalDllTimePlainEnergy_eq_evolved]
    exact physicalDllPlainEnergy_nonneg H hH β A _
  have hg1 (u : ℝ) : 1 ≤ dllCentroidBudgetGrowth |u| := by
    unfold dllCentroidBudgetGrowth
    calc
      (1:ℝ) ≤ (409/382:ℝ)^2 := by norm_num
      _ = (409/382:ℝ)^2 * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (sq_nonneg _)
  have hdev (u : ℝ) : |f u-f 0| ≤ dllCentroidBudgetGrowth |u| * E := by
    have he0 : E ≤ dllCentroidBudgetGrowth |u| * E := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hg1 u) hE
    rw [hf0, abs_le]
    exact ⟨by linarith only [he0,hfn u], by linarith only [hfg u,hE]⟩
  have hfc : Continuous f := (contDiff_two_physicalDllTimePlainEnergy_scaled H hH β A X).continuous
  have hft : Integrable f τ := (htI.mul_const E).mono' hfc.aestronglyMeasurable
    (ae_of_all _ fun u => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hfn u)] using hfg u)
  have hfi (j) : Integrable f (ν j) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (hs j)]
    exact hfc.continuousOn.integrableOn_compact isCompact_Icc
  have hcell (j) : |(∫ u, f u ∂ν j) - (ν j).real univ * f (z j)| ≤ B j * E := by
    have h := physicalDllTimePlainEnergy_cell_moment_budget_oneTenth
      hn w J hH hβ K hK0 k hk1 hk hK hsmall X (hz j) (hs j) (hR j) (he j) (hv j)
    exact h.trans_eq (by dsimp only [B,x,E,H,A]; ring)
  have hsum := centroidRule_error_of_local_integral_bounds
    (physicalConvolvedTimeLaw β) τ ν hsplit f hft hfi z q (fun j => B j*E) hcell
  have ht' : (∫ u, |f u-f 0| ∂τ) ≤ T*E := by
    have hi : Integrable (fun u => |f u-f 0|) τ := (hft.sub (integrable_const _)).abs
    have h := integral_mono hi (htI.mul_const E) hdev
    rw [integral_mul_const] at h
    exact h.trans (mul_le_mul_of_nonneg_right ht hE)
  have hterm (j) : B j*E + |(ν j).real univ-q j| * |f (z j)-f 0| ≤
      (B j+a j*dllCentroidBudgetGrowth |z j|)*E := by
    have hm := mul_le_mul (ha j) (hdev (z j)) (abs_nonneg _) ((abs_nonneg _).trans (ha j))
    calc
      _ ≤ B j*E + a j*(dllCentroidBudgetGrowth |z j| * E) := add_le_add_right hm _
      _ = _ := by ring
  have htot := hsum.trans (add_le_add (Finset.sum_le_sum (fun j _ => hterm j)) ht')
  have hnode : physicalDllNodeEnergy H hH β A (physicalCentroidWeight q)
      (physicalCentroidTime β z) X = ((physicalConvolvedTimeLaw β).real univ - ∑ j, q j)*f 0 +
        ∑ j, q j*f (z j) := by
    simp only [physicalDllNodeEnergy, Fintype.sum_option, physicalCentroidWeight,
      physicalCentroidTime, f, mul_zero, probReal_univ]
  change |Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllNodeEnergy H hH β A (physicalCentroidWeight q)
      (physicalCentroidTime β z) X - physicalCkgDampedEnergy H hH β A X| ≤
    physicalCentroidBudget x z R e v a T * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * E)
  rw [physicalCkgDampedEnergy_eq_convolvedTimeLaw H hH hβ, ← mul_sub, abs_mul,
    abs_of_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos, hnode]
  apply (mul_le_mul_of_nonneg_left htot Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le).trans_eq
  dsimp only [physicalCentroidBudget,B]
  rw [← Finset.sum_mul]
  ring

/-- Complete actual spectrum of the positive compensated node rule. All
error and positivity tests in this endpoint concern scalar rule data. -/
theorem physicalPauliProduct_centroidRule_gap_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (τ : Measure ℝ) [IsFiniteMeasure τ] (ν : ξ → Measure ℝ) [∀ j, IsFiniteMeasure (ν j)]
    (hsplit : physicalConvolvedTimeLaw β = τ + ∑ j, ν j)
    (l r z R q e v a : ξ → ℝ) (T : ℝ)
    (hz : ∀ j, z j ∈ Icc (l j) (r j))
    (hs : ∀ j, ∀ᵐ u ∂ν j, u ∈ Icc (l j) (r j))
    (hR : ∀ j, ∀ u ∈ Icc (l j) (r j), |u| ≤ R j)
    (he : ∀ j, |∫ u, u-z j ∂ν j| ≤ e j) (hv : ∀ j, (∫ u, (u-z j)^2 ∂ν j) ≤ v j)
    (ha : ∀ j, |(ν j).real univ-q j| ≤ a j)
    (htI : Integrable (fun u : ℝ => dllCentroidBudgetGrowth |u|) τ)
    (ht : (∫ u : ℝ, dllCentroidBudgetGrowth |u| ∂τ) ≤ T)
    (hq : ∀ j, 0 ≤ q j) (hqs : ∑ j, q j ≤ 1) {b η : ℝ} (hb : 0 ≤ b)
    (hbudget : physicalCentroidBudget (|β| * (k:ℝ) * K) z R e v a T ≤ b)
    (htarget : (320/259:ℝ)*b ≤ η) (hη : η < 1) :
    (1-η) * physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
        (fun i => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalCentroidWeight q i) (physicalCentroidTime β z) ∧
    physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
        (fun i => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalCentroidWeight q i) (physicalCentroidTime β z) ≤
      (1+η) * physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hη0 : 0 ≤ η := (mul_nonneg (by norm_num : (0:ℝ) ≤ 320/259) hb).trans htarget
  apply physicalLocalPauliDllNodePositiveGap_compare_ckgDamped_of_relativeError
    hn (pauliProductHamiltonian w J) hH hβ _ (physicalCentroidTime β z)
    (fun i => mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le ((physicalCentroidWeight_nonnegative q hq hqs).1 i)) hη0 hη
  intro X
  rw [physicalDllNodeEnergy_scale_weights]
  let Q := Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  let G := physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have hQ0 : 0 ≤ Q := mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le (physicalDllPlainEnergy_nonneg _ hH β _ X)
  have hG0 : 0 ≤ G := physicalCkgDampedEnergy_nonneg _ hH hβ _ X
  have hco : (259/320:ℝ)*Q ≤ G :=
    (physicalPauliProductCkgDamped_singleDllAtom_sandwich hn w J hH hβ K hK0 k hk1 hk hK hsmall X).1
  have hQ : Q ≤ (320/259:ℝ)*G := by linarith only [hco]
  calc
    _ ≤ physicalCentroidBudget (|β| * (k:ℝ)*K) z R e v a T * Q :=
      physicalPauliProduct_centroidRule_error_oneTenth hn w J hH hβ K hK0 k hk1 hk hK hsmall
        τ ν hsplit l r z R q e v a T hz hs hR he hv ha htI ht X
    _ ≤ b*Q := mul_le_mul_of_nonneg_right hbudget hQ0
    _ ≤ b*((320/259:ℝ)*G) := mul_le_mul_of_nonneg_left hQ hb
    _ = ((320/259:ℝ)*b)*G := by ring
    _ ≤ η*G := mul_le_mul_of_nonneg_right htarget hG0

end QuantumAlgorithmResearch.GibbsParentHamiltonian
