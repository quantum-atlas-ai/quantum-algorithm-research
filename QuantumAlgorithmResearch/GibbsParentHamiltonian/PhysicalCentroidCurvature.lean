import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalSourceSmooth
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalSourceCentered
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianFrameCurvatureCoefficient
import QuantumAlgorithmResearch.GibbsParentHamiltonian.CenteredDifferenceCurvature
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SingleNodeQuadraticScalars
import QuantumAlgorithmResearch.GibbsParentHamiltonian.CentroidCellRemainder
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! # Physical curvature of the dimensionless DLL parent-time integrand

The smooth source and the translated two-sided time increments are proved on
the original full operator space. The derivative is recovered from reflected
Taylor quotients. No pointwise derivative of an inequality is taken. -/

open Filter Set MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped Topology BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Coefficient of the actual scaled time increment, before any rational cap. -/
theorem noncommutingEvenTimeError_scaled_div_sq_tendsto (β κ : ℝ) :
    Tendsto (fun h : ℝ => noncommutingEvenTimeError β κ (β*h)/h^2) (𝓝[>] 0)
      (𝓝 ((|β| * κ)^2 * ((noncommutingEvenGaussianRatio β κ)^2 +
        Real.sqrt 2 * noncommutingEvenGaussianRatio β κ))) := by
  apply (gaussianFrame_even_coefficient_tendsto (noncommutingEvenGaussianRatio β κ)
    (|β| * κ)).congr'
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  filter_upwards [hp] with h hh
  simp only [noncommutingEvenTimeError, abs_mul, abs_of_pos hh]
  rw [show κ*(|β| * h) = (|β| * κ)*h by ring]

/-- True dimensionless source curvature at each center, paid by its value there. -/
theorem physicalDllTimePlainEnergy_curvature_scaled_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (u : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |iteratedDeriv 2 (fun t : ℝ => physicalDllTimePlainEnergy
        (pauliProductHamiltonian w J) hH β (β*t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) u| ≤
      134*(|β| * (k:ℝ)*K)^2 * physicalDllTimePlainEnergy
        (pauliProductHamiltonian w J) hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ)<1) (one_lt_localPauliDimension hn))
  let f := fun t : ℝ => physicalDllTimePlainEnergy (pauliProductHamiltonian w J)
    hH β (β*t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  let κ := noncommutingPauliSharpRate β K k
  let a := |β| * κ
  let B := noncommutingEvenGaussianRatio β κ
  have hf : ContDiff ℝ 2 f := contDiff_two_physicalDllTimePlainEnergy_scaled _ hH β _ X
  have hnneg : 0 ≤ f u := by
    dsimp only [f]; rw [physicalDllTimePlainEnergy_eq_evolved]
    exact physicalDllPlainEnergy_nonneg _ hH β _ _
  have hh := (noncommutingEvenTimeError_scaled_div_sq_tendsto β κ).mul
    (tendsto_const_nhds (x := f u))
  have hcur : |iteratedDeriv 2 f u| ≤ 2*((a^2*(B^2+Real.sqrt 2*B))*f u) := by
    apply centeredDifference_curvature_le_limit f hf u _ _ hh
    have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    filter_upwards [hp] with h hh
    have he := physicalDllTimePlainEnergy_centered_deviation_scaled_oneTenth
      hn w J hH hβ K hK0 k hk1 hk hK hsmall u h X
    change |(f (u+h)+f (u-h))/2-f u| ≤
      (noncommutingEvenTimeError β κ (β*h)/h^2 * f u)*h^2
    rw [show (noncommutingEvenTimeError β κ (β*h)/h^2 * f u)*h^2 =
      noncommutingEvenTimeError β κ (β*h)*f u by field_simp [ne_of_gt hh]]
    exact he
  obtain ⟨_, heta, _⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k
    (hsmall.trans (by norm_num))
  have hκ := noncommutingPauliSharpRate_nonneg β K k
  have h := gaussianFrame_curvature_coefficient_le_134_xsq B a _
    (noncommutingEvenGaussianRatio_pos β κ heta).le
    (noncommutingEvenGaussianRatio_le_oneTenth_budget β κ hκ
      (noncommutingPauliSharpRate_scaled_le_three_tenths β K hK0 k hsmall))
    (mul_nonneg (abs_nonneg β) hκ) (singleNode_scaled_rate_le_three_x β K hK0 k hsmall)
  exact hcur.trans ((by ring : 2*((a^2*(B^2+Real.sqrt 2*B))*f u) =
    (2*a^2*(B^2+Real.sqrt 2*B))*f u).le.trans (mul_le_mul_of_nonneg_right h hnneg))

/-- Dimensionless growth bound on an interval with maximum absolute radius R. -/
noncomputable def dllCentroidGrowth (β K : ℝ) (k : ℕ) (R : ℝ) : ℝ :=
  let κ := noncommutingPauliSharpRate β K k
  let η := etaCentered β κ
  ((1+η)/(1-η))^2 * Real.exp (2*(|β| * κ)*R)

/-- A true-centroid cell pays only physical parameters and its second-order width.
The Gaussian proposal remains continuous. The measure here can be any finite positive cell. -/
theorem physicalDllTimePlainEnergy_centroid_cell_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) {μ : Measure ℝ} [IsFiniteMeasure μ]
    {l r z : ℝ} (hz : z ∈ Icc l r) (hs : ∀ᵐ u ∂μ, u ∈ Icc l r)
    (hcent : ∫ u, u-z ∂μ = 0) :
    let f := fun t : ℝ => physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
      (β*t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
    let Q := physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
    |(∫ u, f u ∂μ) - μ.real univ * f z| ≤
      μ.real univ * (134*(|β| * (k:ℝ)*K)^2 * (dllCentroidGrowth β K k (max |l| |r|)*Q)) *
        (r-l)^2/8 := by
  dsimp only
  obtain ⟨hrad, heta, _⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k
    (hsmall.trans (by norm_num))
  have hκ := noncommutingPauliSharpRate_nonneg β K k
  have hE := physicalDllPlainEnergy_nonneg (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  apply centroidCell_integral_exact
    (contDiff_two_physicalDllTimePlainEnergy_scaled _ hH β _ X) hz hs
  · unfold dllCentroidGrowth
    positivity
  · intro u hu
    apply (physicalDllTimePlainEnergy_curvature_scaled_oneTenth
      hn w J hH hβ K hK0 k hk1 hk hK hsmall u X).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (physicalDllTimePlainEnergy_le_noncommuting_centered
      hn w J hH β K hK0 k hk1 hk hK hrad heta (β*u) X).trans
    apply mul_le_mul_of_nonneg_right _ hE
    unfold dllCentroidGrowth
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    have hu' : |u| ≤ max |l| |r| := abs_le.mpr
      ⟨by linarith [hu.1, neg_le_abs l, le_max_left |l| |r|],
       hu.2.trans ((le_abs_self r).trans (le_max_right |l| |r|))⟩
    rw [abs_mul]
    calc
      _ = (2*(|β| * noncommutingPauliSharpRate β K k))*|u| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu' (by positivity)
  · exact hcent

end QuantumAlgorithmResearch.GibbsParentHamiltonian
