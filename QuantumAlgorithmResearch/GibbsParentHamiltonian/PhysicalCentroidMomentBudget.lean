import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCentroidCurvature
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalSourceSlope
import QuantumAlgorithmResearch.GibbsParentHamiltonian.CentroidRuleAssembly
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! # Actual compact-cell moment charges for the original Pauli model
The slope is charged at the chosen node and curvature at the furthest edge.
Both bounds are in zero-time plain DLL energy units. -/
open Set MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The compact-cell growth factor used in the rational certificate. -/
noncomputable def dllCentroidBudgetGrowth (R : ℝ) : ℝ :=
  (409/382:ℝ)^2 * Real.exp ((3/5:ℝ)*R)

/-- Pointwise growth in terms of the radius of a dimensionless cell. -/
theorem physicalDllTimePlainEnergy_centroid_budget_growth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β : ℝ) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (u R : ℝ) (hu : |u| ≤ R) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
        (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      dllCentroidBudgetGrowth R *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  let κ := noncommutingPauliSharpRate β K k
  let η := etaCentered β κ
  have hκ : 0 ≤ κ := noncommutingPauliSharpRate_nonneg β K k
  have ha := noncommutingPauliSharpRate_scaled_le_three_tenths β K hK0 k hsmall
  have he : η ≤ 27/791 := etaCentered_le_oneTenth_budget β κ hκ ha
  have he0 : 0 ≤ η := etaCentered_nonneg β κ
  have hd : 0 < 1-η := by linarith
  have hr : (1+η)/(1-η) ≤ (409/382:ℝ) := (div_le_iff₀ hd).mpr (by linarith)
  have hr2 := pow_le_pow_left₀ (div_nonneg (by linarith : 0 ≤ 1+η) hd.le) hr 2
  have hrate : 2*κ*|β*u| ≤ (3/5:ℝ)*R := by
    rw [abs_mul]
    calc
      _ = (2*(|β| * κ))*|u| := by ring
      _ ≤ (3/5:ℝ)*|u| := mul_le_mul_of_nonneg_right (by linarith only [ha]) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by norm_num)
  have p := physicalDllTimePlainEnergy_le_noncommuting_centered hn w J hH β K hK0 k hk1 hk hK
    (hsmall.trans_lt (by norm_num)) (by change η < 1; linarith) (β*u) X
  apply p.trans
  apply mul_le_mul_of_nonneg_right _ (physicalDllPlainEnergy_nonneg _ hH β _ X)
  exact mul_le_mul hr2 (Real.exp_le_exp.mpr hrate) (Real.exp_pos _).le (sq_nonneg _)

/-- Actual physical cell error with a rounded node. Only scalar first and second
moments of the positive law remain, and both inputs are unnormalized. -/
theorem physicalDllTimePlainEnergy_cell_moment_budget_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) {μ : Measure ℝ} [IsFiniteMeasure μ]
    {l r z R e v : ℝ} (hz : z ∈ Icc l r) (hs : ∀ᵐ u ∂μ, u ∈ Icc l r)
    (hR : ∀ u ∈ Icc l r, |u| ≤ R)
    (he : |∫ u, u-z ∂μ| ≤ e) (hv : (∫ u, (u-z)^2 ∂μ) ≤ v) :
    let f := fun u : ℝ => physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
      (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
    let x := |β| * (k : ℝ) * K
    let E := physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
    |(∫ u, f u ∂μ)-μ.real univ*f z| ≤
      ((63/5:ℝ)*x*(dllCentroidBudgetGrowth |z| * E))*e +
      (134*x^2*(dllCentroidBudgetGrowth R * E)/2)*v := by
  dsimp only
  have hder := abs_deriv_physicalDllTimePlainEnergy_scaled_le_scale_oneTenth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall z X
  have hg := physicalDllTimePlainEnergy_centroid_budget_growth
    hn w J hH β K hK0 k hk1 hk hK hsmall z |z| le_rfl X
  have hcur (u : ℝ) (hu : u ∈ Icc l r) :=
    (physicalDllTimePlainEnergy_curvature_scaled_oneTenth hn w J hH hβ K hK0 k hk1 hk hK hsmall u X).trans
      (mul_le_mul_of_nonneg_left (physicalDllTimePlainEnergy_centroid_budget_growth
        hn w J hH β K hK0 k hk1 hk hK hsmall u R (hR u hu) X) (by positivity))
  apply (centroidCell_integral_moments
    (contDiff_two_physicalDllTimePlainEnergy_scaled _ hH β _ X) hz hs hcur he hv).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_right _ ((abs_nonneg _).trans he)
  exact hder.trans (mul_le_mul_of_nonneg_left hg (by positivity))

end QuantumAlgorithmResearch.GibbsParentHamiltonian
