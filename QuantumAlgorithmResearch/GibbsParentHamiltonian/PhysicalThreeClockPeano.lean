import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalThreeGaussClock
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeClockPhysicalDerivative
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeClockTiltedComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! The three actual times and their original CKG mass give a sixth-order
relative form and spectral-gap bound, including the exact Gibbs kernel. The
31524900 derivative estimate and the signed Hermite quadrature certificate
are both proved internally, so no scalar bound is an external premise. -/

open Set MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι : Type*} [Fintype ι]
variable (hn : 0<n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
  (hH : (pauliProductHamiltonian w J).IsHermitian) {β : ℝ} (hβ : 0<β)
  (K : ℝ) (hK0 : 0≤K) (k : ℕ) (hk1 : 0<k)
  (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
  (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
  (hs : |β| * (k:ℝ)*K ≤ 1/10)

include hn hβ hK0 hk1 hk hK hs in
/-- All complex inputs, arbitrary permitted geometry and no spectral input. -/
theorem physicalPauliProduct_threeGauss_relative_sixth_sharpBudget
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        threeGaussDllWeights (threeGaussDllTimes β) X -
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (4273*(|β| *(k:ℝ)*K)^6)*
        physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  let H := pauliProductHamiltonian w J
  let A := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n
  let x := |β| *(k:ℝ)*K
  let E := physicalDllPlainEnergy H hH β A X
  let f := fun u : ℝ => physicalDllTimePlainEnergy H hH β (β*u) A X
  let B := 31524900*(409/382:ℝ)^2*(x^6*E)
  have hE : 0≤E := physicalDllPlainEnergy_nonneg _ hH β _ X
  have hB : 0≤B := by dsimp only [B]; positivity
  have h4 (u : ℝ) : |iteratedDeriv 6 f u|≤B*Real.exp ((3/5)*|u|) := by
    have hd := physicalDllTimePlainEnergy_sixthDeriv_sharpBudget w J hH hβ K hK0 k hk1 hk hK hs hn u X
    have hg := physicalDllTimePlainEnergy_centroid_budget_growth hn w J hH β K hK0 k hk1 hk hK hs u |u| le_rfl X
    change |iteratedDeriv 6 f u| ≤ 31524900*x^6*f u at hd
    change f u ≤ dllCentroidBudgetGrowth |u| *E at hg
    exact hd.trans ((mul_le_mul_of_nonneg_left hg (by positivity : 0≤31524900*x^6)).trans_eq (by
      dsimp only [dllCentroidBudgetGrowth,B]; ring))
  have hfi : Integrable f (physicalConvolvedTimeLaw 1) := by
    have hm := (varianceClock_exp_abs_moment 0 (c:=3/5) (by linarith [Real.pi_gt_d2])).1
    simp only [pow_zero,one_mul] at hm
    apply (hm.const_mul ((409/382:ℝ)^2*E)).mono' (contDiff_physicalDllTimePlainEnergy_scaled 6 H hH β A X).continuous.aestronglyMeasurable
    filter_upwards [] with u
    have hh : 0≤f u := by
      dsimp only [f,A]; rw [physicalDllTimePlainEnergy_eq_filteredClockJet_sq hn]; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg hh]
    have hg := physicalDllTimePlainEnergy_centroid_budget_growth hn w J hH β K hK0 k hk1 hk hK hs u |u| le_rfl X
    change f u ≤ dllCentroidBudgetGrowth |u| *E at hg
    exact hg.trans_eq (by unfold dllCentroidBudgetGrowth; ring)
  have hc := threeGaussDefect_threeFifths
    (contDiff_physicalDllTimePlainEnergy_scaled 6 H hH β A X) hfi hB h4
  have hc' : |threeGaussRule f -
      ∫ u, f u ∂physicalConvolvedTimeLaw 1| ≤ (4273*(259/320))*(x^6*E) := by
    rw [abs_sub_comm]
    apply hc.trans
    have h := mul_le_mul_of_nonneg_right threeClockPeano_rational_budget
      (show 0 ≤ (259/320:ℝ)*(x^6*E) by positivity)
    dsimp only [B]
    linarith only [h]
  have hnE : physicalDllNodeEnergy H hH β A threeGaussDllWeights (threeGaussDllTimes β) X =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*(threeGaussRule f) := by
    simp only [physicalDllNodeEnergy,threeGaussDllWeights,threeGaussDllTimes,f,threeGaussRule_eq_sum,
      Finset.mul_sum,mul_assoc]
  have hG : physicalCkgDampedEnergy H hH β A X = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*(∫ u, f u ∂physicalConvolvedTimeLaw 1) := by
    rw [physicalCkgDampedEnergy_eq_convolvedTimeLaw H hH hβ,physicalConvolvedTimeLaw_eq_unit hβ]
  have hsand := (physicalPauliProductCkgDamped_singleDllAtom_sandwich hn w J hH hβ K hK0 k hk1 hk hK hs X).1
  change (259/320:ℝ)*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*E)≤physicalCkgDampedEnergy H hH β A X at hsand
  change |physicalDllNodeEnergy H hH β A threeGaussDllWeights (threeGaussDllTimes β) X -
    physicalCkgDampedEnergy H hH β A X|≤(4273*x^6)*physicalCkgDampedEnergy H hH β A X
  rw [hnE,hG,← mul_sub,abs_mul,abs_of_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos]
  apply (mul_le_mul_of_nonneg_left hc' Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le).trans
  rw [← hG]
  calc
    _ = (4273*x^6)*((259/320:ℝ)*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*E)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsand (by positivity)

include hn hβ hK0 hk1 hk hK hs in
/-- The actual two-sided smallest positive spectral gap; the common Gibbs
line follows inside the energy-to-gap comparison. -/
theorem physicalPauliProduct_threeGauss_positiveGap_sixth_sharpBudget :
    let G := physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β
    let Q := physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
      threeGaussDllWeights (threeGaussDllTimes β)
    let η := 4273*(|β| *(k:ℝ)*K)^6
    (1-η)*G ≤ Q ∧ Q ≤ (1+η)*G := by
  have hx : 0≤|β| *(k:ℝ)*K := by positivity
  have h := pow_le_pow_left₀ hx hs 6
  apply physicalLocalPauliDllNodePositiveGap_compare_ckgDamped_of_relativeError hn _ hH hβ
    threeGaussDllWeights (threeGaussDllTimes β) (fun i => mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le (threeGaussWeight_probability.1 i).le)
    (by positivity) (by norm_num at h; linarith)
  exact physicalPauliProduct_threeGauss_relative_sixth_sharpBudget hn w J hH hβ K hK0 k hk1 hk hK hs

include hn hβ hK0 hk1 hk hK hs in
/-- Explicit kernel statement, including inputs with zero continuous energy. -/
theorem physicalPauliProduct_threeGauss_zero_iff (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        threeGaussDllWeights (threeGaussDllTimes β) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian w J) hH β) := by
  have h := physicalPauliProduct_threeGauss_relative_sixth_sharpBudget hn w J hH hβ K hK0 k hk1 hk hK hs X
  have hx : 0≤|β| * (k:ℝ)*K := by positivity
  have heta : 4273*(|β| * (k:ℝ)*K)^6 < 1 := by
    have hpow := pow_le_pow_left₀ hx hs 6
    norm_num at hpow
    linarith
  rw [← physicalLocalPauliCkgDampedEnergy_eq_zero_iff hn _ hH hβ X]
  constructor
  · intro hz
    have hl := (energy_two_sided_of_abs_sub h).1
    rw [hz] at hl
    exact le_antisymm (nonpos_of_mul_nonpos_right hl (sub_pos.mpr heta))
      (physicalCkgDampedEnergy_nonneg _ hH hβ _ X)
  · intro hz
    rw [hz,sub_zero,mul_zero,abs_nonpos_iff] at h
    exact h

#print axioms physicalPauliProduct_threeGauss_positiveGap_sixth_sharpBudget

end QuantumAlgorithmResearch.GibbsParentHamiltonian
