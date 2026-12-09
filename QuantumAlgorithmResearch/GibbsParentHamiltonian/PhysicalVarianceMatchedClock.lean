import QuantumAlgorithmResearch.GibbsParentHamiltonian.VarianceMatchedClockRemainder
import QuantumAlgorithmResearch.GibbsParentHamiltonian.LocalClockEnergyDerivatives
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCentroidMomentBudget
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ConvolvedDllNodeComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ConvolvedClockScale
import QuantumAlgorithmResearch.GibbsParentHamiltonian.OneAtomGaussianComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! # Two positive unit-clock samples for the original damped physical CKG parent
The number of time samples and the error constant are independent of system size.
The Gaussian DLL proposal is unchanged. The two weights sum to the actual parent
normalization; no second clock or proposal sampling cost is implicit here. -/

open Set MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The exponential density budget suffices for a fully internal rational constant. -/
theorem varianceClock_twoTime_rational_budget :
    (62500*(409/382:ℝ)^2/24)*(varianceClockRadius^4*Real.exp ((3/5)*varianceClockRadius) +
      (8*Real.exp (Real.pi^2/4))*24/(2*Real.pi-3/5)^5) ≤ 1820*(259/320) := by
  have hr := varianceClockRadius_pos.le
  have hrs := varianceClockRadius_sq
  have hr' : varianceClockRadius≤1/2 := by nlinarith
  have hhalf : Real.exp (1/2) ≤ 5/3 := by
    have h : Real.exp (1/2)^2 = Real.exp 1 := by rw [sq,← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9]
  have he : Real.exp ((3/5)*varianceClockRadius)≤2 := by
    have hh : (3/5:ℝ)*varianceClockRadius≤1/2 := by linarith
    linarith only [(Real.exp_le_exp.mpr hh),hhalf]
  have heπ : Real.exp (Real.pi^2/4)≤13 := by
    have hπ : Real.pi^2/4 ≤ 5/2 := by
      nlinarith only [Real.pi_lt_d2,Real.pi_pos,sq_nonneg (3.15-Real.pi),
        mul_nonneg (sub_nonneg.mpr Real.pi_lt_d2.le) (show 0≤3.15+Real.pi by positivity)]
    have hn : Real.exp (5/2)=Real.exp (1/2)^5 := by
      convert Real.exp_nat_mul (1/2) 5 using 1; norm_num
    have hh := pow_le_pow_left₀ (Real.exp_pos _).le hhalf 5
    have hp := Real.exp_le_exp.mpr hπ
    rw [hn] at hp
    norm_num at hh
    linarith
  have hden : (142/25:ℝ) ≤ 2*Real.pi-3/5 := by linarith [Real.pi_gt_d2]
  have htail : (8*Real.exp (Real.pi^2/4))*24/(2*Real.pi-3/5)^5 ≤ (8*13)*24/(142/25:ℝ)^5 := by
    apply div_le_div₀ (by norm_num) (by linarith) (by norm_num) (pow_le_pow_left₀ (by norm_num) hden 5)
  have hpow : varianceClockRadius^4 = 9/256 := by calc
    _ = (varianceClockRadius^2)^2 := by ring
    _ = _ := by rw [hrs]; norm_num
  rw [hpow]
  linarith only [he,htail]

noncomputable def varianceDllWeight (_ : Bool) : ℝ := Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/2
noncomputable def varianceDllTime (β : ℝ) (side : Bool) : ℝ :=
  β * (if side then varianceClockRadius else -varianceClockRadius)

variable {n : ℕ} {ι : Type*} [Fintype ι]
variable (hn : 0<n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
  (hH : (pauliProductHamiltonian w J).IsHermitian) {β : ℝ} (hβ : 0<β)
  (K : ℝ) (hK0 : 0≤K) (k : ℕ) (hk1 : 0<k)
  (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
  (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
  (hs : |β| * (k:ℝ)*K ≤ 1/10)

include hn hβ hK0 hk1 hk hK hs in
/-- All complex inputs, arbitrary permitted geometry and no spectral input. -/
theorem physicalPauliProduct_varianceDll_relative_fourth
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        varianceDllWeight (varianceDllTime β) X -
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (1820*(|β| *(k:ℝ)*K)^4)*
        physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  let H := pauliProductHamiltonian w J
  let A := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n
  let x := |β| *(k:ℝ)*K
  let E := physicalDllPlainEnergy H hH β A X
  let f := fun u : ℝ => physicalDllTimePlainEnergy H hH β (β*u) A X
  let B := 62500*(409/382:ℝ)^2*(x^4*E)
  have hE : 0≤E := physicalDllPlainEnergy_nonneg _ hH β _ X
  have hB : 0≤B := by dsimp only [B]; positivity
  have h4 (u : ℝ) : |iteratedDeriv 4 f u|≤B*Real.exp ((3/5)*|u|) := by
    have hd := physicalDllTimePlainEnergy_fourthDeriv_oneTenth w J hH hβ K hK0 k hk1 hk hK hs hn u X
    have hg := physicalDllTimePlainEnergy_centroid_budget_growth hn w J hH β K hK0 k hk1 hk hK hs u |u| le_rfl X
    change |iteratedDeriv 4 f u| ≤ 62500*x^4*f u at hd
    change f u ≤ dllCentroidBudgetGrowth |u| *E at hg
    exact hd.trans ((mul_le_mul_of_nonneg_left hg (by positivity : 0≤62500*x^4)).trans_eq (by
      dsimp only [dllCentroidBudgetGrowth,B]; ring))
  have hc := varianceClock_twoTime_growth_error (f:=f) (contDiff_physicalDllTimePlainEnergy_scaled 4 H hH β A X)
    (c:=3/5) (by norm_num) (by linarith [Real.pi_gt_d2]) hB h4
  have hc' : |(f varianceClockRadius+f (-varianceClockRadius))/2 -
      ∫ u, f u ∂physicalConvolvedTimeLaw 1| ≤ (1820*(259/320))*(x^4*E) := by
    apply hc.trans
    calc
      _ = ((62500*(409/382:ℝ)^2/24)*(varianceClockRadius^4*Real.exp ((3/5)*varianceClockRadius) +
        (8*Real.exp (Real.pi^2/4))*24/(2*Real.pi-3/5)^5))*(x^4*E) := by dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right varianceClock_twoTime_rational_budget (by positivity)
  have hnE : physicalDllNodeEnergy H hH β A varianceDllWeight (varianceDllTime β) X =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*((f varianceClockRadius+f (-varianceClockRadius))/2) := by
    simp [physicalDllNodeEnergy,varianceDllWeight,varianceDllTime,f]; ring
  have hG : physicalCkgDampedEnergy H hH β A X = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*(∫ u, f u ∂physicalConvolvedTimeLaw 1) := by
    rw [physicalCkgDampedEnergy_eq_convolvedTimeLaw H hH hβ,physicalConvolvedTimeLaw_eq_unit hβ]
  have hsand := (physicalPauliProductCkgDamped_singleDllAtom_sandwich hn w J hH hβ K hK0 k hk1 hk hK hs X).1
  change (259/320:ℝ)*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*E)≤physicalCkgDampedEnergy H hH β A X at hsand
  change |physicalDllNodeEnergy H hH β A varianceDllWeight (varianceDllTime β) X -
    physicalCkgDampedEnergy H hH β A X|≤(1820*x^4)*physicalCkgDampedEnergy H hH β A X
  rw [hnE,hG,← mul_sub,abs_mul,abs_of_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos]
  apply (mul_le_mul_of_nonneg_left hc' Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le).trans
  rw [← hG]
  calc
    _ = (1820*x^4)*((259/320:ℝ)*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*E)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsand (by positivity)

include hn hβ hK0 hk1 hk hK hs in
/-- The actual two-sided smallest positive spectral gap; the common Gibbs
line follows inside the energy-to-gap comparison. -/
theorem physicalPauliProduct_varianceDll_positiveGap_fourth :
    let G := physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β
    let Q := physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
      varianceDllWeight (varianceDllTime β)
    let η := 1820*(|β| *(k:ℝ)*K)^4
    (1-η)*G ≤ Q ∧ Q ≤ (1+η)*G := by
  have hx : 0≤|β| *(k:ℝ)*K := by positivity
  have h := pow_le_pow_left₀ hx hs 4
  apply physicalLocalPauliDllNodePositiveGap_compare_ckgDamped_of_relativeError hn _ hH hβ
    varianceDllWeight (varianceDllTime β) (fun _ => div_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le (by norm_num))
    (by positivity) (by norm_num at h; linarith)
  exact physicalPauliProduct_varianceDll_relative_fourth hn w J hH hβ K hK0 k hk1 hk hK hs

#print axioms physicalPauliProduct_varianceDll_positiveGap_fourth

end QuantumAlgorithmResearch.GibbsParentHamiltonian
