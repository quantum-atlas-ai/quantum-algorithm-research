import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeNodeGaussClock
import QuantumAlgorithmResearch.GibbsParentHamiltonian.LocalClockAnalyticRadius
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalVarianceMatchedClock
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! A three-time complete physical CKG comparison with sixth-order local error. -/
open Set MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private noncomputable def threeGaussTaylorCost : ℝ :=
  (clockJetPrefactor^2/6)*(409/382:ℝ)^2*504*(40/19:ℝ)^6

private theorem threeGauss_rational :
    threeGaussTaylorCost * ((9/29)*threeGaussRadius^6*Real.exp ((3/5)*threeGaussRadius) +
      (8*Real.exp (Real.pi^2/4))*720/(2*Real.pi-3/5)^7) ≤ 73000*(259/320) := by
  have hr := threeGaussRadius_pos.le
  have hrs := threeGaussRadius_sq
  have hr' : threeGaussRadius≤4/5 := by nlinarith
  have hhalf : Real.exp (1/2) ≤ 5/3 := by
    have h : Real.exp (1/2)^2 = Real.exp 1 := by rw [sq,← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9]
  have he : Real.exp ((3/5)*threeGaussRadius)≤2 := by
    have hh : (3/5:ℝ)*threeGaussRadius≤1/2 := by linarith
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
  have htail : (8*Real.exp (Real.pi^2/4))*720/(2*Real.pi-3/5)^7 ≤ (8*13)*720/(142/25:ℝ)^7 := by
    apply div_le_div₀ (by norm_num) (by linarith) (by norm_num) (pow_le_pow_left₀ (by norm_num) hden 7)
  rw [show threeGaussRadius^6=(threeGaussRadius^2)^3 by ring, hrs]
  unfold threeGaussTaylorCost clockJetPrefactor
  linarith only [he,htail]

private theorem gauss_quintic_integrable (f : ℝ → ℝ) :
    Integrable (taylorWithinEval f 5 univ 0) (physicalConvolvedTimeLaw 1) := by
  change Integrable (fun u : ℝ => taylorWithinEval f 5 univ 0 u) _
  simp only [taylor_within_apply, sub_zero, iteratedDerivWithin_univ, smul_eq_mul]
  apply integrable_finsetSum
  intro i _
  exact ((varianceClock_unit_pow_integrable i).const_mul _).mul_const _

private theorem threeGauss_remainder {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (herr : ∀ u : ℝ, |f u - taylorWithinEval f 5 univ 0 u| ≤ B*(|u|^6 * Real.exp ((3/5)*|u|))) :
    |threeGaussRule f - ∫ u, f u ∂physicalConvolvedTimeLaw 1| ≤
      B * ((9/29)*threeGaussRadius^6*Real.exp ((3/5)*threeGaussRadius) +
        (8*Real.exp (Real.pi^2/4))*720/(2*Real.pi-3/5)^7) := by
  let μ := physicalConvolvedTimeLaw 1
  let s := threeGaussRadius
  let P := taylorWithinEval f 5 univ 0
  let R := fun u => f u - P u
  let V := fun u : ℝ => |u|^6 * Real.exp ((3/5)*|u|)
  have hs : 0 < s := threeGaussRadius_pos
  obtain ⟨hVi,hVm⟩ := varianceClock_exp_abs_moment 6 (c:=3/5) (by linarith [Real.pi_gt_d2])
  have hPi : Integrable P μ := gauss_quintic_integrable f
  have hRi : Integrable R μ := by
    refine (hVi.const_mul B).mono' (hf.aestronglyMeasurable.sub hPi.aestronglyMeasurable) ?_
    exact ae_of_all _ (fun u => by simpa only [Real.norm_eq_abs] using herr u)
  have hsum : R + P = f := funext fun u => sub_add_cancel (f u) (P u)
  have hfi : Integrable f μ := hsum ▸ (hRi.add hPi)
  have hI : |∫ u, R u ∂μ| ≤ B*((8*Real.exp (Real.pi^2/4))*720/(2*Real.pi-3/5)^7) := by
    calc
      _ ≤ ∫ u, |R u| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ u, B*V u ∂μ := integral_mono hRi.abs (hVi.const_mul B) herr
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (by simpa only [Nat.factorial, Nat.cast_ofNat] using! hVm) hB
  have h0 : R 0 = 0 := by
    change f 0 - taylorWithinEval f 5 univ 0 0 = 0
    simp
  have hp : |R s| ≤ B*(s^6*Real.exp ((3/5)*s)) := by simpa only [abs_of_pos hs] using herr s
  have hm : |R (-s)| ≤ B*(s^6*Real.exp ((3/5)*s)) := by simpa only [abs_neg,abs_of_pos hs] using herr (-s)
  have hQ : |threeGaussRule R| ≤ B*((9/29)*s^6*Real.exp ((3/5)*s)) := by
    change |(20/29)*R 0+(9/58)*(R s + R (-s))| ≤ _
    rw [h0,mul_zero,zero_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<9/58)]
    linarith only [hp,hm,abs_add_le (R s) (R (-s))]
  have hlin : threeGaussRule f - ∫ u, f u ∂μ = threeGaussRule R - ∫ u, R u ∂μ := by
    have hP := threeGaussRule_taylor_five f
    change threeGaussRule P = ∫ u,P u ∂μ at hP
    have hi : (∫ u,R u ∂μ) = (∫ u,f u ∂μ) - ∫ u,P u ∂μ := integral_sub hfi hPi
    rw [hi,←hP]
    unfold threeGaussRule
    dsimp only [R]; ring
  rw [hlin]
  exact (abs_sub _ _).trans ((add_le_add hQ hI).trans_eq (by ring))

noncomputable def threeGaussDllWeights (i : Fin 3) : ℝ := Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*threeGaussWeight i
noncomputable def threeGaussDllTimes (β : ℝ) (i : Fin 3) : ℝ := β*threeGaussNode i

variable {n : ℕ} {ι : Type*} [Fintype ι]
variable (hn : 0<n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
  (hH : (pauliProductHamiltonian w J).IsHermitian) {β : ℝ} (hβ : 0<β)
  (K : ℝ) (hK0 : 0≤K) (k : ℕ) (hk1 : 0<k)
  (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
  (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
  (hs : |β| * (k:ℝ)*K ≤ 1/10)

include hn hβ hK0 hk1 hk hK hs in
/-- Three strictly positive weights and all complex inputs. The order-six
constant is sufficient, not optimized, and is independent of system size. -/
theorem physicalPauliProduct_threeGauss_relative_sixth (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        threeGaussDllWeights (threeGaussDllTimes β) X -
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (73000*(|β| * (k:ℝ)*K)^6)*
        physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  let H := pauliProductHamiltonian w J
  let A := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n
  let x := |β| * (k:ℝ)*K
  let E := physicalDllPlainEnergy H hH β A X
  let f := fun u : ℝ => physicalDllTimePlainEnergy H hH β (β*u) A X
  let B := threeGaussTaylorCost*(x^6*E)
  have hE : 0≤E := physicalDllPlainEnergy_nonneg _ hH β _ X
  have hcst : 0≤threeGaussTaylorCost := by norm_num [threeGaussTaylorCost,clockJetPrefactor]
  have hB : 0≤B := mul_nonneg hcst (by positivity)
  have herr (u : ℝ) : |f u - taylorWithinEval f 5 univ 0 u| ≤ B*(|u|^6*Real.exp ((3/5)*|u|)) := by
    have hh := physicalDllTimePlainEnergy_taylor_bound_oneTenth w J hH hβ K hK0 k hk1 hk hK hs hn 5 0 u X
    change |f (0+u)-taylorWithinEval f 5 univ 0 (0+u)| ≤ _ at hh
    rw [zero_add] at hh
    apply hh.trans_eq
    simp only [clockTaylorFactor,abs_zero,zero_add,dllCentroidBudgetGrowth,B,threeGaussTaylorCost,x,E,H,A]
    norm_num; ring
  have hh := threeGauss_remainder (f:=f) (contDiff_physicalDllTimePlainEnergy_scaled 4 H hH β A X).continuous hB herr
  have hq : |threeGaussRule f- ∫ u,f u ∂physicalConvolvedTimeLaw 1| ≤
      (73000*(259/320))*(x^6*E) := hh.trans (by
    calc
      _ = (threeGaussTaylorCost * ((9/29)*threeGaussRadius^6*Real.exp ((3/5)*threeGaussRadius) +
        (8*Real.exp (Real.pi^2/4))*720/(2*Real.pi-3/5)^7))*(x^6*E) := by dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right threeGauss_rational (by positivity))
  have hnE : physicalDllNodeEnergy H hH β A threeGaussDllWeights (threeGaussDllTimes β) X =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*threeGaussRule f := by
    simp only [physicalDllNodeEnergy,threeGaussDllWeights,threeGaussDllTimes,f,threeGaussRule_eq_sum,
      Finset.mul_sum,mul_assoc]
  have hG : physicalCkgDampedEnergy H hH β A X = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*(∫ u, f u ∂physicalConvolvedTimeLaw 1) := by
    rw [physicalCkgDampedEnergy_eq_convolvedTimeLaw H hH hβ,physicalConvolvedTimeLaw_eq_unit hβ]
  have hsand := (physicalPauliProductCkgDamped_singleDllAtom_sandwich hn w J hH hβ K hK0 k hk1 hk hK hs X).1
  change (259/320:ℝ)*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*E)≤physicalCkgDampedEnergy H hH β A X at hsand
  change |physicalDllNodeEnergy H hH β A threeGaussDllWeights (threeGaussDllTimes β) X -
    physicalCkgDampedEnergy H hH β A X|≤(73000*x^6)*physicalCkgDampedEnergy H hH β A X
  rw [hnE,hG,← mul_sub,abs_mul,abs_of_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos]
  apply (mul_le_mul_of_nonneg_left hq Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le).trans
  rw [← hG]
  calc
    _ = (73000*x^6)*((259/320:ℝ)*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*E)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsand (by positivity)

include hn hβ hK0 hk1 hk hK hs in
theorem physicalPauliProduct_threeGauss_positiveGap_sixth :
    let G := physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β
    let Q := physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
      threeGaussDllWeights (threeGaussDllTimes β)
    let η := 73000*(|β| * (k:ℝ)*K)^6
    (1-η)*G ≤ Q ∧ Q ≤ (1+η)*G := by
  have hx : 0≤|β| * (k:ℝ)*K := by positivity
  have h := pow_le_pow_left₀ hx hs 6
  apply physicalLocalPauliDllNodePositiveGap_compare_ckgDamped_of_relativeError hn _ hH hβ
    threeGaussDllWeights (threeGaussDllTimes β)
    (fun i => mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le (threeGaussWeight_probability.1 i).le)
    (by positivity) (by norm_num at h; linarith)
  exact physicalPauliProduct_threeGauss_relative_sixth hn w J hH hβ K hK0 k hk1 hk hK hs

#print axioms physicalPauliProduct_threeGauss_positiveGap_sixth
end QuantumAlgorithmResearch.GibbsParentHamiltonian
