import QuantumAlgorithmResearch.GibbsParentHamiltonian.FilteredClockDerivatives
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ClockEnergyLeibniz
import QuantumAlgorithmResearch.GibbsParentHamiltonian.IteratedPauliSourceGradient
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Dimension-independent local time derivatives of the *entire* normalized
filtered DLL form, for every physical input. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def localClockJetCost (x : ℝ) (j : ℕ) : ℝ :=
  (21/10:ℝ)*(97/56:ℝ)*((j+1).factorial:ℝ)*((40/19:ℝ)*x)^j

variable {n : ℕ} {ι : Type*} [Fintype ι]
variable (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
  (hH : (pauliProductHamiltonian w J).IsHermitian)
  {β : ℝ} (hβ : 0<β) (K : ℝ) (hK0 : 0≤K) (k : ℕ) (hk1 : 0<k)
  (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
  (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
  (hs : |β| * (k:ℝ)*K ≤ 1/10)

include hβ hK0 hk1 hk hK hs in
theorem filteredClockJet_norm_le_local_factorial
    (d : ℕ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (u : ℝ) :
    ‖filteredClockJet (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y d u‖ ≤
      localClockJetCost (|β| * (k:ℝ)*K) d *
      ‖filteredClockJet (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y 0 u‖ := by
  let x := |β| * (k:ℝ)*K
  let M := noncommutingPauliLocalModularConstant β K k
  let κ := noncommutingPauliSharpRate β K k
  let B := noncommutingEvenGaussianRatio β κ
  have hx : 0≤x := by dsimp [x]; positivity
  have hr : |β| * (k:ℝ)*K < 2 := by linarith
  obtain ⟨_, he, _⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k
    (hs.trans (by norm_num))
  have hB0 : 0≤B := (noncommutingEvenGaussianRatio_pos β κ he).le
  have hB : B≤21/10 := noncommutingEvenGaussianRatio_le_oneTenth_budget β κ
    (noncommutingPauliSharpRate_nonneg _ _ _) (noncommutingPauliSharpRate_scaled_le_three_tenths β K hK0 k hs)
  have hM0 : 0≤M := zero_le_one.trans (one_le_noncommutingPauliLocalModularConstant β K hK0 k hr)
  have hM : M≤20/19 := by
    change (1-x/2)⁻¹ ≤ 20/19
    have hxx : x≤1/10 := hs
    rw [← one_div, div_le_iff₀ (by linarith : (0:ℝ)<1-x/2)]
    linarith
  have h3 : Real.sqrt 3 ≤ 97/56 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  let C := Real.sqrt 3 * ((d+1).factorial:ℝ) * (2*(k:ℝ)*K*M)^d
  have hC : 0≤C := by dsimp only [C]; positivity
  have h := filteredClockJet_norm_le_of_source w J hH β K hK0 k hk1 hk hK hr he d C hC
    (fun Z => kmsCommutatorVector_iteratedSource_le w J hH β K hK0 k hk1 hk hK hr d Z) Y u
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change |β|^d*C*B ≤ _
  calc
    _ = B*Real.sqrt 3*((d+1).factorial:ℝ)*(2*M*x)^d := by
      dsimp only [C,x]; simp only [mul_pow]; ring
    _ ≤ (21/10:ℝ)*(97/56:ℝ)*((d+1).factorial:ℝ)*((40/19:ℝ)*x)^d := by
      have he' : 2*M*x ≤ (40/19)*x := mul_le_mul_of_nonneg_right (by linarith) hx
      gcongr

/-- Any valid jet costs through d give a same-time relative energy derivative
bound with the exact physical 1/(6n) normalization. -/
theorem physicalDllTimePlainEnergy_deriv_le_of_jet_bound
    (hn : 0<n) (β : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (d : ℕ) (u : ℝ)
    (c : ℕ → ℝ) (hc : ∀ j≤d, 0≤c j)
    (hv : ∀ j≤d,
      ‖filteredClockJet (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
        (thermalUnSandwich (hermGibbs (pauliProductHamiltonian w J) hH β) X) j u‖ ≤ c j *
      ‖filteredClockJet (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
        (thermalUnSandwich (hermGibbs (pauliProductHamiltonian w J) hH β) X) 0 u‖) :
    |iteratedDeriv d (fun t => physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
        (β*t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) u| ≤ clockLeibnizCost c d 0 0 *
      physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  let H := pauliProductHamiltonian w J
  let Y := thermalUnSandwich (hermGibbs H hH β) X
  let V := filteredClockJet H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y
  let scale : ℝ := 1/(6*(n:ℝ))
  have hsc : 0≤scale := by dsimp [scale]; positivity
  have he := clockEnergy_iteratedDeriv_le V (filteredClockJet_hasDerivAt H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y)
    d u ‖V 0 u‖ (norm_nonneg _) c hc hv
  have hid (t : ℝ) : physicalDllTimePlainEnergy H hH β (β*t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      scale*‖V 0 t‖^2 := physicalDllTimePlainEnergy_eq_filteredClockJet_sq hn H hH β X t
  change |iteratedDeriv d (fun t => physicalDllTimePlainEnergy H hH β (β*t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) u| ≤ clockLeibnizCost c d 0 0 * physicalDllTimePlainEnergy H hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  simp only [hid, iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg hsc]
  exact (mul_le_mul_of_nonneg_left he hsc).trans_eq (by ring)

include hβ hK0 hk1 hk hK hs in
/-- All-order bound with fully explicit n-independent cost; no moment,
matrix derivative, gradient or frequency-separation premise. -/
theorem physicalDllTimePlainEnergy_local_iteratedDeriv_bound (hn : 0<n)
    (d : ℕ) (u : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |iteratedDeriv d (fun t => physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
      (β*t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) u| ≤ clockLeibnizCost (localClockJetCost (|β| * (k:ℝ)*K)) d 0 0 *
      physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalDllTimePlainEnergy_deriv_le_of_jet_bound w J hH hn β X d u _
    (fun i _ => by unfold localClockJetCost; positivity)
    (fun i _ => filteredClockJet_norm_le_local_factorial w J hH hβ K hK0 k hk1 hk hK hs i _ u)

#print axioms physicalDllTimePlainEnergy_local_iteratedDeriv_bound

/-- Keep separate the sharp low sources rather than paying a generic (j+1)!
at j=0,1,2. -/
noncomputable def localFourthJetCost (x : ℝ) (d : ℕ) : ℝ :=
  match d with
  | 0 => 1
  | 1 => (63/10:ℝ)*x
  | 2 => (2673/100:ℝ)*x^2
  | j+3 => localClockJetCost x (j+3)

include hβ hK0 hk1 hk hK hs in
theorem filteredClockJet_norm_le_fourCost (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (u : ℝ) (d : ℕ) :
    ‖filteredClockJet (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y d u‖ ≤
      localFourthJetCost (|β| * (k:ℝ)*K) d *
      ‖filteredClockJet (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y 0 u‖ := by
  let x := |β| * (k:ℝ)*K
  let κ := noncommutingPauliSharpRate β K k
  let B := noncommutingEvenGaussianRatio β κ
  have hx : 0≤x := by dsimp [x]; positivity
  have hr : |β| * (k:ℝ)*K < 2 := by linarith
  have hκ : 0≤κ := noncommutingPauliSharpRate_nonneg _ _ _
  obtain ⟨_, he, _⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k (hs.trans (by norm_num))
  have hB0 : 0≤B := (noncommutingEvenGaussianRatio_pos β κ he).le
  have hB : B≤21/10 := noncommutingEvenGaussianRatio_le_oneTenth_budget β κ hκ
    (noncommutingPauliSharpRate_scaled_le_three_tenths β K hK0 k hs)
  have hrate : |β| * κ ≤ 3*x := singleNode_scaled_rate_le_three_x β K hK0 k hs
  match d with
  | 0 => simp only [localFourthJetCost,one_mul,le_refl]
  | 1 =>
    have h := filteredClockJet_norm_le_of_source w J hH β K hK0 k hk1 hk hK hr he 1 κ hκ
      (fun Z => kmsCommutatorVector_firstSource_le_sharp w J hH β K hK0 k hk1 hk hK hr Z) Y u
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change |β|^1*κ*B ≤ (63/10)*x
    rw [pow_one]
    exact (mul_le_mul hrate hB hB0 (by positivity)).trans_eq (by ring)
  | 2 =>
    have HC : 0≤Real.sqrt 2*κ^2 := by positivity
    have h := filteredClockJet_norm_le_of_source w J hH β K hK0 k hk1 hk hK hr he 2
      (Real.sqrt 2*κ^2) HC (fun Z => by
        have ht := kmsCommutatorVector_evolvedSecondSource_le_sharp w J hH β K hK0 k hk1 hk hK hr Z 0
        simpa only [physicalRealTimeEvolution_zero, abs_zero, mul_zero, Real.exp_zero, mul_one,
          secondSourceOperator, hamiltonianCommutatorIterate, κ] using! ht) Y u
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change |β|^2*(Real.sqrt 2*κ^2)*B ≤ (2673/100)*x^2
    have h2 : Real.sqrt 2 ≤ 99/70 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    calc
      _ = Real.sqrt 2*(|β| * κ)^2*B := by ring
      _ ≤ (99/70:ℝ)*(3*x)^2*(21/10) := by gcongr
      _ = _ := by ring
  | j+3 => exact filteredClockJet_norm_le_local_factorial w J hH hβ K hK0 k hk1 hk hK hs (j+3) Y u

/-- Rational fourth-order budget, exact rather than numerically rounded. -/
theorem localFourthJetCost_leibniz_four (x : ℝ) :
    clockLeibnizCost (localFourthJetCost x) 4 0 0 =
      (40719316476627/651605000:ℝ)*x^4 := by
  rw [clockLeibnizCost_four]
  norm_num [localFourthJetCost,localClockJetCost,Nat.factorial]
  ring

include hβ hK0 hk1 hk hK hs in
/-- Fourth derivative budget for the original full noncommuting physical DLL
energy, every input, no external Bohr/derivative/clock hypothesis. -/
theorem physicalDllTimePlainEnergy_fourthDeriv_oneTenth (hn : 0<n)
    (u : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |iteratedDeriv 4 (fun t => physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
        (β*t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) u| ≤ 62500*(|β| * (k:ℝ)*K)^4 *
      physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  let x := |β| * (k:ℝ)*K
  have hx : 0≤x := by dsimp [x]; positivity
  have h := physicalDllTimePlainEnergy_deriv_le_of_jet_bound w J hH hn β X 4 u (localFourthJetCost x)
    (fun j hj => by interval_cases j <;> dsimp [localFourthJetCost,localClockJetCost] <;> positivity)
    (fun j _ => filteredClockJet_norm_le_fourCost w J hH hβ K hK0 k hk1 hk hK hs _ u j)
  rw [localFourthJetCost_leibniz_four] at h
  apply h.trans
  have hE : 0 ≤ physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    rw [physicalDllTimePlainEnergy_eq_filteredClockJet_sq hn]
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (x^2) |>.trans_eq (by ring))) hE

#print axioms physicalDllTimePlainEnergy_fourthDeriv_oneTenth

end QuantumAlgorithmResearch.GibbsParentHamiltonian
