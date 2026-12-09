import QuantumAlgorithmResearch.GibbsParentHamiltonian.LocalClockEnergyDerivatives
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalThreeGaussClock
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli

/-! Keep the local x factor in the exact first-source rate. The slightly
sharper linear coefficient is used in the sixth derivative budget. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private noncomputable def jet6Cost (x : ℝ) (j : ℕ) :=
  if j=1 then (629/100:ℝ)*x else localFourthJetCost x j

private theorem jet6_leibniz (c : ℕ → ℝ) :
    clockLeibnizCost c 6 0 0 =
      2*c 0*c 6 + 12*c 1*c 5 + 30*c 2*c 4 + 20*(c 3)^2 := by
  simp only [clockLeibnizCost,Nat.reduceAdd]
  ring

private theorem jet6_scalar (x : ℝ) : clockLeibnizCost (jet6Cost x) 6 0 0 ≤ 31524900*x^6 := by
  rw [jet6_leibniz]
  norm_num [jet6Cost,localFourthJetCost,localClockJetCost,Nat.factorial]
  nlinarith only [show 0 ≤ x^6 by positivity]

private theorem scaled_rate_299 (β K : ℝ) (hK : 0≤K) (k : ℕ) (hs : |β| * (k:ℝ)*K ≤ 1/10) :
    |β| * noncommutingPauliSharpRate β K k ≤ (299/100)*(|β| * (k:ℝ)*K) := by
  have hrad : |β| * (k:ℝ)*K < 2 := by linarith
  have hx : 0 ≤ |β| * (k:ℝ)*K := by positivity
  have hd : 0 < 1-|β| * (k:ℝ)*K/2 := by linarith
  have h2 : Real.sqrt 2 ≤ (99/70:ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hnum := mul_le_mul_of_nonneg_right
    (show 2*Real.sqrt 2 ≤ (299/100)*(1-|β| * (k:ℝ)*K/2) by linarith) hx
  unfold noncommutingPauliSharpRate
  rw [noncommutingSharpGradientRate_eq β K hK k hrad]
  unfold noncommutingPauliLocalModularConstant
  calc
    _ = (2*Real.sqrt 2*(|β| * (k:ℝ)*K))/(1-|β| * (k:ℝ)*K/2) := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := (div_le_iff₀ hd).mpr (by linarith)

variable {n : ℕ} {ι : Type*} [Fintype ι]
variable (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
  (hH : (pauliProductHamiltonian w J).IsHermitian) {β : ℝ} (hβ : 0<β)
  (K : ℝ) (hK0 : 0≤K) (k : ℕ) (hk1 : 0<k)
  (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
  (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
  (hs : |β| * (k:ℝ)*K ≤ 1/10)

include hβ hK0 hk1 hk hK hs in
theorem physicalDllTimePlainEnergy_sixthDeriv_sharpBudget (hn : 0<n) (u : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |iteratedDeriv 6 (fun t => physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β
      (β*t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) u| ≤ 31524900*(|β| * (k:ℝ)*K)^6 *
      physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  let x := |β| * (k:ℝ)*K
  let κ := noncommutingPauliSharpRate β K k
  let B := noncommutingEvenGaussianRatio β κ
  let H := pauliProductHamiltonian w J
  let Y := thermalUnSandwich (hermGibbs H hH β) X
  have hx : 0≤x := by dsimp only [x]; positivity
  have hr : |β| * (k:ℝ)*K < 2 := by linarith
  have hκ : 0≤κ := noncommutingPauliSharpRate_nonneg _ _ _
  obtain ⟨_, he, _⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k (hs.trans (by norm_num))
  have hB0 : 0≤B := (noncommutingEvenGaussianRatio_pos β κ he).le
  have hB : B≤21/10 := noncommutingEvenGaussianRatio_le_oneTenth_budget β κ hκ
    (noncommutingPauliSharpRate_scaled_le_three_tenths β K hK0 k hs)
  have hc (j : ℕ) (hj : j≤6) : 0 ≤ jet6Cost x j := by
    interval_cases j <;> dsimp [jet6Cost,localFourthJetCost,localClockJetCost] <;> positivity
  have hjet (j : ℕ) (_ : j≤6) :
      ‖filteredClockJet H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y j u‖ ≤
        jet6Cost x j * ‖filteredClockJet H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y 0 u‖ := by
    by_cases hj : j=1
    · subst j
      have h := filteredClockJet_norm_le_of_source w J hH β K hK0 k hk1 hk hK hr he 1 κ hκ
        (fun Z => kmsCommutatorVector_firstSource_le_sharp w J hH β K hK0 k hk1 hk hK hr Z) Y u
      apply h.trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      change |β|^1 * κ * B ≤ (629/100)*x
      rw [pow_one]
      have hs' : |β| * κ ≤ (299/100)*x := scaled_rate_299 β K hK0 k hs
      exact (mul_le_mul hs' hB hB0 (by positivity)).trans (by linarith)
    · simpa only [jet6Cost,if_neg hj] using
        filteredClockJet_norm_le_fourCost w J hH hβ K hK0 k hk1 hk hK hs Y u j
  have ht := physicalDllTimePlainEnergy_deriv_le_of_jet_bound w J hH hn β X 6 u (jet6Cost x) hc hjet
  apply ht.trans (mul_le_mul_of_nonneg_right (jet6_scalar x) ?_)
  rw [physicalDllTimePlainEnergy_eq_filteredClockJet_sq hn]
  positivity

#print axioms physicalDllTimePlainEnergy_sixthDeriv_sharpBudget
end QuantumAlgorithmResearch.GibbsParentHamiltonian
