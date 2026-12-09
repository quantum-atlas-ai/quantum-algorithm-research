import QuantumAlgorithmResearch.GibbsParentHamiltonian.FilteredClockDerivatives
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianProposal
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingFilteredTimeIncrement
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-! Entire complex-time continuation of the original Gaussian-filtered DLL
proposal, with a literal real Gaussian integral for every imaginary shift. -/
open MeasureTheory Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

noncomputable def frequencyShiftedGaussianProposal (H : Operator D) (hH : H.IsHermitian)
    (β a : ℝ) (A : Operator D) : Operator D :=
  Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (bohrMultiplier hH.eigenvalues
    (fun ν => (dllGaussianFilter β (ν+a) : ℂ)) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A))

noncomputable def complexClockProposal (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (z : ℂ) (A : Operator D) : Operator D :=
  Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (bohrMultiplier hH.eigenvalues
    (fun ν => (dllGaussianFilter β ν : ℂ) * Complex.exp (((β*ν:ℝ):ℂ)*Complex.I*z))
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A))

private theorem bohrPhase_mul_add (a ν t : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase a t * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν+a) t := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, ←Complex.exp_add]
  congr 1
  push_cast
  ring

@[reducible] private noncomputable def clockOperatorContinuousENorm : ContinuousENorm (Operator D) :=
  inferInstanceAs (ContinuousENorm (Fin D → Fin D → ℂ))
attribute [local instance] clockOperatorContinuousENorm

theorem frequencyShiftedGaussianProposal_integral (H : Operator D) (hH : H.IsHermitian)
    (β a : ℝ) (A : Operator D) :
    frequencyShiftedGaussianProposal H hH β a A =
      ∫ s, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase a s • physicalRealTimeEvolution H hH s A ∂dllProposalMeasure β := by
  classical
  simp_rw [physicalRealTimeEvolution_eq_bohrSum,Finset.smul_sum,smul_smul,bohrPhase_mul_add]
  rw [integral_finsetSum _ fun i _ =>
    (dllProposal_bohrPhase_integrable β (hermPhysicalBohrFrequencies H hH i+a)).smul_const
      (hermPhysicalBohrFamily H hH A i)]
  simp_rw [integral_smul_const,integral_dllProposal_bohrPhase]
  simp only [frequencyShiftedGaussianProposal,bohrMultiplier_eq_sum,hermPhysicalCoordinates_sum,
    hermPhysicalCoordinates_smul,hermPhysicalBohrFamily,hermPhysicalBohrFrequencies,matrixUnitBohrFrequencies]

theorem complexClockProposal_real (H : Operator D) (hH : H.IsHermitian) (β u : ℝ) (A : Operator D) :
    complexClockProposal H hH β (u:ℂ) A =
      physicalRealTimeEvolution H hH (β*u) (physicalFilteredProposal H hH β A) := by
  apply hermEnergyCoordinates_injective H hH
  ext i j
  rw [complexClockProposal,Qatlib.Concepts.GibbsSource.SourceForms.hermEnergy_physical_inverse,hermEnergyCoordinates_physicalRealTimeEvolution,
    hermEnergyCoordinates_physicalFilteredProposal]
  simp only [bohrMultiplier,bohrEvolution,Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase,Complex.ofReal_mul]
  ring_nf

private theorem shiftedGaussian_phase_exact {β : ℝ} (hb : β ≠ 0) (u y ν : ℝ) :
    (dllGaussianFilter β ν : ℂ) * Complex.exp (((β*ν:ℝ):ℂ)*Complex.I*((u:ℂ)+(y:ℂ)*Complex.I)) =
      (Real.exp (2*y^2):ℂ)*Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν (β*u)*(dllGaussianFilter β (ν+4*y/β):ℂ) := by
  simp only [dllGaussianFilter,Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase,Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  push_cast
  have hb' : (β:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hb
  field_simp
  linear_combination (8 * (β:ℂ) * (ν:ℂ) * (y:ℂ)) * Complex.I_sq

/-- Completing the genuine Gaussian square gives the multiplier of the
oscillatory real integral and the cost exp(2y²); u,y are dimensionless. -/
theorem complexClockProposal_shifted (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hb : β ≠ 0) (u y : ℝ) (A : Operator D) :
    complexClockProposal H hH β ((u:ℂ)+(y:ℂ)*Complex.I) A =
      (Real.exp (2*y^2):ℂ) • physicalRealTimeEvolution H hH (β*u)
        (frequencyShiftedGaussianProposal H hH β (4*y/β) A) := by
  apply hermEnergyCoordinates_injective H hH
  ext i j
  rw [complexClockProposal,Qatlib.Concepts.GibbsSource.SourceForms.hermEnergy_physical_inverse,hermEnergyCoordinates_smul,
    hermEnergyCoordinates_physicalRealTimeEvolution]
  unfold frequencyShiftedGaussianProposal
  rw [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergy_physical_inverse]
  simp only [bohrMultiplier,bohrEvolution,Matrix.smul_apply,smul_eq_mul,shiftedGaussian_phase_exact hb]
  ring

/-- Direct oscillatory integral form. Its tilt has norm exactly one even
when y is large; beta is divided only inside this tilt. -/
theorem complexClockProposal_gaussian_integral (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hb : β ≠ 0) (u y : ℝ) (A : Operator D) :
    complexClockProposal H hH β ((u:ℂ)+(y:ℂ)*Complex.I) A =
      (Real.exp (2*y^2):ℂ) • physicalRealTimeEvolution H hH (β*u)
        (∫ s, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (4*y/β) s • physicalRealTimeEvolution H hH s A ∂dllProposalMeasure β) := by
  rw [complexClockProposal_shifted _ _ hb,frequencyShiftedGaussianProposal_integral]

#print axioms complexClockProposal_gaussian_integral

variable {P : Type*} [Fintype P]

@[reducible] private noncomputable def clockFamilyContinuousENorm : ContinuousENorm (P → Operator D) :=
  inferInstanceAs (ContinuousENorm (P → Fin D → Fin D → ℂ))
attribute [local instance] clockFamilyContinuousENorm

theorem kmsCommutatorVector_shiftedGaussian_integral (H : Operator D) (hH : H.IsHermitian)
    (β a : ℝ) (A : P → Operator D) (Y : Operator D) :
    kmsCommutatorVector (hermGibbs H hH β) (fun p => frequencyShiftedGaussianProposal H hH β a (A p)) Y =
      ∫ s, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase a s • kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH s (A p)) Y ∂dllProposalMeasure β := by
  let μ := dllProposalMeasure β
  let V := fun s p => physicalRealTimeEvolution H hH s (A p)
  let Q := fun s => (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase a s) • (V s)
  have hj (p : P) : Integrable (fun s => Q s p) μ :=
    (physicalRealTimeEvolution_dllProposal_integrable H hH β (A p)).bdd_smul 1
      (dllProposal_bohrPhase_integrable β a).aestronglyMeasurable
      (ae_of_all _ fun s => (norm_bohrPhase a s).le)
  have hQ : Integrable Q μ := integrable_pi_iff.mpr hj
  have hI : (fun p => frequencyShiftedGaussianProposal H hH β a (A p)) = ∫ s, Q s ∂μ := by
    funext p
    rw [eval_integral hj]
    exact frequencyShiftedGaussianProposal_integral H hH β a (A p)
  rw [hI,kmsCommutatorVector_family_integral _ _ _ hQ]
  exact integral_congr_ae (ae_of_all _ fun s => kmsCommutatorVector_smul_family _ (V s) _ _)

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Every shifted Gaussian multiplier is bounded by the same real-time
propagation estimate: the oscillatory factor has norm one. -/
theorem kmsCommutatorVector_shiftedGaussian_local_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0≤K) (k : ℕ) (hk1 : 0<k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (hrad : |β| * (k:ℝ)*K<2)
    (a : ℝ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
       (fun p => frequencyShiftedGaussianProposal (pauliProductHamiltonian w J) hH β a (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      (2*Real.exp (β^2*noncommutingPauliSharpRate β K k^2/8)) *
       ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  let H := pauliProductHamiltonian w J
  let L := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n
  let ρ := hermGibbs H hH β
  let G := ‖kmsCommutatorVector ρ L Y‖
  let κ := noncommutingPauliSharpRate β K k
  let μ := dllProposalMeasure β
  let V := fun t => kmsCommutatorVector ρ (fun p => physicalRealTimeEvolution H hH t (L p)) Y
  have hi : Integrable V μ := kmsCommutatorVector_physicalTime_integrable H hH β L Y
  have hdom : Integrable (fun t => Real.exp (κ*|t|)*G) μ := (dllProposal_exp_abs_integrable β κ).mul_const G
  have hg (t : ℝ) : ‖V t‖ ≤ Real.exp (κ*|t|)*G := by
    dsimp only [V]
    rw [kmsCommutatorVector_norm_evolved_family]
    have hh := kmsCommutatorVector_localPauli_growth_sharp w J hH β K hK0 k hk1 hk hK hrad Y (-t)
    simpa only [abs_neg] using! hh
  rw [kmsCommutatorVector_shiftedGaussian_integral]
  calc
    _ ≤ ∫ t, ‖Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase a t • V t‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ t, ‖V t‖ ∂μ := by simp only [norm_smul,norm_bohrPhase,one_mul]
    _ ≤ ∫ t, Real.exp (κ*|t|)*G ∂μ := integral_mono hi.norm hdom hg
    _ = (∫ t, Real.exp (κ*|t|) ∂μ)*G := integral_mul_const G _
    _ ≤ _ := mul_le_mul_of_nonneg_right (integral_dllProposal_exp_abs_le β κ) (norm_nonneg _)

/-- Real part u, imaginary height y. The bound is relative to the original
filtered family norm at the SAME real part, so it is independent of the
extensive global spectral width and of the size of the Hilbert space. -/
theorem complexClockProposal_family_norm_oneTenth
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0<β) (K : ℝ) (hK0 : 0≤K) (k : ℕ) (hk1 : 0<k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (hs : |β| * (k:ℝ)*K ≤ 1/10)
    (u y : ℝ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
       (fun p => complexClockProposal (pauliProductHamiltonian w J) hH β ((u:ℂ)+(y:ℂ)*Complex.I)
         (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      (21/10:ℝ)*Real.exp (2*y^2) *
       ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
         (fun p => complexClockProposal (pauliProductHamiltonian w J) hH β (u:ℂ) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ := by
  let H := pauliProductHamiltonian w J
  let ρ := hermGibbs H hH β
  let Z := physicalRealTimeEvolution H hH (-(β*u)) Y
  let κ := noncommutingPauliSharpRate β K k
  let g := 2*Real.exp (β^2*κ^2/8)
  let b := ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Z‖
  let f := ‖kmsCommutatorVector ρ (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Z‖
  let T := fun p => frequencyShiftedGaussianProposal H hH β (4*y/β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
  have hr : |β| * (k:ℝ)*K<2 := by linarith
  obtain ⟨_,he,_⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k (hs.trans (by norm_num))
  have hrec := (kmsCommutatorVector_filteredLocalPauli_two_sided_centered w J hH β K hK0 k hk1
    hk hK hr Z).1
  have hd : 0 < 1-etaCentered β κ := sub_pos.mpr he
  change (1-etaCentered β κ)*b ≤ f at hrec
  have hb : b≤f/(1-etaCentered β κ) := (le_div_iff₀ hd).mpr (by linarith)
  have hg : 0≤g := by dsimp only [g]; positivity
  have hT : ‖kmsCommutatorVector ρ T Z‖≤g*b :=
    kmsCommutatorVector_shiftedGaussian_local_le w J hH β K hK0 k hk1 hk hK hr _ Z
  have hB : g/(1-etaCentered β κ) ≤ (21/10:ℝ) := noncommutingEvenGaussianRatio_le_oneTenth_budget β κ
    (noncommutingPauliSharpRate_nonneg _ _ _) (noncommutingPauliSharpRate_scaled_le_three_tenths β K hK0 k hs)
  have heq : (fun p => complexClockProposal H hH β ((u:ℂ)+(y:ℂ)*Complex.I) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) =
      ((Real.exp (2*y^2):ℂ) • (fun p => physicalRealTimeEvolution H hH (β*u) (T p))) :=
    funext fun p => complexClockProposal_shifted H hH hβ.ne' u y _
  have hleft : ‖kmsCommutatorVector ρ (fun p => complexClockProposal H hH β ((u:ℂ)+(y:ℂ)*Complex.I)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ = Real.exp (2*y^2)*‖kmsCommutatorVector ρ T Z‖ := by
    rw [heq,kmsCommutatorVector_smul_family,norm_smul,
      kmsCommutatorVector_norm_evolved_family H hH β (β*u) T Y]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rfl
  have hreal : ‖kmsCommutatorVector ρ (fun p => complexClockProposal H hH β (u:ℂ)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ = f := by
    simp only [complexClockProposal_real]
    exact kmsCommutatorVector_norm_evolved_family H hH β (β*u) _ Y
  change ‖kmsCommutatorVector ρ (fun p => complexClockProposal H hH β ((u:ℂ)+(y:ℂ)*Complex.I)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤ _ * ‖kmsCommutatorVector ρ (fun p => complexClockProposal H hH β
      (u:ℂ) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖
  rw [hleft,hreal]
  calc
    _ ≤ Real.exp (2*y^2)*(g*(f/(1-etaCentered β κ))) :=
      mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left hb hg)) (Real.exp_pos _).le
    _ = (g/(1-etaCentered β κ))*Real.exp (2*y^2)*f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le) (norm_nonneg _)

#print axioms complexClockProposal_family_norm_oneTenth

end QuantumAlgorithmResearch.GibbsParentHamiltonian
