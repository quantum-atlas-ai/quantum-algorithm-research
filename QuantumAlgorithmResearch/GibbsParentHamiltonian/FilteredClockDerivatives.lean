import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingFilteredFamily
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingTenthComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCentroidCurvature
import Mathlib.Analysis.InnerProductSpace.Calculus
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Exact derivatives of the physical Gaussian-filtered proposal orbit. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P : Type*} [Fintype P]

/-- The original Gaussian filter and every commutator power have diagonal
energy-coordinate multipliers and therefore commute exactly. -/
theorem physicalFilteredProposal_commutatorIterate (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (d : ℕ) (A : Operator D) :
    hamiltonianCommutatorIterate H d (physicalFilteredProposal H hH β A) =
      physicalFilteredProposal H hH β (hamiltonianCommutatorIterate H d A) := by
  apply hermEnergyCoordinates_injective H hH
  ext i j
  rw [hermEnergyCoordinates_commutatorIterate_entry, hermEnergyCoordinates_physicalFilteredProposal,
    hermEnergyCoordinates_physicalFilteredProposal]
  simp only [bohrMultiplier,hermEnergyCoordinates_commutatorIterate_entry]
  ring

/-- The dth derivative vector in dimensionless time, with its exact complex
phase and actual proposal Gaussian. -/
noncomputable def filteredClockJet (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (Y : Operator D) (d : ℕ) (u : ℝ) :
    EuclideanSpace ℂ (P × (Fin D × Fin D)) :=
  ((β:ℂ)*Complex.I)^d • kmsCommutatorVector (hermGibbs H hH β)
    (fun p => physicalRealTimeEvolution H hH (β*u)
      (physicalFilteredProposal H hH β (hamiltonianCommutatorIterate H d (A p)))) Y

theorem filteredClockJet_hasDerivAt (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (Y : Operator D) (d : ℕ) (u : ℝ) :
    HasDerivAt (filteredClockJet H hH β A Y d) (filteredClockJet H hH β A Y (d+1) u) u := by
  let S := fun p => physicalFilteredProposal H hH β (hamiltonianCommutatorIterate H d (A p))
  have h := hasDerivAt_kmsCommutatorVector_evolved_family H hH β (β*u) S Y
  have htime : HasDerivAt (fun t : ℝ => β*t) β u := by simpa using (hasDerivAt_id u).const_mul β
  have h' := (h.scomp u htime).const_smul (((β:ℂ)*Complex.I)^d)
  apply h'.congr_deriv
  have he (p : P) : H*S p-S p*H =
      physicalFilteredProposal H hH β (hamiltonianCommutatorIterate H (d+1) (A p)) := by
    have hh := physicalFilteredProposal_commutatorIterate H hH β 1 (hamiltonianCommutatorIterate H d (A p))
    exact hh
  change _ = ((β:ℂ)*Complex.I)^(d+1) • _
  simp only [he]
  rw [show (fun p => Complex.I • physicalRealTimeEvolution H hH (β*u)
      (physicalFilteredProposal H hH β (hamiltonianCommutatorIterate H (d+1) (A p)))) =
      (Complex.I:ℂ) • (fun p => physicalRealTimeEvolution H hH (β*u)
      (physicalFilteredProposal H hH β (hamiltonianCommutatorIterate H (d+1) (A p)))) from rfl,
    kmsCommutatorVector_smul_family, RCLike.real_smul_eq_coe_smul (K:=ℂ), smul_smul, smul_smul,
    pow_succ,mul_assoc]
  rfl

theorem iteratedDeriv_filteredClockJet (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (Y : Operator D) (d : ℕ) :
    iteratedDeriv d (filteredClockJet H hH β A Y 0) = filteredClockJet H hH β A Y d := by
  induction d with
  | zero => exact iteratedDeriv_zero
  | succ d ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun u => (filteredClockJet_hasDerivAt H hH β A Y d u).deriv


/-- Closure of an arbitrary *actual* collective source estimate under the
proposal Gaussian. Recovery is applied at the same evolved input, with no
division by an input energy or norm. -/
theorem filteredClockJet_norm_le_of_source {n : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0<k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| *(k:ℝ)*K < 2) (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (d : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hsource : ∀ Z : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => hamiltonianCommutatorIterate (pauliProductHamiltonian w J) d (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Z‖ ≤
        C * ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Z‖)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (u : ℝ) :
    ‖filteredClockJet (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y d u‖ ≤
      |β|^d * C * noncommutingEvenGaussianRatio β (noncommutingPauliSharpRate β K k) *
      ‖filteredClockJet (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y 0 u‖ := by
  let H := pauliProductHamiltonian w J
  let ρ := hermGibbs H hH β
  let κ := noncommutingPauliSharpRate β K k
  let Z := physicalRealTimeEvolution H hH (-(β*u)) Y
  let L := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n
  let F := physicalFilteredProposal H hH β
  let A := fun p => hamiltonianCommutatorIterate H d (L p)
  let b := ‖kmsCommutatorVector ρ L Z‖
  let f := ‖kmsCommutatorVector ρ (fun p => F (L p)) Z‖
  have hf := kmsCommutatorVector_filteredFamily_le_localGradient w J hH β K hK0 k hk1 hk hK
    hrad A C hC hsource Z
  change ‖kmsCommutatorVector ρ (fun p => F (A p)) Z‖ ≤ C*(2*Real.exp (β^2*κ^2/8))*b at hf
  have hr := (kmsCommutatorVector_filteredLocalPauli_two_sided_centered w J hH β K hK0 k hk1
    hk hK hrad Z).1
  change (1-etaCentered β κ)*b ≤ f at hr
  have hd : 0 < 1-etaCentered β κ := sub_pos.mpr heta
  have hb : b ≤ f/(1-etaCentered β κ) := (le_div_iff₀ hd).mpr (by linarith)
  unfold filteredClockJet
  simp only [pow_zero, one_smul, norm_smul, norm_pow, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, hamiltonianCommutatorIterate,
    kmsCommutatorVector_norm_evolved_family]
  change |β|^d * ‖kmsCommutatorVector ρ (fun p => F (A p)) Z‖ ≤
    |β|^d * C * noncommutingEvenGaussianRatio β κ * f
  calc
    _ ≤ |β|^d * (C*(2*Real.exp (β^2*κ^2/8))*b) := by gcongr
    _ ≤ |β|^d * (C*(2*Real.exp (β^2*κ^2/8))*(f/(1-etaCentered β κ))) := by gcongr
    _ = _ := by unfold noncommutingEvenGaussianRatio; ring

/-- The original all-input physical energy is literally the normalized squared
norm of the same filtered orbit. -/
theorem physicalDllTimePlainEnergy_eq_filteredClockJet_sq {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (u : ℝ) :
    physicalDllTimePlainEnergy H hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      (1/(6*(n:ℝ))) * ‖filteredClockJet H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
        (thermalUnSandwich (hermGibbs H hH β) X) 0 u‖^2 := by
  rw [physicalDllTimePlainEnergy_eq_filteredGradient_all_inputs hn,
    physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq]
  simp only [filteredClockJet, pow_zero, one_smul, hamiltonianCommutatorIterate,
    kmsCommutatorVector_norm_evolved_family]

#print axioms filteredClockJet_norm_le_of_source
#print axioms iteratedDeriv_filteredClockJet
#print axioms physicalDllTimePlainEnergy_eq_filteredClockJet_sq
end QuantumAlgorithmResearch.GibbsParentHamiltonian
