import QuantumAlgorithmResearch.GibbsParentHamiltonian.LocalWordFrameRecovery
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingHighTemperatureComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-! # Approximate local recovery in the actual Gibbs norm
A small residual and a perturbation of the filtered generators can both be
absorbed before integrating the physical orbit. The final spectral
comparison concerns both actual DLL gaps; no gap is an input to it. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D n : ℕ} {P A : Type*} [Fintype P] [Fintype A] [DecidableEq P]

/-- Pass from a polynomial reconstruction to a norm bound including its
actual matrix residual. -/
theorem recoveryWordRows_approx {ρ : Operator D} (hρ : ρ.PosDef) (G Q : P → Operator D)
    (Y : Operator D) (v : P → A → List P) (c : P → A → ℂ) (patch : P → Finset P)
    (hpatch : ∀ o a p, p ∈ v o a → p∈patch o) {B : ℝ} (hB : 0≤B)
    (hc : ∀ o, ∑ a, ‖c o a‖≤B) {L : ℕ} (hl : ∀ o a, (v o a).length≤L)
    {M : ℝ} (hM : 0≤M) (hm : ∀ o a j, j < (v o a).length →
      ‖sharp ρ (((v o a).map Q).take j).prod‖ * ‖flat ρ (((v o a).map Q).drop (j+1)).prod‖ ≤ M)
    {m : ℕ} (hcol : ∀ p, (Finset.univ.filter (fun o => p∈patch o)).card≤m)
    (ε : ℝ) (hres : ‖kmsCommutatorVector ρ (G-(fun o => recoveryWordRow Q (v o) (c o))) Y‖ ≤
      ε*‖kmsCommutatorVector ρ G Y‖) :
    ‖kmsCommutatorVector ρ G Y‖ ≤ B*M*L*Real.sqrt m*‖kmsCommutatorVector ρ Q Y‖ +
      ε*‖kmsCommutatorVector ρ G Y‖ := by
  let C := B*M*L*Real.sqrt m
  let F := fun o => recoveryWordRow Q (v o) (c o)
  have h := recoveryWordRows_collective hρ Q Y v c patch hpatch hc hl hM hm hcol
  have hh : ‖kmsCommutatorVector ρ F Y‖^2 ≤ (C*‖kmsCommutatorVector ρ Q Y‖)^2 := by
    dsimp only [C]
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg m),kmsCommutatorVector_norm_sq,kmsCommutatorVector_norm_sq]
    exact h
  have hpos : 0 ≤ C*‖kmsCommutatorVector ρ Q Y‖ := by dsimp only [C]; positivity
  have hh' : ‖kmsCommutatorVector ρ F Y‖ ≤ C*‖kmsCommutatorVector ρ Q Y‖ := by nlinarith only [hh,hpos,norm_nonneg (kmsCommutatorVector ρ F Y)]
  rw [kmsCommutatorVector_sub] at hres
  exact (norm_le_insert' _ _).trans ((add_le_add hh' hres).trans_eq (by rfl))

omit [DecidableEq P] in
/-- Algebraic absorption: the reference family is never substituted into
the actual perturbed Gibbs state or physical form. Both estimates already
use the same ρ. -/
theorem recoveryFrame_absorb (ρ : Operator D) (G Qref Q : P → Operator D)
    (Y : Operator D) {C ε δ : ℝ} (hC : 0≤C) (hsmall : 0 < 1-ε-C*δ)
    (hbase : ‖kmsCommutatorVector ρ G Y‖ ≤ C*‖kmsCommutatorVector ρ Qref Y‖ +
      ε*‖kmsCommutatorVector ρ G Y‖)
    (hnear : ‖kmsCommutatorVector ρ (Qref-Q) Y‖ ≤ δ*‖kmsCommutatorVector ρ G Y‖) :
    ‖kmsCommutatorVector ρ G Y‖ ≤ (C/(1-ε-C*δ))*‖kmsCommutatorVector ρ Q Y‖ := by
  rw [kmsCommutatorVector_sub] at hnear
  have hr := norm_le_insert' (kmsCommutatorVector ρ Qref Y) (kmsCommutatorVector ρ Q Y)
  have h := mul_le_mul_of_nonneg_left (hr.trans (add_le_add (le_refl _) hnear)) hC
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hsmall).mpr
  nlinarith only [h,hbase]

/-- The constant used by the spectral transport below. Time is physical,
so the exponential moment requires βκ < π. -/
noncomputable def recoveredClockGapFactor (C ε δ B β κ : ℝ) : ℝ :=
  (B*(C/(1-ε-C*δ)))^2 * (4/(Real.pi-β*κ))

/-- True positive gaps from a reference reconstruction, source drift and
pointwise controlled motion of the actual filtered sources. All three
premises are estimates of local commutators in the same thermal norm. -/
theorem physicalDll_positiveGap_of_recoveryFrame (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0<β)
    (R : Fin n × Fin 3 → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (C ε δ B κ : ℝ)
    (hC : 0≤C) (hB : 0≤B) (hsmall : 0<1-ε-C*δ) (hκ : β*κ<Real.pi)
    (hbase : ∀ Y, ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤
      C*‖kmsCommutatorVector (hermGibbs H hH β) R Y‖ +
      ε*‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖)
    (hnear : ∀ Y, ‖kmsCommutatorVector (hermGibbs H hH β)
      (R-(fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ≤
      δ*‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖)
    (hmove : ∀ t Y, ‖kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ ≤
      B*Real.exp (κ*|t|)*‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖) :
    let d₀ := physicalLocalPauliDllPlainPositiveGap n H hH β
    let dg := physicalLocalPauliDllDampedPositiveGap n H hH β
    0<d₀ ∧ d₀≤dg ∧ dg≤recoveredClockGapFactor C ε δ B β κ*d₀ := by
  let Q := fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
  let ρ := hermGibbs H hH β
  let L := B*(C/(1-ε-C*δ))
  have ht (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      physicalDllTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (L^2*Real.exp (2*κ*|t|))*physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    apply comparison_of_thermalSandwich_comparison (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) _ _ _ _ X
    intro Y
    rw [physicalDllTimePlainEnergy_eq_filteredGradient hn,physicalDllPlainEnergy_eq_filteredGradient hn,
      physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq,
      physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq]
    have hr := recoveryFrame_absorb ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) R Q Y hC hsmall (hbase Y) (hnear Y)
    have h := (hmove t Y).trans (mul_le_mul_of_nonneg_left hr (mul_nonneg hB (Real.exp_pos _).le))
    rw [kmsCommutatorVector_norm_evolved_family] at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    have he : Real.exp (κ*|t|)^2 = Real.exp (2*κ*|t|) := by rw [sq,← Real.exp_add]; congr 1; ring
    simp only [mul_pow,he] at hs
    have hn0 : 0 ≤ 1/(6*(n:ℝ)) := by positivity
    have hp := mul_le_mul_of_nonneg_left hs hn0
    dsimp only [Q,ρ,L] at hp ⊢
    nlinarith only [hp]
  have hcmp (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) : physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      recoveredClockGapFactor C ε δ B β κ * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    let E := physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
    have hE : 0≤E := physicalDllPlainEnergy_nonneg _ hH β _ X
    rw [physicalDllDampedEnergy_eq_sechAverage hβ]
    have hi := sechTime_expMoment_integrable hβ (c:=2*κ) (by linarith)
    have hm := integral_mono (physicalDllTimePlainEnergy_sech_integrable hβ H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
      (hi.mul_const (L^2*E)) (fun t => (mul_le_mul_of_nonneg_left (ht t X)
        (mul_nonneg (by norm_num : (0:ℝ)≤2) (sechTimeDensity_pos hβ t).le)).trans_eq (by dsimp only [E]; ring))
    rw [integral_mul_const] at hm
    apply hm.trans
    have h := mul_le_mul_of_nonneg_right (integral_sechTime_twoKappa_le hβ hκ)
      (show 0≤L^2*E by positivity)
    dsimp only [recoveredClockGapFactor,L,E] at h ⊢
    linarith only [h]
  exact ⟨physicalLocalPauliDllPlainPositiveGap_pos_of_comparison hn H hH hβ hcmp,
    physicalLocalPauliDllPlainPositiveGap_le_dampedPositiveGap_of_comparison hn H hH hβ hcmp,
    physicalLocalPauliDllPositiveGap_comparison_general hn H hH hβ hcmp⟩

#print axioms physicalDll_positiveGap_of_recoveryFrame
end QuantumAlgorithmResearch.GibbsParentHamiltonian
