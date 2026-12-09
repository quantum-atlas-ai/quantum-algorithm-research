import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteCellWordRecovery
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllGap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FixedHamiltonianFilteredKernel
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeCellFrame
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceNonzero
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame


/-!
# Actual physical DLL consequences of finite word data

The original normalized proposal family and the exact half-time coefficient
are retained. The finite literal identities alone imply the Gibbs scalar kernel,
strict positivity of the actual minimum positive eigenvalue, and its full form
coercivity. A separate explicit quantitative statement keeps the checkable
quarter-state multiplier cost visible; an absolute numerical Poincare floor is
not assumed as a field of the certificate.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {A : Type*} [Fintype A]

/-- True normalized DLL energy, with the actual physical `1/(6n)` factor. -/
theorem FiniteCellPauliWordCertificate.energy_coercivity
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    {B : ℝ} (hc : ∀ p, ∑ a, ‖C.coefficients p a‖ ≤ B)
    {L : ℕ} (hl : ∀ p a, (C.words p a).length ≤ L)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 / (6 * (n : ℝ))) *
        ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ^ 2 ≤
      (3 * (n : ℝ)) * (B * finiteCellQuarterCost (hermGibbs H hH β) * L) ^ 2 *
        physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (thermalSandwich (hermGibbs H hH β) Y) := by
  rw [physicalDllPlainEnergy_eq_filteredGradient hn]
  have h := mul_le_mul_of_nonneg_left (C.gradient_recovery_quarterCost hc hl Y)
    (by positivity : 0 ≤ 1/(6*(n:ℝ)))
  exact h.trans_eq (by ring)

/-- The complete original parent vanishes precisely on the Gibbs square-root line. -/
theorem FiniteCellPauliWordCertificate.zero_iff
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliDllPlainEnergy_eq_zero_iff_of_filteredComm hn H hH β
    (C.filtered_commutant hn) X

/-- The operator kernel is derived from the literal word certificate. -/
theorem FiniteCellPauliWordCertificate.parent_zero_iff
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hx
    apply (C.zero_iff hn X).mp
    rw [physicalDllPlainEnergy_eq_parentOp, hx]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  · rintro ⟨c, rfl⟩
    exact physicalDllPlainParentOp_smul_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) c

/-- Positive actual spectrum is established; no gap value is supplied as data. -/
theorem FiniteCellPauliWordCertificate.positiveSpectrum_nonempty
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).Nonempty := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _ _
    (physicalDllPlainParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) _ _
    (fun X hX => (C.parent_zero_iff hn X).mp hX)

/-- Strict positivity of the actual minimum positive DLL eigenvalue. This theorem
is for each certified finite model, with no quantitative uniform lower floor. -/
theorem FiniteCellPauliWordCertificate.actual_positive_gap
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A) :
    0 < physicalLocalPauliDllPlainPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos _ _ (C.positiveSpectrum_nonempty hn)

/-- The same actual eigenvalue is a form gap on the entire complex physical space. -/
theorem FiniteCellPauliWordCertificate.actual_form_gap
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliDllPlainPositiveGap n H hH β) := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap
    (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllPlainParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (CFC.sqrt (hermGibbs H hH β))
    (physicalDllPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (fun X hX => (C.parent_zero_iff hn X).mp hX)
  intro X
  rw [physicalDllPlainEnergy_eq_parentOp]
  exact h X

/-- A finite checkable state-norm envelope gives the exact `3n L² B² exp(a)`
gradient coefficient. This is a norm bound on concrete matrices, not a supplied
commutator or spectral conclusion. -/
theorem FiniteCellPauliWordCertificate.gradient_recovery_exp
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    {B a : ℝ} (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    {L : ℕ} (hl : ∀ p j, (C.words p j).length ≤ L)
    (hcost : finiteCellQuarterCost (hermGibbs H hH β) ≤ Real.exp (a/2))
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ^ 2 ≤
      (3 * (n : ℝ) * (L : ℝ)^2 * B^2 * Real.exp a) *
        physicalPauliFilteredGradient n H hH β Y := by
  have h := C.gradient_recovery_quarterCost hc hl Y
  have hsq : finiteCellQuarterCost (hermGibbs H hH β)^2 ≤ Real.exp a := by
    have hh := pow_le_pow_left₀ (finiteCellQuarterCost_nonneg _) hcost 2
    have he : Real.exp (a/2)^2 = Real.exp a := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    simpa only [he] using hh
  have hg : 0 ≤ physicalPauliFilteredGradient n H hH β Y := by
    rw [physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq]
    positivity
  apply h.trans
  have hb := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ 3*(n:ℝ)*(L:ℝ)^2*B^2 by positivity)
  have hm := mul_le_mul_of_nonneg_right hb hg
  nlinarith only [hm]

/-- For two qubits and words of length at most eight, the full raw gradient is
bounded by `4608 B² exp(a)` times the actual normalized physical DLL energy. -/
theorem FiniteCellPauliWordCertificate.two_qubit_energy_coercivity
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B a : ℝ} (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ 8)
    (hcost : finiteCellQuarterCost (hermGibbs H hH β) ≤ Real.exp (a/2))
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2) Y‖ ^ 2 ≤
      (4608 * B^2 * Real.exp a) * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
        (thermalSandwich (hermGibbs H hH β) Y) := by
  have h := C.gradient_recovery_exp hc hl hcost Y
  rw [physicalDllPlainEnergy_eq_filteredGradient (by decide : 0 < 2)]
  norm_num at h ⊢
  nlinarith only [h]

/-- Spectral width supplies the multiplier estimate directly. The only
premises are literal word identities, finite coefficient/length bounds, and
bounds on the original Hamiltonian eigenvalues; no norm envelope is assumed. -/
theorem FiniteCellPauliWordCertificate.gradient_recovery_spectral_width
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    {B : ℝ} (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    {L : ℕ} (hl : ∀ p j, (C.words p j).length ≤ L)
    (lo hi : ℝ) (hlo : ∀ i, lo ≤ hH.eigenvalues i)
    (hhi : ∀ i, hH.eigenvalues i ≤ hi)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ^ 2 ≤
      (3 * (n : ℝ) * (L : ℝ)^2 * B^2 * Real.exp (|β| * (hi-lo))) *
        physicalPauliFilteredGradient n H hH β Y := by
  have hm (p : Fin n × Fin 3) (a : A) (j : ℕ) (_ : j < (C.words p a).length) :
      ‖sharp (hermGibbs H hH β)
        (((C.words p a).map (fun k => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n k))).take j).prod‖ *
      ‖flat (hermGibbs H hH β)
        (((C.words p a).map (fun k => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n k))).drop (j+1)).prod‖ ≤
        Real.exp (|β| * (hi-lo)/2) := by
    let Q := fun k => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n k)
    have hq (k : Fin n × Fin 3) : ‖Q k‖ ≤ 1 := by
      exact (physicalFilteredProposal_opNorm_le H hH β _).trans_eq
        (opNorm_eq_one_of_hermitian_involution _
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n k) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n k))
    apply finiteCell_hermGibbs_prefix_suffix_cost H hH β lo hi hlo hhi
    · simpa only [recoveryWordValue, List.map_take] using
        recoveryWordValue_opNorm_le_one Q hq ((C.words p a).take j)
    · simpa only [recoveryWordValue, List.map_drop] using
        recoveryWordValue_opNorm_le_one Q hq ((C.words p a).drop (j+1))
  have h := C.gradient_recovery_sq hc hl (Real.exp_nonneg _) hm Y
  have he : Real.exp (|β| * (hi-lo)/2)^2 = Real.exp (|β| * (hi-lo)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simp only [mul_pow, he] at h
  nlinarith only [h]

/-- The width-only two-qubit endpoint has the physical coefficient 4608;
combining it analytically with the raw Pauli floor `8 exp(-a)` yields 576. -/
theorem FiniteCellPauliWordCertificate.two_qubit_energy_spectral_width
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ 8)
    (lo hi : ℝ) (hlo : ∀ i, lo ≤ hH.eigenvalues i)
    (hhi : ∀ i, hH.eigenvalues i ≤ hi)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2) Y‖ ^ 2 ≤
      (4608 * B^2 * Real.exp (|β| * (hi-lo))) *
        physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
          (thermalSandwich (hermGibbs H hH β) Y) := by
  have h := C.gradient_recovery_spectral_width hc hl lo hi hlo hhi Y
  rw [physicalDllPlainEnergy_eq_filteredGradient (by decide : 0 < 2)]
  norm_num at h ⊢
  nlinarith only [h]

omit [Fintype A] in
/-- Gibbs scalar orthogonality, rather than a tracial mean-zero assumption,
ensures that subtraction of any scalar cannot decrease the actual KMS norm. -/
theorem finiteCell_gibbs_scalar_projection {D : ℕ} (ρ Y : Operator D) (c : ℂ)
    (horth : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt ρ) (thermalSandwich ρ Y) = 0) :
    kmsNorm ρ Y ^ 2 ≤ kmsNorm ρ (Y - c • 1) ^ 2 := by
  let X := thermalSandwich ρ Y
  let W := CFC.sqrt ρ
  have hh : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-c • W) (X-c • W)).re := by
    by_cases hw : W = 0
    · simp [hw]
    · have h := Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_normSq_ge X W (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos hw) c
      have ho : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner W X = 0 := horth
      simpa only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar, ho, Complex.normSq_zero, zero_div, sub_zero] using h
  have he : thermalSandwich ρ (Y-c • 1) = X-c • W := by
    dsimp only [X, W, thermalSandwich]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, fourthRoot_mul_self]
  rw [kmsNorm_sq_eq_kmsInner_re_source, kmsNorm_sq_eq_kmsInner_re_source,
    ← hsInner_thermalSandwich, ← hsInner_thermalSandwich, he]
  exact hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem finiteCell_twoQubit_tracial_identity (Y : Operator 4) :
    (∑ p : Fin 2 × Fin 3, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p*Y-Y*Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p)
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p*Y-Y*Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p)).re) =
    8 * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Y-(Matrix.trace Y/4) • 1) (Y-(Matrix.trace Y/4) • 1)).re +
      2 * ∑ a : Fin 3, ∑ b : Fin 3, Complex.normSq (Matrix.trace
        ((Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals (0,a)*Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals (1,b))*Y)) := by
  simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals, Matrix.mul_apply,
    Matrix.trace, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fin.sum_univ_succ, smul_eq_mul,
    Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    ]
  ring


theorem finiteCell_twoQubit_tracial_poincare (Y : Operator 4) :
    8 * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Y-(Matrix.trace Y/4) • 1) (Y-(Matrix.trace Y/4) • 1)).re ≤
      ∑ p : Fin 2 × Fin 3, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p*Y-Y*Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p*Y-Y*Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals p)).re := by
  rw [finiteCell_twoQubit_tracial_identity]
  have h : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, Complex.normSq (Matrix.trace
        ((Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals (0,a)*Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals (1,b))*Y)) := by
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  linarith only [h]

theorem finiteCell_lift_trace (Y : Operator 4) :
    Matrix.trace (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg Y) = Matrix.trace Y := by
  calc
    _ = ∑ i : Fin 4, Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg Y (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv i) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv i) :=
      (Equiv.sum_comp Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv (fun j => Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg Y j j)).symm
    _ = _ := by simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg_apply_eq]; rfl

theorem finiteCell_lift_hsInner (X Y : Operator 4) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg X) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg Y) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X Y := by
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg_star, ← map_mul, finiteCell_lift_trace]

theorem finiteCell_twoQubit_original_tracial_poincare
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    8 * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Y-(Matrix.trace Y/4) • 1) (Y-(Matrix.trace Y/4) • 1)).re ≤
      ∑ p : Fin 2 × Fin 3, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p*Y-Y*Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p*Y-Y*Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p)).re := by
  obtain ⟨Z, rfl⟩ := Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg.surjective Y
  have hcenter : Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg Z - (Matrix.trace (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg Z)/4) • 1 =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.liftAlg (Z-(Matrix.trace Z/4) • 1) := by
    rw [finiteCell_lift_trace]
    simp only [map_sub, map_smul, map_one]
  rw [hcenter, finiteCell_lift_hsInner]
  apply (finiteCell_twoQubit_tracial_poincare Z).trans_eq
  apply Finset.sum_congr rfl
  intro p _
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.original_pauli_table]
  simp only [← map_mul, ← map_sub, finiteCell_lift_hsInner]

omit [Fintype A] in
theorem finiteCell_sourceHSNorm_sq {D : ℕ} (X : Operator D) :
    sourceHSNorm X ^ 2 = (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re :=
  Real.sq_sqrt (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg X)

omit [Fintype A] in
theorem finiteCell_HS_sandwich_bound {D : ℕ} (U X V : Operator D) :
    sourceHSNorm (U*X*V)^2 ≤ (‖U‖*‖V‖)^2 * sourceHSNorm X^2 := by
  have h : sourceHSNorm (U*X*V) ≤ (‖U‖*‖V‖)*sourceHSNorm X := by
    calc
      _ ≤ ‖V‖ * sourceHSNorm (U*X) := sourceHSNorm_mul_right_le _ _
      _ ≤ ‖V‖ * (‖U‖ * sourceHSNorm X) :=
        mul_le_mul_of_nonneg_left (sourceHSNorm_mul_left_le U X) (norm_nonneg _)
      _ = _ := by ring
  simpa only [mul_pow] using pow_le_pow_left₀ (sourceHSNorm_nonneg _) h 2

omit [Fintype A] in
theorem finiteCell_kmsNorm_sq_upper {D : ℕ} (ρ Y : Operator D) :
    kmsNorm ρ Y^2 ≤ ‖fourthRoot ρ‖^4 * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re := by
  have h := finiteCell_HS_sandwich_bound (fourthRoot ρ) Y (fourthRoot ρ)
  rw [finiteCell_sourceHSNorm_sq Y] at h
  rw [kmsNorm_eq_sourceHSNorm]
  change sourceHSNorm (fourthRoot ρ*Y*fourthRoot ρ)^2 ≤ _
  nlinarith only [h]

omit [Fintype A] in
theorem finiteCell_kmsNorm_sq_lower {D : ℕ} {ρ : Operator D} (hρ : ρ.PosDef)
    (Y : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ ‖(fourthRoot ρ)⁻¹‖^4 * kmsNorm ρ Y^2 := by
  have hr : (fourthRoot ρ)⁻¹ * thermalSandwich ρ Y * (fourthRoot ρ)⁻¹ = Y := by
    unfold thermalSandwich
    calc
      _ = ((fourthRoot ρ)⁻¹ * fourthRoot ρ) * Y * (fourthRoot ρ * (fourthRoot ρ)⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = Y := by rw [fourthRoot_inv_mul hρ, fourthRoot_mul_inv hρ, Matrix.one_mul, Matrix.mul_one]
  have h := finiteCell_HS_sandwich_bound (fourthRoot ρ)⁻¹
    (thermalSandwich ρ Y) (fourthRoot ρ)⁻¹
  rw [hr, finiteCell_sourceHSNorm_sq Y, ← kmsNorm_eq_sourceHSNorm] at h
  nlinarith only [h]

omit [Fintype A] in
/-- A genuine raw two-qubit KMS Poincare estimate in the original Pauli coordinates.
The state cost is derived from concrete matrix norms, and the input is orthogonal
to the actual Gibbs square-root direction. -/
theorem finiteCell_twoQubit_kms_poincare
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} (hρ : ρ.PosDef)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2))
    (horth : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt ρ) (thermalSandwich ρ Y) = 0) :
    8 * kmsNorm ρ Y^2 ≤ finiteCellQuarterCost ρ^2 *
      ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2) Y‖^2 := by
  let c : ℂ := Matrix.trace Y/4
  have hproj := finiteCell_gibbs_scalar_projection ρ Y c horth
  have hup := finiteCell_kmsNorm_sq_upper ρ (Y-c • 1)
  have hraw := finiteCell_twoQubit_original_tracial_poincare Y
  have hsum : (∑ p : Fin 2 × Fin 3, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p*Y-Y*Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p*Y-Y*Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p)).re) ≤
      ‖(fourthRoot ρ)⁻¹‖^4 * ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2) Y‖^2 := by
    rw [kmsCommutatorVector_norm_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => finiteCell_kmsNorm_sq_lower hρ _
  calc
    _ ≤ 8 * (‖fourthRoot ρ‖^4 * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Y-c • 1) (Y-c • 1)).re) := by
      linarith only [hproj, hup]
    _ ≤ ‖fourthRoot ρ‖^4 * (∑ p : Fin 2 × Fin 3, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p*Y-Y*Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p*Y-Y*Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p)).re) := by
      have h := mul_le_mul_of_nonneg_left hraw (pow_nonneg (norm_nonneg (fourthRoot ρ)) 4)
      dsimp only [c]
      nlinarith only [h]
    _ ≤ ‖fourthRoot ρ‖^4 * (‖(fourthRoot ρ)⁻¹‖^4 *
        ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2) Y‖^2) :=
      mul_le_mul_of_nonneg_left hsum (pow_nonneg (norm_nonneg _) 4)
    _ = _ := by unfold finiteCellQuarterCost; ring

omit [Fintype A] in
theorem finiteCellQuarterCost_ge_one {D : ℕ} [NeZero D] {ρ : Operator D}
    (hρ : ρ.PosDef) : 1 ≤ finiteCellQuarterCost ρ := by
  have h := norm_mul_le (fourthRoot ρ) (fourthRoot ρ)⁻¹
  rw [fourthRoot_mul_inv hρ, norm_one] at h
  unfold finiteCellQuarterCost
  simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2

/-- An explicit full physical energy floor obtained from literal word data.
The fourth power of the quarter-state cost includes both norm transports. -/
theorem FiniteCellPauliWordCertificate.two_qubit_coercivity_quarterCost
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ 8)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2))
    (horth : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ≤ (576 * B^2 * finiteCellQuarterCost (hermGibbs H hH β)^4) *
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X := by
  obtain ⟨Y, rfl⟩ := thermalSandwich_surjective (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) X
  have hp := finiteCell_twoQubit_kms_poincare (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) Y horth
  have hr := C.gradient_recovery_quarterCost hc hl Y
  have h := mul_le_mul_of_nonneg_left hr (sq_nonneg (finiteCellQuarterCost (hermGibbs H hH β)))
  rw [physicalDllPlainEnergy_eq_filteredGradient (by decide : 0 < 2),
    hsInner_thermalSandwich, ← kmsNorm_sq_eq_kmsInner_re_source]
  norm_num at h ⊢
  nlinarith only [hp,h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- A quantitative lower bound on the actual minimum positive DLL eigenvalue,
with only finite word data and concrete state norms. -/
theorem FiniteCellPauliWordCertificate.two_qubit_gap_lower_quarterCost
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} (hB : 0 < B) (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ 8) :
    1 / (576 * B^2 * finiteCellQuarterCost (hermGibbs H hH β)^4) ≤
      physicalLocalPauliDllPlainPositiveGap 2 H hH β := by
  have hcost : 0 < finiteCellQuarterCost (hermGibbs H hH β) :=
    lt_of_lt_of_le zero_lt_one (finiteCellQuarterCost_ge_one (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β))
  have hd : 0 < 576 * B^2 * finiteCellQuarterCost (hermGibbs H hH β)^4 := by positivity
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _ (C.positiveSpectrum_nonempty (by decide : 0 < 2))
  intro i hi
  let L := physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
  let hs := physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
  let X := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hs i
  have horth : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_kernel_eigenvector_eq_zero L hs _ X
      (physicalDllPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hi)) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply L hs i)
  have he := C.two_qubit_coercivity_quarterCost hc hl X horth
  rw [physicalDllPlainEnergy_eq_parentOp] at he
  change (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ≤ _ * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re at he
  rw [show L X = (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hs i : ℂ) • X from Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply L hs i,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, Qatlib.Concepts.GibbsSource.FormAlgebra.ofReal_mul_re] at he
  have hpos : 0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero L hs i)
  apply (div_le_iff₀ hd).mpr
  change 1 ≤ _
  nlinarith only [he,hpos]


/-- The familiar exponential two-qubit floor follows from a checkable bound
on the actual quarter-state condition cost. No commutator or gap estimate is an input. -/
theorem FiniteCellPauliWordCertificate.two_qubit_gap_lower_exp
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B a : ℝ} (hB : 0 < B) (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ 8)
    (hcost : finiteCellQuarterCost (hermGibbs H hH β) ≤ Real.exp (a/2)) :
    Real.exp (-2*a) / (576 * B^2) ≤ physicalLocalPauliDllPlainPositiveGap 2 H hH β := by
  have hcpos : 0 < finiteCellQuarterCost (hermGibbs H hH β) :=
    lt_of_lt_of_le zero_lt_one (finiteCellQuarterCost_ge_one (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β))
  have he2 : Real.exp (a/2)^2 = Real.exp a := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have he4 : Real.exp (a/2)^4 = Real.exp (2*a) := by
    calc
      _ = (Real.exp (a/2)^2)^2 := by ring
      _ = (Real.exp a)^2 := by rw [he2]
      _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hp := pow_le_pow_left₀ (finiteCellQuarterCost_nonneg _) hcost 4
  rw [he4] at hp
  calc
    _ = 1 / (576 * B^2 * Real.exp (2*a)) := by
      rw [show -2*a = -(2*a) by ring, Real.exp_neg]
      simp only [div_eq_mul_inv, one_mul, _root_.mul_inv_rev]
    _ ≤ 1 / (576 * B^2 * finiteCellQuarterCost (hermGibbs H hH β)^4) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hp (by positivity))
    _ ≤ _ := C.two_qubit_gap_lower_quarterCost hB hc hl


/-- The pure spectral-width 576 floor for the original complete physical DLL
parent, proved from literal finite words and coefficients. The Gibbs condition
cost and both Poincare transports are consequences, not premises. -/
theorem FiniteCellPauliWordCertificate.two_qubit_gap_lower_spectral_width
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} (hB : 0 < B) (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ 8)
    (lo hi : ℝ) (hlo : ∀ i, lo ≤ hH.eigenvalues i)
    (hhi : ∀ i, hH.eigenvalues i ≤ hi) :
    Real.exp (-2*(|β| * (hi-lo))) / (576 * B^2) ≤
      physicalLocalPauliDllPlainPositiveGap 2 H hH β :=
  C.two_qubit_gap_lower_exp hB hc hl
    (finiteCellQuarterCost_le_spectral_width H hH β lo hi hlo hhi)

/-! The same two-qubit chain for a positive arbitrary word length. -/

theorem FiniteCellPauliWordCertificate.two_qubit_coercivity_quarterCost_length
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} {L : ℕ} (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ L)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2))
    (horth : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ≤ (9 * (L : ℝ)^2 * B^2 * finiteCellQuarterCost (hermGibbs H hH β)^4) *
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X := by
  obtain ⟨Y, rfl⟩ := thermalSandwich_surjective (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) X
  have hp := finiteCell_twoQubit_kms_poincare (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) Y horth
  have hr := C.gradient_recovery_quarterCost hc hl Y
  have h := mul_le_mul_of_nonneg_left hr (sq_nonneg (finiteCellQuarterCost (hermGibbs H hH β)))
  rw [physicalDllPlainEnergy_eq_filteredGradient (by decide : 0 < 2),
    hsInner_thermalSandwich, ← kmsNorm_sq_eq_kmsInner_re_source]
  norm_num at h ⊢
  nlinarith only [hp,h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem FiniteCellPauliWordCertificate.two_qubit_gap_lower_quarterCost_length
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} {L : ℕ} (hL : 0 < L) (hB : 0 < B) (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ L) :
    1 / (9 * (L : ℝ)^2 * B^2 * finiteCellQuarterCost (hermGibbs H hH β)^4) ≤
      physicalLocalPauliDllPlainPositiveGap 2 H hH β := by
  have hcost : 0 < finiteCellQuarterCost (hermGibbs H hH β) :=
    lt_of_lt_of_le zero_lt_one (finiteCellQuarterCost_ge_one (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β))
  have hd : 0 < 9 * (L : ℝ)^2 * B^2 * finiteCellQuarterCost (hermGibbs H hH β)^4 := by positivity
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _ (C.positiveSpectrum_nonempty (by decide : 0 < 2))
  intro i hi
  let T := physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
  let hs := physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
  let X := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator T hs i
  have horth : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_kernel_eigenvector_eq_zero T hs _ X
      (physicalDllPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hi)) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply T hs i)
  have he := C.two_qubit_coercivity_quarterCost_length hc hl X horth
  rw [physicalDllPlainEnergy_eq_parentOp] at he
  change (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ≤ _ * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (T X)).re at he
  rw [show T X = (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues T hs i : ℂ) • X from Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply T hs i,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, Qatlib.Concepts.GibbsSource.FormAlgebra.ofReal_mul_re] at he
  have hpos : 0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero T hs i)
  apply (div_le_iff₀ hd).mpr
  change 1 ≤ _
  nlinarith only [he,hpos]

theorem FiniteCellPauliWordCertificate.two_qubit_gap_lower_exp_length
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B a : ℝ} {L : ℕ} (hL : 0 < L) (hB : 0 < B) (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ L)
    (hcost : finiteCellQuarterCost (hermGibbs H hH β) ≤ Real.exp (a/2)) :
    Real.exp (-2*a) / (9 * (L : ℝ)^2 * B^2) ≤ physicalLocalPauliDllPlainPositiveGap 2 H hH β := by
  have hcpos : 0 < finiteCellQuarterCost (hermGibbs H hH β) :=
    lt_of_lt_of_le zero_lt_one (finiteCellQuarterCost_ge_one (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β))
  have he2 : Real.exp (a/2)^2 = Real.exp a := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have he4 : Real.exp (a/2)^4 = Real.exp (2*a) := by
    calc
      _ = (Real.exp (a/2)^2)^2 := by ring
      _ = (Real.exp a)^2 := by rw [he2]
      _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hp := pow_le_pow_left₀ (finiteCellQuarterCost_nonneg _) hcost 4
  rw [he4] at hp
  calc
    _ = 1 / (9 * (L : ℝ)^2 * B^2 * Real.exp (2*a)) := by
      rw [show -2*a = -(2*a) by ring, Real.exp_neg]
      simp only [div_eq_mul_inv, one_mul, _root_.mul_inv_rev]
    _ ≤ 1 / (9 * (L : ℝ)^2 * B^2 * finiteCellQuarterCost (hermGibbs H hH β)^4) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hp (by positivity))
    _ ≤ _ := C.two_qubit_gap_lower_quarterCost_length hL hB hc hl

/-- Arbitrary finite positive word length, with the exact original physical
normalization. In particular length two gives denominator `36 B²`. -/
theorem FiniteCellPauliWordCertificate.two_qubit_gap_lower_spectral_width_length
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} {L : ℕ} (hL : 0 < L) (hB : 0 < B)
    (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ L)
    (lo hi : ℝ) (hlo : ∀ i, lo ≤ hH.eigenvalues i)
    (hhi : ∀ i, hH.eigenvalues i ≤ hi) :
    Real.exp (-2*(|β| * (hi-lo))) / (9 * (L : ℝ)^2 * B^2) ≤
      physicalLocalPauliDllPlainPositiveGap 2 H hH β :=
  C.two_qubit_gap_lower_exp_length hL hB hc hl
    (finiteCellQuarterCost_le_spectral_width H hH β lo hi hlo hhi)

/-- The degree-two certificate endpoint, with no change to the six source weights. -/
theorem FiniteCellPauliWordCertificate.two_qubit_degree_two_gap
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} (hB : 0 < B) (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ 2)
    (lo hi : ℝ) (hlo : ∀ i, lo ≤ hH.eigenvalues i)
    (hhi : ∀ i, hH.eigenvalues i ≤ hi) :
    Real.exp (-2*(|β| * (hi-lo))) / (36 * B^2) ≤
      physicalLocalPauliDllPlainPositiveGap 2 H hH β := by
  have h := C.two_qubit_gap_lower_spectral_width_length (by decide : 0 < 2) hB hc hl lo hi hlo hhi
  norm_num at h ⊢
  exact h

#print axioms FiniteCellPauliWordCertificate.energy_coercivity
#print axioms FiniteCellPauliWordCertificate.zero_iff
#print axioms FiniteCellPauliWordCertificate.actual_positive_gap
#print axioms FiniteCellPauliWordCertificate.actual_form_gap
#print axioms FiniteCellPauliWordCertificate.two_qubit_energy_coercivity
#print axioms FiniteCellPauliWordCertificate.two_qubit_energy_spectral_width
#print axioms finiteCell_gibbs_scalar_projection
#print axioms finiteCell_twoQubit_original_tracial_poincare
#print axioms finiteCell_twoQubit_kms_poincare
#print axioms FiniteCellPauliWordCertificate.two_qubit_gap_lower_quarterCost
#print axioms FiniteCellPauliWordCertificate.two_qubit_gap_lower_exp
#print axioms FiniteCellPauliWordCertificate.two_qubit_gap_lower_spectral_width
#print axioms FiniteCellPauliWordCertificate.two_qubit_gap_lower_spectral_width_length
#print axioms FiniteCellPauliWordCertificate.two_qubit_degree_two_gap

end QuantumAlgorithmResearch.GibbsParentHamiltonian
