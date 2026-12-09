import QuantumAlgorithmResearch.GibbsParentHamiltonian.LocalWordFrameRecovery
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FusedProposalNorm
import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingFunctionalCalculus
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Literal finite-cell word recovery for the original physical Pauli family

The certificate stores only finite words, complex coefficients and literal
matrix identities for all original unscaled local Pauli rows. Its quantitative
consequences are derived in the actual Gibbs norm. In particular no commutator,
kernel, positive-gap, or Poincare assertion is a certificate field.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D n : ℕ} {A P : Type*} [Fintype A]

omit [Fintype A] in
/-- At zero Hamiltonian every actual Gaussian proposal is exactly unfiltered,
for arbitrary real inverse temperature. -/
theorem finiteCell_physicalFilteredProposal_zero_hamiltonian
    (hH : (0 : Operator D).IsHermitian) (β : ℝ) (X : Operator D) :
    physicalFilteredProposal 0 hH β X = X := by
  have he : hH.eigenvalues = 0 := hH.eigenvalues_eq_zero_iff.mpr rfl
  rw [physicalFilteredProposal_eq_spectralMultiplier]
  have hm : bohrMultiplier hH.eigenvalues (fun ν => (dllGaussianFilter β ν : ℂ))
      (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates 0 hH X) = Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates 0 hH X := by
    ext i j
    simp [bohrMultiplier, he, dllGaussianFilter]
  rw [hm, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse]

open scoped Matrix.Norms.L2Operator

/-- Finite algebraic data, at the stated actual Hamiltonian and inverse temperature.
Rows can have different word lists; zero coefficients allow a common finite index. -/
structure FiniteCellPauliWordCertificate (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (A : Type*) [Fintype A] where
  words : (Fin n × Fin 3) → A → List (Fin n × Fin 3)
  coefficients : (Fin n × Fin 3) → A → ℂ
  original_rows : ∀ p, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
    recoveryWordRow (fun j => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n j))
      (words p) (coefficients p)

omit [Fintype A] in
/-- Commuting with each letter entails commuting with its literal finite product. -/
theorem recoveryWordValue_commutes (Q : P → Operator D) (Y : Operator D)
    (v : List P) (hc : ∀ p, Q p * Y = Y * Q p) :
    recoveryWordValue Q v * Y = Y * recoveryWordValue Q v := by
  induction v with
  | nil => simp [recoveryWordValue]
  | cons p v ih =>
    simp only [recoveryWordValue, List.map_cons, List.prod_cons] at ih ⊢
    calc
      _ = Q p * ((v.map Q).prod * Y) := Matrix.mul_assoc _ _ _
      _ = Q p * (Y * (v.map Q).prod) := by rw [ih]
      _ = (Q p * Y) * (v.map Q).prod := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hc p, Matrix.mul_assoc]

/-- The scalar kernel consequence uses only the stored matrix identities. -/
theorem FiniteCellPauliWordCertificate.filtered_commutant
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hc : ∀ p, physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y =
      Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    ∃ c : ℂ, Y = c • 1 := by
  have hbare (p : Fin n × Fin 3) : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y = Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p := by
    rw [C.original_rows p]
    unfold recoveryWordRow
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    exact Finset.sum_congr rfl fun a _ => congrArg (fun Z => C.coefficients p a • Z)
      (recoveryWordValue_commutes _ Y (C.words p a) hc)
  apply Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli_commutant_scalar hn Y
  intro p
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli, Matrix.mul_smul, Matrix.smul_mul, hbare p]

/-- Exact extensive coefficient: every source occurs in at most the `3n` output rows.
The norms in the hypothesis are concrete quarter-Gibbs prefix/suffix matrices. -/
theorem FiniteCellPauliWordCertificate.gradient_recovery_sq
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    {B M : ℝ} (hc : ∀ p, ∑ a, ‖C.coefficients p a‖ ≤ B)
    {L : ℕ} (hl : ∀ p a, (C.words p a).length ≤ L) (hM : 0 ≤ M)
    (hm : ∀ p a j, j < (C.words p a).length →
      ‖sharp (hermGibbs H hH β)
        (((C.words p a).map (fun k => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n k))).take j).prod‖ *
      ‖flat (hermGibbs H hH β)
        (((C.words p a).map (fun k => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n k))).drop (j+1)).prod‖ ≤ M)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ^ 2 ≤
      (3 * (n : ℝ)) * (B * M * L) ^ 2 * physicalPauliFilteredGradient n H hH β Y := by
  classical
  have h := recoveryWordRows_collective (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)
    (fun k => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n k)) Y
    C.words C.coefficients (fun _ => Finset.univ)
    (fun _ _ _ _ => Finset.mem_univ _) hc hl hM hm
    (m := 3*n) (by intro p; simp [Nat.mul_comm])
  simp_rw [← C.original_rows] at h
  rw [← kmsCommutatorVector_norm_sq, ← kmsCommutatorVector_norm_sq,
    ← physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq] at h
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm ((B*M*L)^2)] using h

omit [Fintype A] in
/-- The physical Gaussian proposal is an operator-norm contraction at every real beta. -/
theorem physicalFilteredProposal_opNorm_le (H : Operator D) (hH : H.IsHermitian)
    [NeZero D] (β : ℝ) (X : Operator D) : ‖physicalFilteredProposal H hH β X‖ ≤ ‖X‖ := by
  have h := frequencyShiftedGaussianProposal_opNorm_le H hH β 0 X
  simpa only [frequencyShiftedGaussianProposal, add_zero,
    physicalFilteredProposal_eq_spectralMultiplier] using h

omit [Fintype A] in
/-- Contractions remain contractions as literal products, including the empty word. -/
theorem recoveryWordValue_opNorm_le_one [NeZero D] (Q : P → Operator D)
    (hq : ∀ p, ‖Q p‖ ≤ 1) (v : List P) : ‖recoveryWordValue Q v‖ ≤ 1 := by
  induction v with
  | nil => simp [recoveryWordValue]
  | cons p v ih =>
    simp only [recoveryWordValue, List.map_cons, List.prod_cons] at ih ⊢
    exact (norm_mul_le _ _).trans ((mul_le_mul (hq p) ih (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1))

/-- A checkable state-only cost; it does not contain any gradient or spectral data. -/
noncomputable def finiteCellQuarterCost (ρ : Operator D) : ℝ :=
  (‖fourthRoot ρ‖ * ‖(fourthRoot ρ)⁻¹‖)^2

omit [Fintype A] in
theorem finiteCellQuarterCost_nonneg (ρ : Operator D) : 0 ≤ finiteCellQuarterCost ρ :=
  sq_nonneg _

omit [Fintype A] in
/-- Prefix and suffix estimates depend on their product norms, not on their lengths. -/
theorem finiteCell_prefix_suffix_cost (ρ : Operator D) (U V : Operator D)
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖sharp ρ U‖ * ‖flat ρ V‖ ≤ finiteCellQuarterCost ρ := by
  have hs : ‖sharp ρ U‖ ≤ ‖fourthRoot ρ‖ * ‖(fourthRoot ρ)⁻¹‖ := by
    unfold sharp
    calc
      _ ≤ (‖fourthRoot ρ‖ * ‖U‖) * ‖(fourthRoot ρ)⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (‖fourthRoot ρ‖ * 1) * ‖(fourthRoot ρ)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have hf : ‖flat ρ V‖ ≤ ‖fourthRoot ρ‖ * ‖(fourthRoot ρ)⁻¹‖ := by
    unfold flat
    calc
      _ ≤ (‖(fourthRoot ρ)⁻¹‖ * ‖V‖) * ‖fourthRoot ρ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (‖(fourthRoot ρ)⁻¹‖ * 1) * ‖fourthRoot ρ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  exact (mul_le_mul hs hf (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by
    unfold finiteCellQuarterCost; ring)

omit [Fintype A] in
/-- A finite upper envelope of the actual Hamiltonian eigenvalues bounds its
real exponential in induced operator norm. -/
theorem finiteCell_matrixExp_opNorm_le [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (s u : ℝ)
    (hu : ∀ i, s * hH.eigenvalues i ≤ u) :
    ‖NormedSpace.exp ((s : ℂ) • H)‖ ≤ Real.exp u := by
  rw [matrixExp_real_smul_hermSpectral H hH s,
    opNorm_unitary_conj _ _ (hermUnitary_star_mul H hH), Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
  intro i
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (hu i)

omit [Fintype A] in
theorem finiteCell_quarterRoot_factorization (H : Operator D) (hH : H.IsHermitian) (β : ℝ) :
    fourthRoot (hermGibbs H hH β) =
      ((Real.sqrt (Real.sqrt (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsPartition hH.eigenvalues β)))⁻¹ : ℂ) •
        NormedSpace.exp (((-β/4 : ℝ) : ℂ) • H) := by
  let Z := Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsPartition hH.eigenvalues β
  have hs (x : ℝ) : Real.sqrt (Real.sqrt (Real.exp (-(β*x))/Z)) =
      (Real.sqrt (Real.sqrt Z))⁻¹ * Real.exp ((-β/4)*x) := by
    rw [Real.sqrt_div (Real.exp_nonneg _) Z, sqrt_exp,
      Real.sqrt_div (Real.exp_nonneg _) (Real.sqrt Z), sqrt_exp]
    rw [show -(β*x)/2/2 = (-β/4)*x by ring, div_eq_mul_inv]
    ring
  rw [fourthRoot_hermGibbs_eq_hermFunctionalCalculus, matrixExp_real_smul_hermSpectral H hH (-β/4)]
  unfold hermFunctionalCalculus Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates
  have hd : Matrix.diagonal (fun i =>
      ((Real.sqrt (Real.sqrt (Real.exp (-(β*hH.eigenvalues i))/Z))) : ℂ)) =
      ((Real.sqrt (Real.sqrt Z))⁻¹ : ℂ) •
        Matrix.diagonal (fun i => (Real.exp ((-β/4)*hH.eigenvalues i) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [hs, Complex.ofReal_mul, Complex.ofReal_inv]
    · simp [hij]
  change _ = ((Real.sqrt (Real.sqrt Z))⁻¹ : ℂ) • _
  rw [show (∑ j, Real.exp (-(β*hH.eigenvalues j))) = Z from rfl, hd]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype A] in
theorem finiteCell_exp_pair_le [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β lo hi : ℝ)
    (hlo : ∀ i, lo ≤ hH.eigenvalues i) (hhi : ∀ i, hH.eigenvalues i ≤ hi) :
    ‖NormedSpace.exp (((-β/4 : ℝ) : ℂ) • H)‖ *
      ‖NormedSpace.exp (((β/4 : ℝ) : ℂ) • H)‖ ≤ Real.exp (|β| * (hi-lo)/4) := by
  by_cases hb : 0 ≤ β
  · have hm := finiteCell_matrixExp_opNorm_le H hH (-β/4) (-β*lo/4) (fun i => by
      nlinarith only [mul_nonneg hb (sub_nonneg.mpr (hlo i))])
    have hp := finiteCell_matrixExp_opNorm_le H hH (β/4) (β*hi/4) (fun i => by
      nlinarith only [mul_nonneg hb (sub_nonneg.mpr (hhi i))])
    apply (mul_le_mul hm hp (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add, abs_of_nonneg hb]
    congr 1
    ring
  · have hb' : β ≤ 0 := (lt_of_not_ge hb).le
    have hm := finiteCell_matrixExp_opNorm_le H hH (-β/4) (-β*hi/4) (fun i => by
      nlinarith only [mul_nonneg (neg_nonneg.mpr hb') (sub_nonneg.mpr (hhi i))])
    have hp := finiteCell_matrixExp_opNorm_le H hH (β/4) (β*lo/4) (fun i => by
      nlinarith only [mul_nonneg (neg_nonneg.mpr hb') (sub_nonneg.mpr (hlo i))])
    apply (mul_le_mul hm hp (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add, abs_of_nonpos hb']
    congr 1
    ring

omit [Fintype A] in
theorem finiteCellQuarterCost_le_spectral_width [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β lo hi : ℝ)
    (hlo : ∀ i, lo ≤ hH.eigenvalues i) (hhi : ∀ i, hH.eigenvalues i ≤ hi) :
    finiteCellQuarterCost (hermGibbs H hH β) ≤ Real.exp (|β| * (hi-lo)/2) := by
  let z := Real.sqrt (Real.sqrt (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsPartition hH.eigenvalues β))
  have hz : 0 < z := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsPartition_pos _ _))
  let Em := NormedSpace.exp (((-β/4 : ℝ) : ℂ) • H)
  let Ep := NormedSpace.exp (((β/4 : ℝ) : ℂ) • H)
  have hr : fourthRoot (hermGibbs H hH β) = (z⁻¹ : ℂ) • Em :=
    finiteCell_quarterRoot_factorization H hH β
  have he : Ep*Em = 1 := by
    dsimp only [Ep,Em]
    have hn : (((-β/4 : ℝ) : ℂ) • H) = -(((β/4 : ℝ) : ℂ) • H) := by
      simp only [neg_div, Complex.ofReal_neg, neg_smul]
    rw [hn, ← Matrix.exp_add_of_commute _ _ (Commute.refl (((β/4 : ℝ) : ℂ) • H)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hri : (fourthRoot (hermGibbs H hH β))⁻¹ = (z : ℂ) • Ep := by
    apply Matrix.inv_eq_left_inv
    rw [hr, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show (z : ℂ) * (z⁻¹ : ℂ) = 1 by exact_mod_cast mul_inv_cancel₀ (ne_of_gt hz),
      one_smul, he]
  have hnorm : ‖fourthRoot (hermGibbs H hH β)‖ *
      ‖(fourthRoot (hermGibbs H hH β))⁻¹‖ = ‖Em‖*‖Ep‖ := by
    rw [hri,hr,norm_smul,norm_smul,norm_inv]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
    field_simp [ne_of_gt hz]
  unfold finiteCellQuarterCost
  rw [hnorm]
  have hh := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (finiteCell_exp_pair_le H hH β lo hi hlo hhi) 2
  apply hh.trans_eq
  rw [sq, ← Real.exp_add]
  congr 1
  ring

omit [Fintype A] in
/-- Finite spectral endpoints give the exact width cost for every pair of
contractions. Scalar shifts of the energy interval cancel in the product. -/
theorem finiteCell_hermGibbs_prefix_suffix_cost [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β lo hi : ℝ)
    (hlo : ∀ i, lo ≤ hH.eigenvalues i) (hhi : ∀ i, hH.eigenvalues i ≤ hi)
    (U V : Operator D) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖sharp (hermGibbs H hH β) U‖ * ‖flat (hermGibbs H hH β) V‖ ≤
      Real.exp (|β| * (hi-lo) / 2) := by
  let Em := NormedSpace.exp (((-β / 4 : ℝ) : ℂ) • H)
  let Ep := NormedSpace.exp (((β / 4 : ℝ) : ℂ) • H)
  have hprod : ‖Em‖ * ‖Ep‖ ≤ Real.exp (|β| * (hi-lo)/4) :=
    finiteCell_exp_pair_le H hH β lo hi hlo hhi
  have hs : ‖sharp (hermGibbs H hH β) U‖ ≤ Real.exp (|β| * (hi-lo)/4) := by
    rw [sharp_hermGibbs_eq_matrixExp_conj]
    calc
      _ ≤ (‖Em‖ * ‖U‖) * ‖Ep‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (‖Em‖ * 1) * ‖Ep‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (norm_nonneg _)) (norm_nonneg _)
      _ = ‖Em‖ * ‖Ep‖ := by ring
      _ ≤ _ := hprod
  have hf : ‖flat (hermGibbs H hH β) V‖ ≤ Real.exp (|β| * (hi-lo)/4) := by
    rw [flat_hermGibbs_eq_matrixExp_conj]
    calc
      _ ≤ (‖Ep‖ * ‖V‖) * ‖Em‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (‖Ep‖ * 1) * ‖Em‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (norm_nonneg _)) (norm_nonneg _)
      _ = ‖Em‖ * ‖Ep‖ := by ring
      _ ≤ _ := hprod
  apply (mul_le_mul hs hf (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

/-- An unconditional quantitative bound from literal words and the actual quarter-state cost.
Only finite coefficient and length bounds remain as certificate inspection obligations. -/
theorem FiniteCellPauliWordCertificate.gradient_recovery_quarterCost
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    {B : ℝ} (hc : ∀ p, ∑ a, ‖C.coefficients p a‖ ≤ B)
    {L : ℕ} (hl : ∀ p a, (C.words p a).length ≤ L)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ^ 2 ≤
      (3 * (n : ℝ)) * (B * finiteCellQuarterCost (hermGibbs H hH β) * L) ^ 2 *
        physicalPauliFilteredGradient n H hH β Y := by
  apply C.gradient_recovery_sq hc hl (finiteCellQuarterCost_nonneg _) ?_ Y
  intro p a j _
  let Q := fun k => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n k)
  have hq (k : Fin n × Fin 3) : ‖Q k‖ ≤ 1 := by
    exact (physicalFilteredProposal_opNorm_le H hH β _).trans_eq
      (opNorm_eq_one_of_hermitian_involution _
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n k) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n k))
  apply finiteCell_prefix_suffix_cost
  · simpa only [recoveryWordValue, List.map_take] using
      recoveryWordValue_opNorm_le_one Q hq ((C.words p a).take j)
  · simpa only [recoveryWordValue, List.map_drop] using
      recoveryWordValue_opNorm_le_one Q hq ((C.words p a).drop (j+1))

/-- A second concrete family of certificates: arbitrary temperature and zero
Hamiltonian, with all original local Pauli labels and singleton words. -/
noncomputable def finiteCellPauliWordCertificate_zero_hamiltonian
    (n : ℕ) (β : ℝ) :
    FiniteCellPauliWordCertificate n 0 Matrix.isHermitian_zero β Unit where
  words := fun p _ => [p]
  coefficients := fun _ _ => 1
  original_rows := by
    intro p
    simp [recoveryWordRow, recoveryWordValue,
      finiteCell_physicalFilteredProposal_zero_hamiltonian]

/-- An actual certificate for every finite Hamiltonian at the unfiltered endpoint.
The data are single-letter words with coefficient one. -/
noncomputable def finiteCellPauliWordCertificate_zero
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) :
    FiniteCellPauliWordCertificate n H hH 0 Unit where
  words := fun p _ => [p]
  coefficients := fun _ _ => 1
  original_rows := by
    intro p
    simp [recoveryWordRow, recoveryWordValue, physicalFilteredProposal_zero]

#print axioms FiniteCellPauliWordCertificate.filtered_commutant
#print axioms FiniteCellPauliWordCertificate.gradient_recovery_quarterCost

end QuantumAlgorithmResearch.GibbsParentHamiltonian
